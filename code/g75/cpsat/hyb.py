# Hybrid independent solver for the joint problem: enumerate all fixed blocks B (blocks.py, only elementwise <= pruning, no symmetry),
# then for each B solve the row wing and the column wing separately with CP-SAT (they share nothing once B is fixed).
# Joint problem has a solution  <=>  some B has a row-wing solution AND a column-wing solution.
# usage: python hyb.py <tl_per_wing> <cls> [<cls> ...]      (ROT=1: per-pair rotation breaking in the wings)
import json, sys, time, os
from vjoint import *
from blocks import enum_blocks, diffvec
print('priority', hex(set_idle()), flush=True)
Gr = z5sq()
el = [(x, y) for x in range(5) for y in range(5)]; ix = {e: i for i, e in enumerate(el)}
GAM = []
for a_ in range(5):
  for b_ in range(5):
    for c_ in range(5):
      for d_ in range(5):
        if (a_ * d_ - b_ * c_) % 5 == 0: continue
        s_ = [ix[((a_ * x + b_ * y) % 5, (c_ * x + d_ * y) % 5)] for (x, y) in el]
        conj = [s_[Gr.alpha[e]] for e in range(25)]
        if conj == [Gr.alpha[s_[e]] for e in range(25)] or conj == [Gr.alpha[Gr.alpha[s_[e]]] for e in range(25)]: GAM.append(s_)
assert len(GAM) == 48, len(GAM)
ROT = os.environ.get('ROT', '0') == '1'
C = json.load(open('jclasses_v.json'))
def wing(W, T, Bc):
    """W[i][g] sizes (lines i=0..6, groups g), T[(i,j)] full target, Bc[(i,j)] block contribution -> status"""
    size = {('R', i, g): W[i][g] for i in range(7) for g in range(len(W[0]))}
    rows = [[('R', i, g) for g in range(len(W[0]))] for i in range(7)]
    Tr = {}
    for i in range(7):
        for j in range(i, 7):
            t = [a - b for a, b in zip(T[i, j], Bc[i, j])]
            if min(t) < 0: return 'INFEASIBLE', 0.0, None
            Tr['r', i, j] = t
    m, X = build(Gr, size, rows, [], Tr, rot=ROT)
    st, tm, sols, _ = solve(m, X, time_limit=TL, workers=1)
    if sols:   # independent re-check of the wing solution against the residual targets
        K = sols[0]; assert all_targets(Gr, size, rows, [], None, K) == {k: v for k, v in Tr.items()}
    return st, tm, (sols[0] if sols else None)
def solve_joint(F, RC, CR, T, GS):
    """GS: the elements of Gamma that preserve T (all 48 for the uniform target). Returns (status, info, full solution or None)."""
    t0 = time.time()
    blocks0, nn = enum_blocks(F, RC, CR, T=T)
    canon = lambda B: tuple(sorted(B.items()))
    blocks = [B for B in blocks0 if all(canon(B) <= canon({k: tuple(sorted(s[x] for x in v)) for k, v in B.items()}) for s in GS)]
    TR = {(i, j): T['r', i, j] for i in range(7) for j in range(i, 7)}; TC = {(i, j): T['c', i, j] for i in range(7) for j in range(i, 7)}
    memo = {}; nrow_ok = ncol_ok = nunk = 0; found = None; tcp = 0.0
    for B in blocks:
        BR = {}; BC = {}
        for i in range(7):
            for j in range(i, 7):
                v = [0] * 25; w = [0] * 25
                for f in range(7):
                    if (i, f) in B and (j, f) in B: v = [a + b for a, b in zip(v, diffvec(B[i, f], B[j, f]))]
                    if (f, i) in B and (f, j) in B: w = [a + b for a, b in zip(w, diffvec(B[f, i], B[f, j]))]
                BR[i, j] = v; BC[i, j] = w
        res = []; ws = []
        for side, Wd, Tt, Bc in (('r', RC, TR, BR), ('c', CR, TC, BC)):
            key = (side, tuple(tuple(Bc[k]) for k in sorted(Bc)))
            if key not in memo:
                st, tm, sol = wing(Wd, Tt, Bc); tcp += tm; memo[key] = (st, sol)
                if VERB: print('  wing', side, st, '%.2fs' % tm, flush=True)
            res.append(memo[key][0]); ws.append(memo[key][1])
            if memo[key][0] == 'INFEASIBLE': break
        if res[0] == 'OPTIMAL': nrow_ok += 1
        if len(res) == 2 and res[1] == 'OPTIMAL': ncol_ok += 1
        if 'UNKNOWN' in res: nunk += 1
        if res == ['OPTIMAL', 'OPTIMAL']:
            K = {('B', u, f): v for (u, f), v in B.items()}
            for u in range(7):
                for f in range(7): K.setdefault(('B', u, f), ())
            for (_, i, g), v in ws[0].items(): K['R', i, g] = v
            for (_, f, t), v in ws[1].items(): K['C', t, f] = v
            found = K; break
    st = 'FOUND' if found else ('UNDECIDED' if nunk else 'INFEASIBLE')
    info = 'blocks %d/%d blocknodes %d wing_models %d row_ok %d col_ok %d unknown %d cpsat %.1fs total %.1fs' % (
        len(blocks), len(blocks0), nn, len(memo), nrow_ok, ncol_ok, nunk, tcp, time.time() - t0)
    return st, info, found
TL = float(sys.argv[2]); VERB = os.environ.get('VERB', '0') == '1'
mode = sys.argv[1]
if mode == 'real':
    for c in map(int, sys.argv[3:]):
        I = C[c]['inst']; F, RC, CR = I['F'], I['RC'], I['CR']
        size, rows, cols = lines_of(F, RC, CR); T = all_targets(Gr, size, rows, cols, 26)
        if T is None: print('RESULT cls%d INFEASIBLE(counts)' % c, flush=True); continue
        st, info, K = solve_joint(F, RC, CR, T, GAM)
        extra = (' verified=%s' % check(Gr, K, size, rows, cols, T)) if K else ''
        print('RESULT cls%d %s %s rem=%d ntc=%d%s' % (c, st, info, C[c]['n_remaining'], len(C[c]['tclasses']), extra), flush=True)
else:   # plant / fake: python hyb.py plant|fake <tl> <cls> <seed0> <seed1> [tau]
    import random
    c, s0, s1 = map(int, sys.argv[3:6]); use_tau = len(sys.argv) > 6
    I = C[c]['inst']; F, RC, CR = I['F'], I['RC'], I['CR']; size, rows, cols = lines_of(F, RC, CR)
    invs = [s for s in GAM if s != list(range(25)) and all(s[s[e]] == e for e in range(25))]
    from blocks import opts
    for seed in range(s0, s1):
        rng = random.Random(3000 + seed); tau = rng.choice(invs) if use_tau else list(range(25))
        tp = []; seen = set()
        for e in range(25):
            if e not in seen: o = sorted({e, tau[e]}); seen.update(o); tp.append(o)
        K = {}
        for k, a in size.items():
            if typ_of(k) == 0:
                K[k] = rng.choice([x for x in opts(a) if sorted(tau[y] for y in x) == list(x)])
            else:
                while True:
                    ob = tp[:]; rng.shuffle(ob); S = []
                    for o in ob:
                        if len(S) + len(o) <= a: S += o
                    if len(S) == a: break
                K[k] = tuple(sorted(S))
        T = all_targets(Gr, size, rows, cols, None, K)
        if mode == 'fake':
            orbs = [o for o in Gr.orbs if len(o) == 3]
            while True:
                fam = rng.choice('rc'); i, j = sorted(rng.sample(range(7), 2)); o1, o2 = rng.sample(orbs, 2)
                if all(T[fam, i, j][e] > 0 for e in o1): break
            for e in o1: T[fam, i, j][e] -= 1
            for e in o2: T[fam, i, j][e] += 1
        GS = [s for s in GAM if all(T[k][s[e]] == T[k][e] for k in T for e in range(25))]
        st, info, K2 = solve_joint(F, RC, CR, T, GS)
        ver = check(Gr, K2, size, rows, cols, T) if K2 else None
        print('%s cls%d seed%d tau=%s |G_T|=%d %s %s verified=%s' % (mode.upper(), c, seed, use_tau, len(GS), st, info, ver), flush=True)
