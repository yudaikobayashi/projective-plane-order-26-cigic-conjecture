# Cube-and-conquer with the independent CP-SAT joint model: fix the alpha-orbit choices of the first d block cells
# (all assignments consistent with the elementwise <= pruning, reduced to Gamma-orbit representatives: the set of such partial
# assignments on a fixed cell list is Gamma-invariant, so keeping the lex-min of each orbit is sound), then solve the whole joint model
# with those cells fixed.  A cube that is UNKNOWN after TL seconds is split on the next 2 cells (no further symmetry use).
# usage: python cube.py <TL> <d0> <cls> [<cls> ...]     (ROT=1: per-pair rotation breaking, claim 1)
import json, sys, time, os
from vjoint import *
from blocks import opts, diffvec
PRI = set_idle()
if __name__ == '__main__': print('priority', hex(PRI), flush=True)
Gr = z5sq(); ROT = os.environ.get('ROT', '0') == '1'
el = [(x, y) for x in range(5) for y in range(5)]; ix = {e: i for i, e in enumerate(el)}
GAM = []
for a in range(5):
    for b in range(5):
        for c in range(5):
            for d in range(5):
                if (a * d - b * c) % 5 == 0: continue
                s = [ix[((a * x + b * y) % 5, (c * x + d * y) % 5)] for (x, y) in el]
                conj = [s[Gr.alpha[e]] for e in range(25)]
                if conj == [Gr.alpha[s[e]] for e in range(25)] or conj == [Gr.alpha[Gr.alpha[s[e]]] for e in range(25)]: GAM.append(s)
assert len(GAM) == 48
C = json.load(open('jclasses_v.json'))
C = json.load(open('jclasses_v.json'))
def partial(F, T, cells, d, fixed=None):
    """all <=-consistent assignments of cells[:d] (extending `fixed`)"""
    SR = {(u, v): list(T['r', u, v]) for u in range(7) for v in range(u, 7)}
    SC = {(f, g): list(T['c', f, g]) for f in range(7) for g in range(f, 7)}
    cur = {}; out = []
    def place(c, K):
        u, f = c; touched = []
        for (u2, f2), K2 in cur.items():
            if f2 == f: touched.append((SR[min(u, u2), max(u, u2)], diffvec(K2, K) if u2 < u else diffvec(K, K2)))
            if u2 == u: touched.append((SC[min(f, f2), max(f, f2)], diffvec(K2, K) if f2 < f else diffvec(K, K2)))
        dd = diffvec(K, K); touched.append((SR[u, u], dd)); touched.append((SC[f, f], dd))
        for s, dv in touched:
            for e in range(25): s[e] -= dv[e]
        return touched, all(min(s) >= 0 for s, dv in touched)
    def unplace(t):
        for s, dv in t:
            for e in range(25): s[e] += dv[e]
    def rec(i):
        if i == d: out.append(dict(cur)); return
        c = cells[i]
        cand = [fixed[c]] if fixed and c in fixed else opts(F[c[0]][c[1]])
        for K in cand:
            t, ok = place(c, K)
            if ok: cur[c] = K; rec(i + 1); del cur[c]
            unplace(t)
    rec(0); return out
def solve_cube(size, rows, cols, T, cube, tl):
    m, X = build(Gr, size, rows, cols, T, rot=ROT)
    for (u, f), K in cube.items():
        for e in range(25): m.Add(X['B', u, f][e] == (1 if e in K else 0))
    return solve(m, X, time_limit=tl, workers=1)
if __name__ == '__main__':
    TL = float(sys.argv[1]); D0 = int(sys.argv[2])
    PLANT = os.environ.get('PLANT')   # 'plant:<seed>' or 'fake:<seed>' : control with a planted target (Gamma restricted to T-symmetries)
    for c in map(int, sys.argv[3:]):
        I = C[c]['inst']; F, RC, CR = I['F'], I['RC'], I['CR']; t0 = time.time()
        size, rows, cols = lines_of(F, RC, CR); T = all_targets(Gr, size, rows, cols, 26)
        GS = GAM
        if PLANT:
            import random
            kind, seed = PLANT.split(':'); rng = random.Random(4000 + int(seed))
            K0 = {k: (rng.choice(opts(a)) if typ_of(k) == 0 else tuple(sorted(rng.sample(range(25), a)))) for k, a in size.items()}
            T = all_targets(Gr, size, rows, cols, None, K0)
            if kind == 'fake':
                orbs = [o for o in Gr.orbs if len(o) == 3]
                while True:
                    fam = rng.choice('rc'); i, j = sorted(rng.sample(range(7), 2)); o1, o2 = rng.sample(orbs, 2)
                    if all(T[fam, i, j][e] > 0 for e in o1): break
                for e in o1: T[fam, i, j][e] -= 1
                for e in o2: T[fam, i, j][e] += 1
            GS = [s for s in GAM if all(T[k][s[e]] == T[k][e] for k in T for e in range(25))]
            print('control %s |G_T|=%d' % (PLANT, len(GS)), flush=True)
        if T is None: print('RESULT cls%d INFEASIBLE(counts)' % c, flush=True); continue
        cells = sorted([(u, f) for u in range(7) for f in range(7) if F[u][f] >= 3], key=lambda x: (-F[x[0]][x[1]], x))
        # order: greedily keep cells sharing rows/cols with already chosen ones (constraints bite earlier)
        order = []
        rest = cells[:]
        while rest:
            best = max(rest, key=lambda x: (sum(1 for y in order if y[0] == x[0] or y[1] == x[1]), F[x[0]][x[1]], -x[0], -x[1]))
            order.append(best); rest.remove(best)
        d0 = min(D0, len(order))
        canon = lambda B: tuple(sorted(B.items()))
        cubes0 = partial(F, T, order, d0)
        cubes = [B for B in cubes0 if all(canon(B) <= canon({k: tuple(sorted(s[x] for x in v)) for k, v in B.items()}) for s in GS)]
        print('cls%d big cells %d d0 %d cubes %d/%d' % (c, len(order), d0, len(cubes), len(cubes0)), flush=True)
        stack = [(B, d0) for B in cubes]; nsolved = 0; nsplit = 0; found = None; undec = 0; tcp = 0.0
        while stack and not found:
            B, d = stack.pop()
            st, tm, sols, _ = solve_cube(size, rows, cols, T, B, TL); tcp += tm; nsolved += 1
            if st in ('OPTIMAL', 'FEASIBLE'):
                found = sols[0]; break
            if st == 'UNKNOWN':
                if d >= len(order): undec += 1; continue
                d2 = min(d + 2, len(order)); subs = partial(F, T, order, d2, fixed=B); nsplit += 1
                stack.extend((S, d2) for S in subs)
            if nsolved % 20 == 0: print('  progress cls%d solved %d stack %d split %d %.0fs' % (c, nsolved, len(stack), nsplit, time.time() - t0), flush=True)
        st = 'FOUND' if found else ('UNDECIDED' if undec else 'INFEASIBLE')
        extra = (' verified=%s' % check(Gr, found, size, rows, cols, T)) if found else ''
        print('RESULT cls%d %s cubes %d/%d models %d splits %d cpsat %.1fs total %.1fs rem=%d ntc=%d%s' % (c, st, len(cubes), len(cubes0), nsolved, nsplit, tcp, time.time() - t0, C[c]['n_remaining'], len(C[c]['tclasses']), extra), flush=True)
