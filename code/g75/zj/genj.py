# Inputs for zj.exe (row side only / joint), independent check of solutions, canonical forms.
# Structure: inst = dict(NL, side[], typ[], cells=[(a, [(line, group, neg), ...]), ...])
import os, sys, json
H = os.path.dirname(os.path.abspath(__file__))
sys.path.insert(0, H)
from gen_zx import Grp, z5sq, zp, fixed_opts, sub_to_A, sym_group

def inst_single(A, typ):
    """Fixed rows only: A[u][g] (g = fixed column or column 3-cycle group)"""
    cells = [(A[u][g], [(u, g, 0)]) for u in range(len(A)) for g in range(len(typ)) if A[u][g]]
    return dict(NL=len(A), side=[0] * len(A), typ=list(typ), cells=cells)

def inst_joint(F, RC, CR):
    """F[u][f]: fixed row x fixed column, RC[u][j]: fixed row x column 3-cycle group j, CR[f][j]: fixed column x row 3-cycle group j"""
    nr = len(F); nc = len(F[0]); nrc = len(RC[0]) if nr else 0; ncr = len(CR[0]) if nc else 0
    typ = [0] * nc + [1] * nrc + [0] * nr + [1] * ncr
    g_fc = lambda f: f; g_rc = lambda j: nc + j; g_fr = lambda u: nc + nrc + u; g_cr = lambda j: nc + nrc + nr + j
    cells = []
    for u in range(nr):
        for f in range(nc):
            if F[u][f]: cells.append((F[u][f], [(u, g_fc(f), 0), (nr + f, g_fr(u), 1)]))
    for u in range(nr):
        for j in range(nrc):
            if RC[u][j]: cells.append((RC[u][j], [(u, g_rc(j), 0)]))
    for f in range(nc):
        for j in range(ncr):
            if CR[f][j]: cells.append((CR[f][j], [(nr + f, g_cr(j), 1)]))
    return dict(NL=nr + nc, side=[0] * nr + [1] * nc, typ=typ, cells=cells)

def cnt_table(inst):
    c = {}
    for (a, roles) in inst['cells']:
        for (l, g, ng) in roles: c[(l, g)] = a
    return c

def targets_j(Gr, inst, n=None, sets=None):
    """T[x][y][e] (x, y on the same side). With sets: D of the planted solution; otherwise n delta + (constant) E (None if not divisible)"""
    NL = inst['NL']; side = inst['side']; typ = inst['typ']; nE = Gr.nE
    T = [[[0] * nE for _ in range(NL)] for _ in range(NL)]
    if sets is not None:
        mem = {}
        for k, (a, roles) in enumerate(inst['cells']):
            for (l, g, ng) in roles: mem.setdefault(g, []).append((l, [Gr.neg(e) for e in sets[k]] if ng else list(sets[k])))
        for g, L in mem.items():
            for (x, Kx) in L:
                for (y, Ky) in L:
                    t = T[x][y]
                    for p in Kx:
                        for q in Ky:
                            d = Gr.sub[p][q]
                            if typ[g]:
                                for _ in range(3): t[d] += 1; d = Gr.alpha[d]
                            else: t[d] += 1
        return T
    c = cnt_table(inst)
    for x in range(NL):
        for y in range(NL):
            if side[x] != side[y]: continue
            S = sum((3 if typ[g] else 1) * c.get((x, g), 0) * c.get((y, g), 0) for g in range(len(typ)))
            dl = n if x == y else 0
            if (S - dl) % nE: return None
            T[x][y] = [(S - dl) // nE + (dl if e == 0 else 0) for e in range(nE)]
    return T

def write_j(fn, name, Gr, inst, T):
    L = [name, str(Gr.nE)]
    for p in range(Gr.nE): L.append(' '.join(map(str, Gr.sub[p])))
    L.append(' '.join(map(str, Gr.alpha)))
    L.append(str(inst['NL'])); L.append(' '.join(map(str, inst['side'])))
    L.append(str(len(inst['typ']))); L.append(' '.join(map(str, inst['typ'])))
    L.append(str(len(inst['cells'])))
    for (a, roles) in inst['cells']: L.append('%d %d ' % (a, len(roles)) + ' '.join('%d %d %d' % r for r in roles))
    for x in range(inst['NL']):
        for y in range(inst['NL']): L.append(' '.join(map(str, T[x][y])))
    S = sym_group(Gr)
    L.append(str(len(S)))
    for p in S: L.append(' '.join(map(str, p)))
    open(fn, 'w').write('\n'.join(L) + '\n')

def read_sols(fn, inst):
    out = []
    if not os.path.exists(fn): return out
    for line in open(fn):
        S = [None] * len(inst['cells'])
        for part in line.split(';'):
            w = part.split()
            if w: S[int(w[0])] = sorted(map(int, w[1:]))
        out.append(S)
    return out

def check_sol(Gr, inst, S, T):
    """Independent check: sizes, alpha-invariance of fixed-type cells, D = T elementwise for all pairs on the same side"""
    for k, (a, roles) in enumerate(inst['cells']):
        if S[k] is None or len(set(S[k])) != a: return False
        if inst['typ'][roles[0][1]] == 0 and sorted(Gr.alpha[e] for e in S[k]) != sorted(S[k]): return False
    return targets_j(Gr, inst, sets=S) == T

def tsym(Gr, inst, T):
    NL = inst['NL']
    return [s for s in sym_group(Gr) if all(T[x][y][s[e]] == T[x][y][e] for x in range(NL) for y in range(NL) for e in range(Gr.nE))]

def canon_sol(Gr, inst, S, SG):
    al = Gr.alpha; a2 = [al[al[e]] for e in range(Gr.nE)]; pw = [list(range(Gr.nE)), al, a2]
    typ = inst['typ']; mem = {}
    for k, (a, roles) in enumerate(inst['cells']):
        if typ[roles[0][1]]: mem.setdefault(roles[0][1], []).append(k)
    blk = [k for k, (a, roles) in enumerate(inst['cells']) if typ[roles[0][1]] == 0]
    best = None
    for s in SG:
        out = [tuple(sorted(s[x] for x in S[k])) for k in blk]
        for g in sorted(mem):
            col = [[s[x] for x in S[k]] for k in mem[g]]
            out.append(min(tuple(tuple(sorted(Gr.add[pw[i][x]][t] for x in K)) for K in col) for t in range(Gr.nE) for i in range(3)))
        out = tuple(out)
        if best is None or out < best: best = out
    return best

def random_sets(Gr, inst, rng):
    S = []
    for (a, roles) in inst['cells']:
        if inst['typ'][roles[0][1]] == 0: S.append(list(rng.choice(fixed_opts(Gr, a))))
        else: S.append(sorted(rng.sample(range(Gr.nE), a)))
    return S

# ---- joint input from A (25 x 25, n = 26) and rho = (p, q) ----
def joint_from_A(A, g):
    p, q = g; N = len(A)
    fr = [u for u in range(N) if p[u] == u]; fc = [v for v in range(N) if q[v] == v]
    def cycles(perm):
        out = []; seen = set()
        for v in range(N):
            if perm[v] == v or v in seen: continue
            o = [v, perm[v], perm[perm[v]]]; assert perm[o[2]] == v; seen.update(o); out.append(o)
        return out
    cc = cycles(q); rc = cycles(p)
    F = [[A[u][f] for f in fc] for u in fr]
    RC = []
    for u in fr:
        row = []
        for o in cc:
            assert A[u][o[0]] == A[u][o[1]] == A[u][o[2]]; row.append(A[u][o[0]])
        RC.append(row + [1])           # boundary (the 3 pencils): all 1
    CR = []
    for f in fc:
        col = []
        for o in rc:
            assert A[o[0]][f] == A[o[1]][f] == A[o[2]][f]; col.append(A[o[0]][f])
        CR.append(col + [1])           # boundary (the 3 side orbits): all 1
    return F, RC, CR
