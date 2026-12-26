# Independent CP-SAT model of the JOINT fixed-row + fixed-column problem (written from the definitions, not from zj.c).
# Cells: B[u][f] (fixed row u x fixed col f, alpha-invariant subset of E), R[u][g] (fixed row x col 3-cycle group g, free subset),
#        C[t][f] (row 3-cycle group t x fixed col f, free subset).
# Row condition (u<=u'):  sum_f B_uf B_u'f^(-1) + sum_g Tr_a(R_ug R_u'g^(-1)) = n d + lam E
# Col condition (f<=f'):  sum_u B_uf B_uf'^(-1) + sum_t Tr_a(C_tf C_tf'^(-1)) = n d + lam E
# X Y^(-1) means the multiset {x - y : x in X, y in Y};  Tr_a(Z) = Z + aZ + a^2 Z.
import os
import psutil
from ortools.sat.python import cp_model

def set_idle():
    p = psutil.Process(); p.nice(getattr(psutil, 'IDLE_PRIORITY_CLASS', 19)); return p.nice()

class Grp:
    def __init__(self, nE, sub, alpha):
        self.nE, self.sub, self.alpha = nE, sub, alpha
        seen = set(); self.orbs = []
        for e in range(nE):
            if e in seen: continue
            o = [e]; x = alpha[e]
            while x != e: o.append(x); x = alpha[x]
            seen.update(o); self.orbs.append(o)
        self.orb_of = {x: i for i, o in enumerate(self.orbs) for x in o}

def z5sq():
    el = [(x, y) for x in range(5) for y in range(5)]; ix = {e: i for i, e in enumerate(el)}
    sub = [[ix[((a[0] - b[0]) % 5, (a[1] - b[1]) % 5)] for b in el] for a in el]
    alpha = [ix[(y, (-x - y) % 5)] for (x, y) in el]   # order 3, fixed-point-free on E\0
    return Grp(25, sub, alpha)

def zp(p, a):
    return Grp(p, [[(x - y) % p for y in range(p)] for x in range(p)], [(a * x) % p for x in range(p)])

def lines_of(F, RC, CR):
    """cell keys and the two families of lines. cell key: ('B',u,f) typ0, ('R',u,g) typ1, ('C',t,f) typ1"""
    nr, nf = len(F), len(F[0]); ng = len(RC[0]); nt = len(CR[0])
    size = {}
    for u in range(nr):
        for f in range(nf): size['B', u, f] = F[u][f]
        for g in range(ng): size['R', u, g] = RC[u][g]
    for f in range(nf):
        for t in range(nt): size['C', t, f] = CR[f][t]
    rows = [[('B', u, f) for f in range(nf)] + [('R', u, g) for g in range(ng)] for u in range(nr)]
    cols = [[('B', u, f) for u in range(nr)] + [('C', t, f) for t in range(nt)] for f in range(nf)]
    return size, rows, cols

def typ_of(k): return 0 if k[0] == 'B' else 1

def target_pair(Gr, L1, L2, size, n):
    S = sum((3 if typ_of(a) else 1) * size[a] * size[b] for a, b in zip(L1, L2))
    dl = n if L1 == L2 else 0
    if (S - dl) % Gr.nE: return None
    lam = (S - dl) // Gr.nE
    return [lam + (dl if e == 0 else 0) for e in range(Gr.nE)]

def D_pair(Gr, K, L1, L2):
    t = [0] * Gr.nE
    for a, b in zip(L1, L2):
        for x in K[a]:
            for y in K[b]:
                d = Gr.sub[x][y]
                if typ_of(a):
                    for _ in range(3): t[d] += 1; d = Gr.alpha[d]
                else: t[d] += 1
    return t

def all_targets(Gr, size, rows, cols, n, K=None):
    T = {}
    for fam, Ls in (('r', rows), ('c', cols)):
        for i in range(len(Ls)):
            for j in range(i, len(Ls)):
                T[fam, i, j] = D_pair(Gr, K, Ls[i], Ls[j]) if K is not None else target_pair(Gr, Ls[i], Ls[j], size, n)
                if T[fam, i, j] is None: return None
    return T

def check(Gr, K, size, rows, cols, T):
    for k in size:
        if len(K[k]) != size[k]: return False
        if typ_of(k) == 0 and sorted(Gr.alpha[x] for x in K[k]) != sorted(K[k]): return False
    return all_targets(Gr, size, rows, cols, None, K) == T

def build(Gr, size, rows, cols, T, anchor=True, fams=('r', 'c'), rot=False):
    m = cp_model.CpModel(); nE = Gr.nE
    X = {}
    for k, a in size.items():
        if typ_of(k) == 0:
            ov = [m.NewBoolVar('%s_o%d' % (str(k), i)) for i in range(len(Gr.orbs))]
            X[k] = [ov[Gr.orb_of[e]] for e in range(nE)]
        else:
            X[k] = [m.NewBoolVar('%s_%d' % (str(k), e)) for e in range(nE)]
        m.Add(sum(X[k]) == a)
    if anchor:   # translation per 3-cycle group: first cell (in a fixed line) of size>0 contains 0
        groups = {}
        for k in sorted(size):
            if k[0] == 'R': groups.setdefault(('R', k[2]), []).append(k)
            if k[0] == 'C': groups.setdefault(('C', k[1]), []).append(k)
        for gk, ks in groups.items():
            ks = sorted(ks, key=lambda k: k[1] if k[0] == 'R' else k[2])
            for k in ks:
                if size[k]:
                    m.Add(X[k][0] == 1)
                    if rot and size[k] >= 2:
                        # per-group rotation x -> a^i x (claim 1, proved; fixes 0): the first alpha-orbit O_j of E\0 meeting
                        # the anchor cell contains its representative O_j[0] in the cell.
                        nz = [o for o in Gr.orbs if o != [0]]
                        hit = [m.NewBoolVar('') for _ in nz]
                        for h, o in zip(hit, nz): m.AddMaxEquality(h, [X[k][e] for e in o])
                        for j, o in enumerate(nz):
                            m.AddBoolOr([hit[j].Not()] + hit[:j] + [X[k][o[0]]])
                    break
    prod = {}
    def P(l1, l2):
        if l1 is l2: return l1
        k = (min(l1.Index(), l2.Index()), max(l1.Index(), l2.Index()))
        if k not in prod:
            p = m.NewBoolVar('')
            m.AddImplication(p, l1); m.AddImplication(p, l2); m.AddBoolOr([l1.Not(), l2.Not(), p])
            prod[k] = p
        return prod[k]
    for fam, Ls in (('r', rows), ('c', cols)):
        if fam not in fams: continue
        for i in range(len(Ls)):
            for j in range(i, len(Ls)):
                coef = [dict() for _ in range(nE)]
                for a, b in zip(Ls[i], Ls[j]):
                    if size[a] == 0 or size[b] == 0: continue
                    for x in range(nE):
                        for y in range(nE):
                            lx, ly = X[a][x], X[b][y]
                            d = Gr.sub[x][y]
                            es = [d, Gr.alpha[d], Gr.alpha[Gr.alpha[d]]] if typ_of(a) else [d]
                            kk = (min(lx.Index(), ly.Index()), max(lx.Index(), ly.Index()))
                            for e in es:
                                c = coef[e].get(kk)
                                coef[e][kk] = (lx, ly, (c[2] if c else 0) + 1)
                t = T[fam, i, j]
                for e in range(nE):
                    terms = []
                    for kk, (lx, ly, c) in coef[e].items():
                        if c > t[e]:
                            if lx is ly: m.Add(lx == 0)
                            else: m.AddBoolOr([lx.Not(), ly.Not()])
                        else: terms.append(c * P(lx, ly))
                    m.Add(sum(terms) == t[e])
    return m, X

def solve(m, X, time_limit=None, workers=2, enum=False, cb_max=10**6):
    s = cp_model.CpSolver(); s.parameters.num_search_workers = workers
    if time_limit: s.parameters.max_time_in_seconds = time_limit
    sols = []
    get = lambda V: {k: tuple(e for e, l in enumerate(v) if V(l)) for k, v in X.items()}
    if enum:
        s.parameters.enumerate_all_solutions = True; s.parameters.num_search_workers = 1
        class CB(cp_model.CpSolverSolutionCallback):
            def __init__(s2): super().__init__()
            def on_solution_callback(s2):
                sols.append(get(s2.Value))
                if len(sols) >= cb_max: s2.StopSearch()
        st = s.Solve(m, CB())
    else:
        st = s.Solve(m)
        if st in (cp_model.FEASIBLE, cp_model.OPTIMAL): sols.append(get(s.Value))
    return s.StatusName(st), s.WallTime(), sols, s
