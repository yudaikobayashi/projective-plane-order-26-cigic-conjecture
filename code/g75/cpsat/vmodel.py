# Independent CP-SAT model of the fixed-row Z[E] subproblem (written from scratch; does not use zy.c / gen_zx.py).
# Unknowns: for fixed row u and column group g: a subset K[u][g] of E with |K| = a[u][g];
#   fixed column (typ 0): K alpha-invariant;  3-cycle group (typ 1): arbitrary.
# Condition: for all u <= u', e in E:
#   sum_{typ0 g} #{(x,y) in K_ug x K_u'g : x - y = e} + sum_{typ1 g} #{(x,y): x - y in {e, a^-1 e, a^-2 e}} = T[u][u'][e]
import itertools, os
import psutil
from ortools.sat.python import cp_model

def set_idle():
    p = psutil.Process(); p.nice(getattr(psutil, 'IDLE_PRIORITY_CLASS', 19)); return p.nice()

class Z:
    def __init__(self, nE, sub, alpha):
        self.nE, self.sub, self.alpha = nE, sub, alpha
        seen = set(); self.orbs = []
        for e in range(nE):
            if e in seen: continue
            o = [e]; x = alpha[e]
            while x != e: o.append(x); x = alpha[x]
            seen.update(o); self.orbs.append(o)
        self.orb_of = {}
        for i, o in enumerate(self.orbs):
            for x in o: self.orb_of[x] = i

def z5sq(alpha_fn=lambda x, y: (y, (-x - y) % 5)):
    el = [(x, y) for x in range(5) for y in range(5)]; ix = {e: i for i, e in enumerate(el)}
    sub = [[ix[((a[0] - b[0]) % 5, (a[1] - b[1]) % 5)] for b in el] for a in el]
    alpha = [ix[alpha_fn(*e)] for e in el]
    return Z(25, sub, alpha)

def zp(p, a):
    return Z(p, [[(x - y) % p for y in range(p)] for x in range(p)], [(a * x) % p for x in range(p)])

def std_target(Gr, A, typ, n):
    R = len(A); T = {}
    for u in range(R):
        for v in range(u, R):
            S = sum((3 if typ[g] else 1) * A[u][g] * A[v][g] for g in range(len(typ)))
            dl = n if u == v else 0
            if (S - dl) % Gr.nE: return None   # counts inconsistent -> trivially no solution
            T[u, v] = [(S - dl) // Gr.nE + (dl if e == 0 else 0) for e in range(Gr.nE)]
    return T

def target_from(Gr, K, typ):
    R = len(K); T = {}
    for u in range(R):
        for v in range(u, R):
            t = [0] * Gr.nE
            for g in range(len(typ)):
                for x in K[u][g]:
                    for y in K[v][g]:
                        d = Gr.sub[x][y]
                        if typ[g]:
                            for _ in range(3): t[d] += 1; d = Gr.alpha[d]
                        else: t[d] += 1
            T[u, v] = t
    return T

def build(Gr, A, typ, T, anchor=True, extra=None):
    """returns (model, cellvars) ; cellvars[u][g] = list of nE literals (element membership)"""
    m = cp_model.CpModel(); nE = Gr.nE; R = len(A); G = len(typ)
    X = [[None] * G for _ in range(R)]
    for u in range(R):
        for g in range(G):
            a = A[u][g]
            if typ[g] == 0:
                ov = [m.NewBoolVar('f%d_%d_o%d' % (u, g, i)) for i in range(len(Gr.orbs))]
                lits = [ov[Gr.orb_of[e]] for e in range(nE)]
            else:
                lits = [m.NewBoolVar('c%d_%d_%d' % (u, g, e)) for e in range(nE)]
            m.Add(sum(lits) == a)
            X[u][g] = lits
    # translation anchor per 3-cycle group: first row with a>0 contains 0
    if anchor:
        for g in range(G):
            if typ[g] == 1:
                for u in range(R):
                    if A[u][g]: m.Add(X[u][g][0] == 1); break
    prod = {}
    def P(l1, l2):
        if l1 is l2: return l1
        k = (min(l1.Index(), l2.Index()), max(l1.Index(), l2.Index()))
        if k not in prod:
            p = m.NewBoolVar('')
            m.AddImplication(p, l1); m.AddImplication(p, l2); m.AddBoolOr([l1.Not(), l2.Not(), p])
            prod[k] = p
        return prod[k]
    for u in range(R):
        for v in range(u, R):
            coef = [dict() for _ in range(nE)]   # e -> {product key -> (lit, coef)}
            for g in range(G):
                if A[u][g] == 0 or A[v][g] == 0: continue
                for x in range(nE):
                    for y in range(nE):
                        lx, ly = X[u][g][x], X[v][g][y]
                        d = Gr.sub[x][y]
                        es = [d, Gr.alpha[d], Gr.alpha[Gr.alpha[d]]] if typ[g] else [d]
                        k = (min(lx.Index(), ly.Index()), max(lx.Index(), ly.Index()))
                        for e in es:
                            c = coef[e].get(k)
                            coef[e][k] = (lx, ly, (c[2] if c else 0) + 1)
            t = T[u, v]
            for e in range(nE):
                terms = []
                for k, (lx, ly, c) in coef[e].items():
                    if c > t[e]:
                        if lx is ly: m.Add(lx == 0)
                        else: m.AddBoolOr([lx.Not(), ly.Not()])
                    else:
                        terms.append(c * P(lx, ly))
                m.Add(sum(terms) == t[e])
    if extra: extra(m, X)
    return m, X

def solve(m, time_limit=None, workers=int(os.environ.get('W','2')), enum=False, cb_max=10**6, X=None):
    s = cp_model.CpSolver(); s.parameters.num_search_workers = workers
    if time_limit: s.parameters.max_time_in_seconds = time_limit
    sols = []
    if enum:
        s.parameters.enumerate_all_solutions = True; s.parameters.num_search_workers = 1
        class CB(cp_model.CpSolverSolutionCallback):
            def __init__(s2): super().__init__()
            def on_solution_callback(s2):
                sols.append([[tuple(e for e, l in enumerate(c) if s2.Value(l)) for c in row] for row in X])
                if len(sols) >= cb_max: s2.StopSearch()
        st = s.Solve(m, CB())
    else:
        st = s.Solve(m)
        if st in (cp_model.FEASIBLE, cp_model.OPTIMAL) and X is not None:
            sols.append([[tuple(e for e, l in enumerate(c) if s.Value(l)) for c in row] for row in X])
    return s.StatusName(st), s.WallTime(), sols, s

def check(Gr, K, typ, T):
    return target_from(Gr, K, typ) == {k: v for k, v in T.items()}
