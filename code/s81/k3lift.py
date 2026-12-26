"""First lift of a Heis matrix M: the orbit matrix of K3 (the maximal subgroup without Fano elements), omega-component.
Unknown X (24x24 over Z[w], w^3 = 1): x = c0 + c1 w + c2 w^2 with c >= 0, c0+c1+c2 = M[R][T];  condition X X* = D (Hermitian, given; = 26 I for Heis).
Gauge: if D is diagonal, phases of the 1-entries on a spanning forest of the bipartite graph of 1-entries are fixed to 1
(row and column phases); otherwise only column phases (one 1-entry per column).
library: lift(M, D, seconds, workers=2, gauge=True) -> ("found", X) | ("contradiction", None) | ("undecided", None);  X entries as (a, b) = a + b w.
usage: python -I k3lift.py solutions.log|cpsym_solutions.json seconds [maxcases]"""
import sys, os, json, re, ast, itertools, time
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
import idle
from ortools.sat.python import cp_model

def options(m):
    return sorted(set((c0 - c2, c1 - c2) for c0 in range(m + 1) for c1 in range(m + 1 - c0) for c2 in [m - c0 - c1]))

def herm(x, y):
    """(a+bw) * conj(a'+b'w) = (aa'+bb'-ab') + (ba'-ab') w"""
    (a, b), (c, d) = x, y
    return (a * c + b * d - a * d, b * c - a * d)

def lift(M, D, seconds, workers=2, gauge=True, seed=0):
    nr, nc = len(M), len(M[0])
    md = cp_model.CpModel()
    A, B, fixed = {}, {}, {}
    # gauge: spanning forest on 1-entries
    forest = set()
    diag = all(tuple(D[i][k]) == (0, 0) for i in range(nr) for k in range(nr) if i != k)
    if gauge and not diag:
        # row phases change the off-diagonal entries of D: only column phases are free -> fix one 1-entry in each column
        for j in range(nc):
            for i in range(nr):
                if M[i][j] == 1: forest.add((i, j)); break
    elif gauge:
        parent = list(range(nr + nc))
        def find(u):
            while parent[u] != u: parent[u] = parent[parent[u]]; u = parent[u]
            return u
        for i in range(nr):
            for j in range(nc):
                if M[i][j] == 1 and find(i) != find(nr + j): parent[find(i)] = find(nr + j); forest.add((i, j))
    for i in range(nr):
        for j in range(nc):
            m = M[i][j]
            if m == 0: fixed[i, j] = (0, 0); continue
            if (i, j) in forest: fixed[i, j] = (1, 0); continue
            ops = options(m)
            a = md.NewIntVar(-m, m, ""); b = md.NewIntVar(-m, m, "")
            md.AddAllowedAssignments([a, b], ops); A[i, j] = a; B[i, j] = b
    def val(i, j): return fixed[i, j] if (i, j) in fixed else (A[i, j], B[i, j])
    def mul(u, v, mu, mv):
        if isinstance(u, int) or isinstance(v, int): return u * v
        p = md.NewIntVar(-mu * mv, mu * mv, ""); md.AddMultiplicationEquality(p, [u, v]); return p
    for i in range(nr):
        for k in range(i, nr):
            re_, im_ = [], []
            for j in range(nc):
                if M[i][j] == 0 or M[k][j] == 0: continue
                (a, b), (c, d) = val(i, j), val(k, j); mi, mk = M[i][j], M[k][j]
                if i == k:
                    aa = mul(a, a, mi, mi); bb = mul(b, b, mi, mi); ab = mul(a, b, mi, mi)
                    re_.append(aa + bb - ab)
                else:
                    ac = mul(a, c, mi, mk); bd = mul(b, d, mi, mk); ad = mul(a, d, mi, mk); bc = mul(b, c, mi, mk)
                    re_.append(ac + bd - ad); im_.append(bc - ad)
            md.Add(sum(re_) == D[i][k][0])
            if i != k: md.Add(sum(im_) == D[i][k][1])
    s = cp_model.CpSolver(); s.parameters.max_time_in_seconds = seconds; s.parameters.num_workers = workers; s.parameters.random_seed = seed
    st = s.StatusName(s.Solve(md))
    if st in ("OPTIMAL", "FEASIBLE"):
        X = [[(fixed[i, j] if (i, j) in fixed else (s.Value(A[i, j]), s.Value(B[i, j]))) for j in range(nc)] for i in range(nr)]
        # independent check
        for i in range(nr):
            for k in range(nr):
                tot = (0, 0)
                for j in range(nc):
                    h = herm(X[i][j], X[k][j]); tot = (tot[0] + h[0], tot[1] + h[1])
                assert tot == tuple(D[i][k]), (i, k, tot, D[i][k])
        return "found", X, s.WallTime()
    return ("contradiction" if st == "INFEASIBLE" else "undecided"), None, s.WallTime()

def conjD(n, v=26):
    return [[(v if i == k else 0, 0) for k in range(n)] for i in range(n)]

if __name__ == "__main__":
    import verify
    f, sec = sys.argv[1], float(sys.argv[2]); maxc = int(sys.argv[3]) if len(sys.argv) > 3 else 10 ** 9
    cases = []
    if f.endswith(".json"):
        for d in json.load(open(f)): cases.append((d["name"], d["M"]))
    else:
        for line in open(f):
            m = re.match(r"SOLUTION cand (\d+) a0 (\d+) kappa (\(.*\)) eta (\(.*\)) rows (.*)", line)
            if not m: continue
            e, k, y, M = verify.from_z3(ast.literal_eval(m.group(3)), ast.literal_eval(m.group(4)), [list(map(int, r.split())) for r in m.group(5).split("/")], int(m.group(2)))
            cases.append((f"cand{m.group(1)}_a0{m.group(2)}", M.tolist()))
    for name, M in cases[:maxc]:
        res, X, wall = lift(M, conjD(24), sec)
        print(f"{name}: K3 lift {res}  wall {wall:.1f}s", flush=True)
