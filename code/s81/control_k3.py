"""Positive control for k3lift.py: PG(2,8), G = <Frobenius, cyclic shift of coordinates> (order 9, Z3 x Z3), K = each subgroup of index 3.
(1) X from the real plane; (2) D = X X* equals the counting formula
    D(R,R') = sum_{g in G} conj(chi(g)) * #{regular lines through p and g^-1 p'}     (lemma used for Heis: D = 26 I);
(3) lift(M, D) must not report a contradiction (it should find a lift).  Also a negative control: a wrong D must not be 'found' with the true X.
usage: python -I control_k3.py seconds"""
import sys, os, itertools
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
import idle
import k3lift

def mul(a, b):
    r = 0
    for i in range(3):
        if b >> i & 1: r ^= a << i
    for i in (4, 3):
        if r >> i & 1: r ^= 0b1011 << (i - 3)
    return r
inv = {a: next(b for b in range(1, 8) if mul(a, b) == 1) for a in range(1, 8)}
def norm(v):
    i = next(i for i in range(3) if v[i]); c = inv[v[i]]
    return tuple(mul(c, x) for x in v)
pts = sorted({norm(v) for v in itertools.product(range(8), repeat=3) if any(v)})
inc = lambda p, l: (mul(p[0], l[0]) ^ mul(p[1], l[1]) ^ mul(p[2], l[2])) == 0
sq = lambda v: norm(tuple(mul(x, x) for x in v)); rot = lambda v: norm((v[1], v[2], v[0]))
def power(f, n):
    def h(v):
        for _ in range(n): v = f(v)
        return v
    return h
G = {(i, j): (lambda i, j: (lambda v: power(rot, j)(power(sq, i)(v))))(i, j) for i in range(3) for j in range(3)}   # same action on points and on dual coordinates
def orbit(x): return sorted({g(x) for g in G.values()})
def reg_orbits():
    seen, out = set(), []
    for x in pts:
        if x in seen: continue
        o = orbit(x); seen |= set(o)
        if len(o) == 9: out.append(x)
    return out
P = reg_orbits(); L = reg_orbits()          # representatives of regular point / line orbits
regline = lambda l: len(orbit(l)) == 9
def line_through(p, q):
    return [l for l in pts if inc(p, l) and inc(q, l)]
W = [(1, 0), (0, 1), (-1, -1)]             # w^0, w^1, w^2 as a + b w
def add(x, y): return (x[0] + y[0], x[1] + y[1])
def scal(n, x): return (n * x[0], n * x[1])
ok_all = True
for (ka, kb) in [(1, 0), (0, 1), (1, 1), (1, 2)]:          # K = <sq^ka rot^kb>
    Kel = [((ka * s) % 3, (kb * s) % 3) for s in range(3)]
    g0 = next(g for g in G if g not in Kel)
    def coset(g):   # exponent j with g in K g0^j
        for j in range(3):
            if any(((k[0] + j * g0[0]) % 3, (k[1] + j * g0[1]) % 3) == g for k in Kel): return j
    M = [[sum(inc(p, G[g](l)) for g in G) for l in L] for p in P]
    X = [[(0, 0)] * len(L) for _ in P]
    for i, p in enumerate(P):
        for j, l in enumerate(L):
            x = (0, 0)
            for g in G:
                if inc(p, G[g](l)): x = add(x, W[coset(g)])
            X[i][j] = x
    D = [[(0, 0)] * len(P) for _ in P]
    for i in range(len(P)):
        for k in range(len(P)):
            t = (0, 0)
            for j in range(len(L)): t = add(t, k3lift.herm(X[i][j], X[k][j]))
            D[i][k] = t
    # counting formula
    F = [[(0, 0)] * len(P) for _ in P]
    for i, p in enumerate(P):
        for k, p2 in enumerate(P):
            t = (0, 0)
            for g in G:
                ginv = ((-g[0]) % 3, (-g[1]) % 3); q = G[ginv](p2)
                cnt = sum(1 for l in pts if inc(p, l) and inc(q, l) and regline(l))
                t = add(t, scal(cnt, W[(-coset(g)) % 3]))
            F[i][k] = t
    same = (D == F)
    res, X2, wall = k3lift.lift(M, D, float(sys.argv[1]))
    # entries: X2 must split M
    print(f"K=<sq^{ka} rot^{kb}>: regular orbits {len(P)}, D == formula: {same}, D diag {[d[0] for d in (D[i][i] for i in range(len(P)))]}, offdiag nonzero {sum(D[i][k] != (0,0) for i in range(len(P)) for k in range(len(P)) if i != k)}, lift: {res} ({wall:.1f}s)")
    Dbad = [row[:] for row in D]; Dbad[0][0] = (D[0][0][0] + 1, 0)
    res2, _, _ = k3lift.lift(M, Dbad, 20)
    print(f"   negative control (diagonal +1): {res2}")
    ok_all &= same and res == "found" and res2 != "found"
print("control", "OK" if ok_all else "FAILED")
