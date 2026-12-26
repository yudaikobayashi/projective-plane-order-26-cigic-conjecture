# In PG(2,q) (q = 2^k) build the triangle-type group E = {diag(1, w^i, w^{s i})} and a rho of order 3,
# and extract, with rho-equivariant representatives, the count matrix, the group ring cells K_c in E = Z_{q-1}, and alpha (positive control).
import itertools
def gf(k, poly):
    q = 1 << k
    exp = [0] * (2 * q); log = [0] * q
    x = 1
    for i in range(q - 1):
        exp[i] = x; log[x] = i
        x <<= 1
        if x & q: x ^= poly
    for i in range(q - 1, 2 * q): exp[i] = exp[i - (q - 1)]
    def mul(a, b):
        if a == 0 or b == 0: return 0
        return exp[log[a] + log[b]]
    def inv(a): return exp[(q - 1 - log[a]) % (q - 1)]
    return q, mul, inv, exp, log
def normalize(v, mul, inv):
    for c in v:
        if c:
            ic = inv(c); return tuple(mul(ic, x) for x in v)
def build(k, poly, s, rho):
    """rho: function on vectors (linear or semilinear), returns vector"""
    q, mul, inv, exp, log = gf(k, poly)
    m = q - 1
    pts = sorted(set(normalize(v, mul, inv) for v in itertools.product(range(q), repeat=3) if any(v)))
    pidx = {p: i for i, p in enumerate(pts)}
    def dot(a, b):
        r = 0
        for x, y in zip(a, b): r ^= mul(x, y)
        return r
    lines = pts  # dual coords
    on = [[dot(p, l) == 0 for l in lines] for p in pts]
    def eact(i, v):   # diag(1, w^i, w^{s i}) on point
        return normalize((v[0], mul(exp[i % m], v[1]), mul(exp[(s * i) % m], v[2])), mul, inv)
    def eact_line(i, l):  # line coords transform by inverse transpose: diag(1, w^-i, w^-si)
        return normalize((l[0], mul(exp[(-i) % m], l[1]), mul(exp[(-s * i) % m], l[2])), mul, inv)
    def rp(v): return normalize(rho(v, mul), mul, inv)
    # rho on lines: image of line = set of images of its points
    def rl(l):
        ps = [p for p in pts if dot(p, l) == 0]
        img = [rp(p) for p in ps]
        for l2 in lines:
            if all(dot(p, l2) == 0 for p in img[:2]): return l2
    nz = lambda v: sum(1 for x in v if x)
    gen_pts = [p for p in pts if nz(p) == 3]; side_pts = [p for p in pts if nz(p) == 2]
    gen_lines = [l for l in lines if nz(l) == 3]; pen_lines = [l for l in lines if nz(l) == 2]
    def orbits(S, act):
        seen = set(); out = []
        for x in S:
            if x in seen: continue
            o = [act(i, x) for i in range(m)]
            assert len(set(o)) == m
            seen.update(o); out.append(o)
        return out
    def eq_reps(orbs, rmap, act):
        """ρ-equivariant reps: returns list of reps and permutation pi on orbits (rho maps orbit i to pi[i])"""
        where = {}
        for i, o in enumerate(orbs):
            for x in o: where[x] = i
        pi = [where[rmap(o[0])] for o in orbs]
        reps = [None] * len(orbs)
        for i in range(len(orbs)):
            if reps[i] is not None: continue
            if pi[i] == i:
                fx = [x for x in orbs[i] if rmap(x) == x]
                assert len(fx) == 1, (i, len(fx))
                reps[i] = fx[0]
            else:
                x = orbs[i][0]
                j = i
                for _ in range(3):
                    reps[j] = x; x = rmap(x); j = pi[j]
                assert x == reps[i]
        return reps, pi
    po = orbits(gen_pts, eact) + orbits(side_pts, eact)
    lo = orbits(gen_lines, eact_line) + orbits(pen_lines, eact_line)
    prep, ppi = eq_reps(po, rp, eact)
    lrep, lpi = eq_reps(lo, rl, eact_line)
    # alpha: rho e rho^-1 = e^a: test on a generic point
    x0 = gen_pts[0]
    a = None
    for aa in range(1, m):
        if all(rp(eact(1, x)) == eact(aa, rp(x)) for x in gen_pts[:5]): a = aa; break
    assert a is not None
    R = len(po)
    K = [[sorted(i for i in range(m) if dot(eact(i, prep[u]), lrep[v]) == 0) for v in range(R)] for u in range(R)]
    return dict(m=m, alpha=a, K=K, ppi=ppi, lpi=lpi, ngen=len(po) - 3, prep=prep, lrep=lrep)
