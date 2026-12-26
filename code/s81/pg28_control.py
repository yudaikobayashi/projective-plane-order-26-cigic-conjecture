"""Positive control: PG(2,8) with a group S of order 27 fixing the antiflag (P,L), transitive on L.
Model: points = nonzero (u,z), u in GF(64) (= GF(8)^2), z in GF(8), modulo GF(8)^*.
Incidence of (u,z) with line [v,s]: Tr_{64/8}(u v) + z s = 0.
S = < u->beta u (beta of order 9),  (u,z)->(u^4,z^4) >.  Prints the orbit matrix in the
format 'idx a0 | c | w | rows' read by 'enum canon 8'."""
import ctypes
try: ctypes.windll.kernel32.SetPriorityClass(ctypes.windll.kernel32.GetCurrentProcess(), 0x40)
except Exception: pass
MOD = 0b1000011  # x^6+x+1 (primitive)
def mul(a, b):
    r = 0
    while b:
        if b & 1: r ^= a
        b >>= 1; a <<= 1
        if a & 64: a ^= MOD
    return r
def pw(a, e):
    r = 1
    while e:
        if e & 1: r = mul(r, a)
        a = mul(a, a); e >>= 1
    return r
g = 2
assert len({pw(g, k) for k in range(63)}) == 63
F8 = [0] + [pw(g, 9 * k) for k in range(7)]
F8s = F8[1:]
tr = lambda a: a ^ pw(a, 8)
beta = pw(g, 7)
assert pw(beta, 9) == 1 and pw(beta, 3) != 1
def norm(u, z):
    for lam in F8s:
        pass
    # canonical representative: min over scalings
    return min((mul(lam, u), mul(lam, z)) for lam in F8s)
pts = sorted({norm(u, z) for u in range(64) for z in F8 if (u, z) != (0, 0)})
assert len(pts) == 73
lines = pts[:]  # same coordinates [v,s]
inc = {(p, l) for p in pts for l in lines if tr(mul(p[0], l[0])) ^ mul(p[1], l[1]) == 0}
assert all(sum((p, l) in inc for l in lines) == 9 for p in pts)
# generators act on points and lines the same way (form is invariant)
gens = [lambda p: norm(mul(beta, p[0]), p[1]), lambda p: norm(pw(p[0], 4), pw(p[1], 4))]
# line action for beta: need Tr(beta u v') = Tr(u v) -> v' = beta^{-1} v
ginvl = [lambda l: norm(mul(pw(beta, 8), l[0]), l[1]), lambda l: norm(pw(l[0], 4), pw(l[1], 4))]
for gp, gl in zip(gens, ginvl):
    assert all(((gp(p), gl(l)) in inc) == ((p, l) in inc) for p in pts for l in lines)
# group elements as point perms
def close(gs, X):
    idx = {x: i for i, x in enumerate(X)}
    perms = [tuple(idx[f(x)] for x in X) for f in gs]
    grp = {tuple(range(len(X)))}; frontier = list(grp)
    while frontier:
        new = []
        for h in frontier:
            for p in perms:
                k = tuple(p[h[i]] for i in range(len(X)))
                if k not in grp: grp.add(k); new.append(k)
        frontier = new
    return grp
GP = close(gens, pts); GL = close(ginvl, lines)
assert len(GP) == 27 and len(GL) == 27
def orbits(grp, X):
    seen = set(); out = []
    for i in range(len(X)):
        if i in seen: continue
        o = {h[i] for h in grp}; seen |= o; out.append(sorted(o))
    return out
po = orbits(GP, pts); lo = orbits(GL, lines)
P = pts.index(norm(0, 1)); Lline = lines.index(norm(0, 1))
Lpts = [i for i in range(73) if (pts[i], lines[Lline]) in inc]
Ppencil = [j for j in range(73) if (pts[P], lines[j]) in inc]
print("point orbit sizes", sorted(len(o) for o in po), "line orbit sizes", sorted(len(o) for o in lo))
Om = [o for o in po if len(o) == 9 and set(o) != set(Lpts)]
La = [o for o in lo if len(o) == 9 and set(o) != set(Ppencil)]
assert len(Om) == 1 and len(La) == 1
Om, La = Om[0], La[0]
Rs = [o for o in po if len(o) == 27]; Ts = [o for o in lo if len(o) == 27]
def a(O, Lam):  # points of O on one line of Lam
    l = lines[Lam[0]]; return sum((pts[i], l) in inc for i in O)
a0 = a(Om, La)
c = [a(Ri, La) // 3 for Ri in Rs]; assert all(a(Ri, La) % 3 == 0 for Ri in Rs)
w = [a(Om, Tj) for Tj in Ts]
Am = [[a(Ri, Tj) for Tj in Ts] for Ri in Rs]
print("0 %d | %s | %s | %s" % (a0, " ".join(map(str, c)), " ".join(map(str, w)), " / ".join(" ".join(map(str, r)) for r in Am)))
