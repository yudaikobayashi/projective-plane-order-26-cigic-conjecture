# Positive control: PG(2,8), E=<diag(1,w,w^5)> (order 7), rho = coordinate cycle o Frobenius (fixes a Fano subplane PG(2,2)).
# Build the JOINT instance (fixed general point orbits x all regular line orbits, and all regular point orbits x fixed general line orbits)
# from the real plane, check the real K satisfies both families, enumerate all anchored solutions, compare with the images
# of the real K under Aut(E) (units) x per-group (alpha^i, translation); then alpha-invariant fake targets.
import itertools, random
from vjoint import *
print('priority', hex(set_idle()))
def gmul(a, b):
    r = 0
    for i in range(3):
        if b >> i & 1: r ^= a << i
    for i in (4, 3):
        if r >> i & 1: r ^= 0b1011 << (i - 3)
    return r
w = 2; W = [1]
for i in range(6): W.append(gmul(W[-1], w))
inv = {a: next(b for b in range(1, 8) if gmul(a, b) == 1) for a in range(1, 8)}
def norm(v):
    c = next(x for x in v if x); ic = inv[c]; return tuple(gmul(ic, x) for x in v)
pts = sorted(set(norm(v) for v in itertools.product(range(8), repeat=3) if any(v)))
dot = lambda p, l: gmul(p[0], l[0]) ^ gmul(p[1], l[1]) ^ gmul(p[2], l[2])
s = 5
def E(i, p): return norm((p[0], gmul(W[i % 7], p[1]), gmul(W[(s * i) % 7], p[2])))
def El(i, l): return norm((l[0], gmul(W[(-i) % 7], l[1]), gmul(W[(-s * i) % 7], l[2])))
def rho(p): return norm((gmul(p[2], p[2]), gmul(p[0], p[0]), gmul(p[1], p[1])))
def rhol(l):
    ps = [rho(p) for p in pts if dot(p, l) == 0]
    return next(m for m in pts if all(dot(p, m) == 0 for p in ps))
for p in pts:
    for l in pts: assert (dot(p, l) == 0) == (dot(E(1, p), El(1, l)) == 0) == (dot(rho(p), rhol(l)) == 0)
al = [a for a in range(1, 7) if all(rho(E(1, p)) == E(a, rho(p)) for p in pts)]; a = al[0]
nz = lambda v: sum(1 for x in v if x)
def orbits(S, act):
    seen = set(); out = []
    for x in S:
        if x in seen: continue
        o = [act(i, x) for i in range(7)]; assert len(set(o)) == 7
        seen.update(o); out.append(o)
    return out
po = orbits([p for p in pts if nz(p) == 3], E) + orbits([p for p in pts if nz(p) == 2], E)   # general + edge points (28? here 7+... )
lo = orbits([l for l in pts if nz(l) == 3], El) + orbits([l for l in pts if nz(l) == 2], El)  # general lines + vertex pencils
def groups_of(orbs, rh, gen):
    where = {x: i for i, o in enumerate(orbs) for x in o}
    fixed, cyc = [], []; seen = set()
    for i, o in enumerate(orbs):
        if i in seen: continue
        j = where[rh(o[0])]
        if j == i:
            f = [x for x in o if rh(x) == x]; assert len(f) == 1 and gen(f[0]); fixed.append(f[0]); seen.add(i)
        else:
            cyc.append(o[0]); seen.update([i, j, where[rh(rh(o[0]))]])
    return fixed, cyc
fr, rcyc = groups_of(po, rho, lambda p: nz(p) == 3)
fc, ccyc = groups_of(lo, rhol, lambda l: nz(l) == 3)
print('fixed rows', len(fr), 'row cycles', len(rcyc), 'fixed cols', len(fc), 'col cycles', len(ccyc))
inc = lambda p, l: tuple(sorted(i for i in range(7) if dot(E(i, p), l) == 0))
K = {}
for u, p in enumerate(fr):
    for f, l in enumerate(fc): K['B', u, f] = inc(p, l)
    for g, l in enumerate(ccyc):
        K['R', u, g] = inc(p, l)
        assert sorted(inc(p, rhol(l))) in (sorted((a * x) % 7 for x in K['R', u, g]), sorted((pow(a, 5, 7) * x) % 7 for x in K['R', u, g]))
for f, l in enumerate(fc):
    for t, p in enumerate(rcyc):
        K['C', t, f] = inc(p, l)
        assert sorted(inc(rho(p), l)) in (sorted((a * x) % 7 for x in K['C', t, f]), sorted((pow(a, 5, 7) * x) % 7 for x in K['C', t, f]))
F = [[len(K['B', u, f]) for f in range(len(fc))] for u in range(len(fr))]
RC = [[len(K['R', u, g]) for g in range(len(ccyc))] for u in range(len(fr))]
CR = [[len(K['C', t, f]) for t in range(len(rcyc))] for f in range(len(fc))]
print('F', F); print('RC', RC); print('CR', CR)
Gr = zp(7, a)
size, rows, cols = lines_of(F, RC, CR)
T = all_targets(Gr, size, rows, cols, 8)
print('real K satisfies row+col conditions:', check(Gr, K, size, rows, cols, T))
m, X = build(Gr, size, rows, cols, T)
st, tm, sols, _ = solve(m, X, enum=True)
print('enumerate (translation anchors only):', st, 'solutions', len(sols), '%.2fs' % tm)
# images of real K: unit c on everything, then per col-group g: x -> a^i x + t (rows), per row-group t: x -> a^j x + s (cols), anchored
def anchored_images(K0):
    out = set()
    gk = sorted(set(('R', k[2]) for k in K0 if k[0] == 'R') | set(('C', k[1]) for k in K0 if k[0] == 'C'))
    def members(g):
        return sorted([k for k in K0 if (k[0], k[2] if k[0] == 'R' else k[1]) == g], key=lambda k: k[1] if k[0] == 'R' else k[2])
    for c in range(1, 7):
        K1 = {k: tuple(sorted((c * x) % 7 for x in v)) for k, v in K0.items()}
        opts = []
        for g in gk:
            ms = members(g); anc = next(k for k in ms if size[k])
            opts.append([(ms, i, tt) for i in range(3) for tt in range(7) if 0 in [((pow(a, i, 7) * x + tt) % 7) for x in K1[anc]]])
        for ch in itertools.product(*opts):
            K2 = dict(K1)
            for ms, i, tt in ch:
                for k in ms: K2[k] = tuple(sorted((pow(a, i, 7) * x + tt) % 7 for x in K1[k]))
            out.add(tuple(sorted(K2.items())))
    return out
imgs = anchored_images(K)
ok_imgs = all(check(Gr, dict(x), size, rows, cols, T) for x in imgs)
sset = set(tuple(sorted(S.items())) for S in sols)
print('images of real K (units x per-group alpha^i,t):', len(imgs), 'all satisfy:', ok_imgs, ' solutions == images:', sset == imgs)
rng = random.Random(11); nf = nc = 0
orbs = [o for o in Gr.orbs if len(o) == 3]
while nf < 20:
    fam = rng.choice('rc'); Ls = rows if fam == 'r' else cols
    i, j = sorted(rng.sample(range(len(Ls)), 2)); o1, o2 = rng.sample(orbs, 2)
    T2 = {k: list(v) for k, v in T.items()}
    if any(T2[fam, i, j][e] == 0 for e in o1): continue
    for e in o1: T2[fam, i, j][e] -= 1
    for e in o2: T2[fam, i, j][e] += 1
    m, X = build(Gr, size, rows, cols, T2)
    st, tm, _, _ = solve(m, X)
    nf += 1; nc += st == 'INFEASIBLE'; print('fake', fam, i, j, st, '%.2fs' % tm, flush=True)
print('alpha-invariant fakes', nf, 'infeasible', nc)
