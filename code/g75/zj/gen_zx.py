# Build inputs for zx.exe / zj. Group E (additive, elements 0..nE-1, 0 = identity), alpha, R fixed rows x G column groups (fixed column / 3-cycle).
import os, sys; sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
import itertools, math
sys.stdout.reconfigure(encoding="utf-8")

class Grp:
    def __init__(self, nE, sub, alpha):
        self.nE = nE; self.sub = sub; self.alpha = alpha
        self.add = [[None] * nE for _ in range(nE)]
        for p in range(nE):
            for q in range(nE): self.add[sub[p][q]][q] = p
        seen = set(); self.orbs = []
        for e in range(1, nE):
            if e in seen: continue
            o = [e]; x = alpha[e]
            while x != e: o.append(x); x = alpha[x]
            seen.update(o); self.orbs.append(tuple(o))
    def neg(self, e): return self.sub[0][e]

def z5sq():
    el = [(x, y) for x in range(5) for y in range(5)]
    ix = {e: i for i, e in enumerate(el)}
    sub = [[ix[((a[0] - b[0]) % 5, (a[1] - b[1]) % 5)] for b in el] for a in el]
    alpha = [ix[(y, (-x - y) % 5)] for (x, y) in el]
    return Grp(25, sub, alpha)

def zp(p, a):
    return Grp(p, [[(x - y) % p for y in range(p)] for x in range(p)], [(a * x) % p for x in range(p)])

def fixed_opts(Gr, a):
    out = []
    for eps in (0, 1):
        if (a - eps) < 0: continue
        if all(len(o) == 3 for o in Gr.orbs):
            if (a - eps) % 3: continue
            for c in itertools.combinations(Gr.orbs, (a - eps) // 3):
                out.append(tuple(sorted([0] * eps + [e for o in c for e in o])))
        else:
            raise ValueError
    return out

def cyc_opts(Gr, a, anchor):
    if not anchor:
        return list(itertools.combinations(range(Gr.nE), a))
    out = []
    for K in itertools.combinations(range(Gr.nE), a):
        if K[0] != 0: continue
        # translation representative: lexicographically smallest of K - p (p in K)
        best = min(tuple(sorted(Gr.sub[x][p] for x in K)) for p in K)
        if best == K: out.append(K)
    return out

def targets(Gr, A, typ, n, planted=None):
    R = len(A); Gn = len(typ)
    T = [[None] * R for _ in range(R)]
    for x in range(R):
        for y in range(R):
            if planted is not None:
                t = [0] * Gr.nE
                for g in range(Gn):
                    for p in planted[x][g]:
                        for q in planted[y][g]:
                            d = Gr.sub[p][q]
                            if typ[g]:
                                for _ in range(3): t[d] += 1; d = Gr.alpha[d]
                            else: t[d] += 1
                T[x][y] = t
            else:
                S = sum((3 if typ[g] else 1) * A[x][g] * A[y][g] for g in range(Gn))
                dl = n if x == y else 0
                assert (S - dl) % Gr.nE == 0, (x, y, S)
                T[x][y] = [(S - dl) // Gr.nE + (dl if e == 0 else 0) for e in range(Gr.nE)]
    return T

def order_cells(Gr, A, typ):
    R = len(A); Gn = len(typ)
    anchored = set(); order = []; left = set(range(R))
    def ncnt(u, g, anc):
        a = A[u][g]
        if typ[g] == 0: return len(fixed_opts(Gr, a))
        if g in anc: return math.comb(Gr.nE, a)
        return max(1, math.comb(Gr.nE, a) // Gr.nE)
    while left:
        best = None
        for u in left:
            cost = sum(math.log(ncnt(u, g, anchored)) for g in range(Gn) if A[u][g])
            # the more differences shared with already placed rows, the stronger
            share = sum((3 if typ[g] else 1) * A[u][g] * A[v][g] for v in range(R) if v not in left for g in range(Gn))
            key = (cost - 0.5 * share, u)
            if best is None or key < best: best = key; bu = u
        cells = [g for g in range(Gn) if A[bu][g]]
        cells.sort(key=lambda g: ncnt(bu, g, anchored))
        for g in cells:
            anchor = typ[g] == 1 and g not in anchored
            order.append((bu, g, anchor))
            if typ[g] == 1: anchored.add(g)
        left.remove(bu)
    return order

def write(fn, name, Gr, A, typ, n, planted=None, order=None, sym=True):
    R = len(A); Gn = len(typ)
    T = targets(Gr, A, typ, n, planted)
    if order is None: order = order_cells(Gr, A, typ)
    L = [name, str(Gr.nE)]
    for p in range(Gr.nE): L.append(' '.join(map(str, Gr.sub[p])))
    L.append(' '.join(map(str, Gr.alpha)))
    L.append('%d %d' % (R, Gn)); L.append(' '.join(map(str, typ)))
    for u in range(R): L.append(' '.join(map(str, A[u])))
    for x in range(R):
        for y in range(R): L.append(' '.join(map(str, T[x][y])))
    L.append(str(len(order)))
    opts_all = []
    for (u, g, anchor) in order:
        a = A[u][g]
        ops = fixed_opts(Gr, a) if typ[g] == 0 else cyc_opts(Gr, a, anchor)
        opts_all.append(ops)
        L.append('%d %d %d' % (u, g, len(ops)))
        for K in ops: L.append(' '.join(map(str, K)))
    anc = [k for k, (u, gg, an) in enumerate(order) if an]
    L.append('%d %s' % (len(anc), ' '.join(map(str, anc))))
    S = sym_group(Gr) if sym else [list(range(Gr.nE))]
    L.append(str(len(S)))
    for p in S: L.append(' '.join(map(str, p)))
    open(fn, 'w').write('\n'.join(L) + '\n')
    return order, opts_all

def sub_to_A(sub):
    """sub of subs_distinct.json (column tuple: 7 fixed columns, 6 cycles) -> 7 rows x 14 groups (the last one is the boundary cycle, all entries 1)"""
    f, c = sub
    A = [[f[j][i] for j in range(7)] + [c[j][i] for j in range(6)] + [1] for i in range(7)]
    typ = [0] * 7 + [1] * 7
    return A, typ

def sym_group(Gr):
    """Automorphisms of E that preserve the group generated by alpha (s alpha s^-1 in {alpha, alpha^-1}). Linear maps for Z5^2, multiplications for Z_p."""
    nE = Gr.nE; al = Gr.alpha
    ainv = [0] * nE
    for e in range(nE): ainv[al[e]] = e
    out = []
    if nE == 25:
        el = [(x, y) for x in range(5) for y in range(5)]; ix = {e: i for i, e in enumerate(el)}
        for a, b, c, d in itertools.product(range(5), repeat=4):
            if (a * d - b * c) % 5 == 0: continue
            s = [ix[((a * x + b * y) % 5, (c * x + d * y) % 5)] for (x, y) in el]
            sa = [s[al[e]] for e in range(nE)]
            if all(sa[e] == al[s[e]] for e in range(nE)) or all(sa[e] == ainv[s[e]] for e in range(nE)): out.append(s)
    else:
        for c in range(1, nE):
            s = [(c * x) % nE for x in range(nE)]
            sa = [s[al[e]] for e in range(nE)]
            if all(sa[e] == al[s[e]] for e in range(nE)) or all(sa[e] == ainv[s[e]] for e in range(nE)): out.append(s)
    # check that these are additive automorphisms
    for s in out:
        for p in range(nE):
            for q in range(nE): assert s[Gr.sub[p][q]] == Gr.sub[s[p]][s[q]]
    return out
