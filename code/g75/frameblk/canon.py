# Canonical form of a non-negative integer matrix A (rows x columns): equal for matrices equivalent under independent row and column permutations.
# Colour refinement (row colour = (own colour, counts per column colour and value), renumbered lexicographically; columns likewise) + exhaustive individualisation; the minimum leaf matrix is taken.
# Refinement numbers colours by the lexicographic order of signatures, so it is permutation-equivariant; the minimum over leaves is canonical.
import numpy as np

def _refine(A, rc, cc, W):
    while True:
        nr = rc.max() + 1; nc = cc.max() + 1
        Oc = np.eye(nc, dtype=np.int64)[cc]          # one-hot of the column colours
        Or = np.eye(nr, dtype=np.int64)[rc]
        sr = [rc[:, None]] + [(A == w).astype(np.int64) @ Oc for w in W]
        sc = [cc[:, None]] + [(A == w).astype(np.int64).T @ Or for w in W]
        _, rc2 = np.unique(np.hstack(sr), axis=0, return_inverse=True)
        _, cc2 = np.unique(np.hstack(sc), axis=0, return_inverse=True)
        rc2 = rc2.ravel(); cc2 = cc2.ravel()
        if rc2.max() == rc.max() and cc2.max() == cc.max():
            return rc2, cc2
        rc, cc = rc2, cc2

def canon(A, limit=200000):
    A = np.asarray(A, dtype=np.int64)
    R, C = A.shape
    W = [w for w in np.unique(A) if w != 0]
    best = [None]; leaves = [0]
    def rec(rc, cc):
        rc, cc = _refine(A, rc, cc, W)
        if rc.max() + 1 == R and cc.max() + 1 == C:
            leaves[0] += 1
            if leaves[0] > limit: raise RuntimeError('canon: too many leaves')
            P = A[np.argsort(rc)][:, np.argsort(cc)]
            key = P.tobytes()
            if best[0] is None or key < best[0]: best[0] = key
            return
        # first non-singleton cell (smallest colour number), rows first
        cr = np.bincount(rc); ccn = np.bincount(cc)
        if (cr > 1).any():
            col = int(np.nonzero(cr > 1)[0][0])
            for v in np.nonzero(rc == col)[0]:
                rc2 = rc * 2 + 1; rc2[v] -= 1
                rec(rc2, cc.copy())
        else:
            col = int(np.nonzero(ccn > 1)[0][0])
            for v in np.nonzero(cc == col)[0]:
                cc2 = cc * 2 + 1; cc2[v] -= 1
                rec(rc.copy(), cc2)
    rec(np.zeros(R, dtype=np.int64), np.zeros(C, dtype=np.int64))
    return best[0]

if __name__ == '__main__':
    rng = np.random.default_rng(1)
    for _ in range(20):
        A = rng.integers(0, 3, size=(9, 9))
        P = A[rng.permutation(9)][:, rng.permutation(9)]
        assert canon(A) == canon(P)
    print('ok')


def automorphisms(A, limit=200000):
    """All automorphisms (row permutation p, column permutation q) of A: A[p[i]][q[j]] = A[i][j]. Same search as canon; the minimal leaves form one orbit of Aut."""
    A = np.asarray(A, dtype=np.int64)
    R, C = A.shape
    W = [w for w in np.unique(A) if w != 0]
    best = [None, []]; leaves = [0]
    def rec(rc, cc):
        rc, cc = _refine(A, rc, cc, W)
        if rc.max() + 1 == R and cc.max() + 1 == C:
            leaves[0] += 1
            if leaves[0] > limit: raise RuntimeError('aut: too many leaves')
            pr, pc = np.argsort(rc), np.argsort(cc)
            key = A[pr][:, pc].tobytes()
            if best[0] is None or key < best[0]: best[0] = key; best[1] = [(pr, pc)]
            elif key == best[0]: best[1].append((pr, pc))
            return
        cr = np.bincount(rc); ccn = np.bincount(cc)
        if (cr > 1).any():
            col = int(np.nonzero(cr > 1)[0][0])
            for v in np.nonzero(rc == col)[0]:
                rc2 = rc * 2 + 1; rc2[v] -= 1; rec(rc2, cc.copy())
        else:
            col = int(np.nonzero(ccn > 1)[0][0])
            for v in np.nonzero(cc == col)[0]:
                cc2 = cc * 2 + 1; cc2[v] -= 1; rec(rc.copy(), cc2)
    rec(np.zeros(R, dtype=np.int64), np.zeros(C, dtype=np.int64))
    pr0, pc0 = best[1][0]
    out = []
    for pr, pc in best[1]:
        # position k receives pr0[k] and pr[k] -> p: pr0[k] -> pr[k]
        p = np.empty(R, dtype=np.int64); p[pr0] = pr
        q = np.empty(C, dtype=np.int64); q[pc0] = pc
        assert (A[np.ix_(p, q)] == A).all()
        out.append((tuple(p.tolist()), tuple(q.tolist())))
    return out


def rho_classes(A, f):
    """Automorphisms of order 3 with exactly f fixed rows and f fixed columns, up to conjugation in Aut(A)."""
    auts = automorphisms(A)
    Aset = set(auts)
    def mul(x, y):   # (x y)(i) = x(y(i))
        return (tuple(x[0][i] for i in y[0]), tuple(x[1][i] for i in y[1]))
    def inv(x):
        p = [0] * len(x[0]); q = [0] * len(x[1])
        for i, v in enumerate(x[0]): p[v] = i
        for i, v in enumerate(x[1]): q[v] = i
        return (tuple(p), tuple(q))
    idt = (tuple(range(len(A))), tuple(range(len(A[0]))))
    if f == len(A): return [idt], len(auts)        # r = 0: rho is trivial on A
    cand = [g for g in auts if g != idt and mul(g, mul(g, g)) == idt
            and sum(1 for i, v in enumerate(g[0]) if i == v) == f and sum(1 for i, v in enumerate(g[1]) if i == v) == f]
    reps = []; seen = set()
    for g in cand:
        if g in seen: continue
        reps.append(g)
        for h in auts: seen.add(mul(h, mul(g, inv(h))))
    return reps, len(auts)
