"""Own canonical form for N x N nonneg integer matrices under independent row and column
permutations (no transpose). Colour refinement on the weighted bipartite graph + individualisation,
canonical form = lexicographically smallest leaf matrix. Returns (form, rowperm, colperm) with
form = A[rowperm][:, colperm], so every claimed isomorphism is checkable explicitly.

usage: python -I canon7.py classes sol_25.txt ../g75_v2/A3_25_7.json
"""
import sys, json, ctypes, time

def set_idle():
    if sys.platform == 'win32':
        k = ctypes.windll.kernel32
        k.GetCurrentProcess.restype = ctypes.c_void_p
        k.SetPriorityClass.argtypes = [ctypes.c_void_p, ctypes.c_uint32]
        k.GetPriorityClass.argtypes = [ctypes.c_void_p]
        h = k.GetCurrentProcess()
        k.SetPriorityClass(h, 0x40)
        return hex(k.GetPriorityClass(h))
    return 'n/a'

def refine(A, rc, cc):
    """rc, cc: lists of ints (colours). Rows and columns are separate sides; colours are
    renumbered canonically (sorted signatures) and refinement is equitable."""
    n = len(A)
    while True:
        rs = [(rc[i], tuple(sorted((A[i][j], cc[j]) for j in range(n)))) for i in range(n)]
        cs = [(cc[j], tuple(sorted((A[i][j], rc[i]) for i in range(n)))) for j in range(n)]
        ru = sorted(set(rs)); cu = sorted(set(cs))
        rmap = {s: k for k, s in enumerate(ru)}; cmap = {s: k for k, s in enumerate(cu)}
        nrc = [rmap[s] for s in rs]; ncc = [cmap[s] for s in cs]
        if len(ru) == len(set(rc)) and len(cu) == len(set(cc)):
            return nrc, ncc
        rc, cc = nrc, ncc

def canon(A):
    n = len(A)
    best = [None, None, None]
    def leaf(rc, cc):
        rp = sorted(range(n), key=lambda i: rc[i]); cp = sorted(range(n), key=lambda j: cc[j])
        M = tuple(tuple(A[i][j] for j in cp) for i in rp)
        if best[0] is None or M < best[0]:
            best[0], best[1], best[2] = M, rp, cp
    def rec(rc, cc):
        rc, cc = refine(A, rc, cc)
        if len(set(rc)) == n and len(set(cc)) == n:
            leaf(rc, cc); return
        # target cell: rows first, smallest colour among non-singleton cells
        from collections import Counter
        r_cnt = Counter(rc)
        cand = [c for c in sorted(r_cnt) if r_cnt[c] > 1]
        if cand:
            t = cand[0]
            for v in [i for i in range(n) if rc[i] == t]:
                nrc = [2 * x + (1 if (x == t and i != v) else 0) for i, x in enumerate(rc)]
                rec(nrc, [2 * x for x in cc])
        else:
            c_cnt = Counter(cc)
            t = [c for c in sorted(c_cnt) if c_cnt[c] > 1][0]
            for v in [j for j in range(n) if cc[j] == t]:
                ncc = [2 * x + (1 if (x == t and j != v) else 0) for j, x in enumerate(cc)]
                rec([2 * x for x in rc], ncc)
    rec([0] * n, [0] * n)
    return best[0], best[1], best[2]

def check(A, n_plane):
    N = len(A); K = N - 1; L = N - 3; D = n_plane + L
    for i in range(N):
        assert all(x >= 0 for x in A[i]) and sum(A[i]) == K
        assert sum(A[j][i] for j in range(N)) == K
        for i2 in range(N):
            w = D if i == i2 else L
            assert sum(A[i][j] * A[i2][j] for j in range(N)) == w
            assert sum(A[j][i] * A[j][i2] for j in range(N)) == w

def read_sols(path):
    out = []
    for line in open(path):
        v = list(map(int, line.split()))
        if not v: continue
        N = int(round(len(v) ** 0.5))
        out.append([v[i * N:(i + 1) * N] for i in range(N)])
    return out

def main():
    pr = set_idle()
    mode = sys.argv[1]
    if mode == 'classes':
        t0 = time.time()
        mine = read_sols(sys.argv[2])
        N = len(mine[0]) if mine else 0
        forms = {}
        for A in mine:
            check(A, N + 1)
            f, rp, cp = canon(A)
            assert [list(r) for r in f] == [[A[i][j] for j in cp] for i in rp]
            forms.setdefault(f, A)
        print(f'mine: {len(mine)} solutions -> {len(forms)} classes ({time.time()-t0:.0f}s) priority {pr}')
        tr = {canon([list(c) for c in zip(*f)])[0] for f in forms}
        print(f'mine: transpose-closed: {tr == set(forms)}; transpose classes: {len({min(f, canon([list(c) for c in zip(*f)])[0]) for f in forms})}')
        if len(sys.argv) > 3:
            theirs = json.load(open(sys.argv[3]))
            tf = set()
            for B in theirs:
                check(B, N + 1)
                f, rp, cp = canon(B)
                assert [list(r) for r in f] == [[B[i][j] for j in cp] for i in rp]
                tf.add(f)
            print(f'theirs: {len(theirs)} matrices -> {len(tf)} classes')
            print(f'mine - theirs: {len(set(forms) - tf)}   theirs - mine: {len(tf - set(forms))}   common: {len(tf & set(forms))}')
        json.dump([[list(r) for r in f] for f in sorted(forms)], open(sys.argv[2] + '.classes.json', 'w'))

if __name__ == '__main__':
    main()
