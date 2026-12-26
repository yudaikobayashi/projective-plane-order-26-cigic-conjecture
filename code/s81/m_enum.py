"""Independent count of the Z3-symmetric Heis matrices M of one S81 candidate (cross-check of z3sym.py's enumeration).
Conditions re-derived from ../p3_heis_v4 §1 with k_c(R_i^t) = kap_{c-t}(i), y_c(T_j^d) = eta_{c-d}(j),
a(R_i^t, T_j^d) = b[i][j][d-t], arrows e(c,c+delta) = eps[delta] (none: eps = 0; cycle: eps = (0,1,0)).
usage: python -I -B m_enum.py cand [cand ...]"""
import sys, os
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
import time
import numpy as np
import idlev

def load(k):
    line = open(os.path.join(os.path.dirname(os.path.abspath(__file__)), "orbmat_n26.txt")).readlines()[k]
    p = line.split("|")
    idx, a0 = map(int, p[0].split())
    C = list(map(int, p[1].split())); W = list(map(int, p[2].split()))
    A = [list(map(int, r.split())) for r in p[3].split("/")]
    assert idx == k
    return a0, C, W, A

def triples(s): return [(a, b, s - a - b) for a in range(s + 1) for b in range(s + 1 - a)]

def assignments(cs, sums, sq, cross):
    out = []
    def go(i, acc, s, q, x):
        if i == len(cs):
            if s == sums and q == sq and x == cross: out.append(tuple(acc))
            return
        for t in triples(cs[i]):
            s2 = [s[m] + t[m] for m in range(3)]
            q2 = q + sum(v * v for v in t); x2 = x + t[0] * t[1] + t[1] * t[2] + t[2] * t[0]
            if all(s2[m] <= sums[m] for m in range(3)) and q2 <= sq and x2 <= cross:
                go(i + 1, acc + [t], s2, q2, x2)
    go(0, [], [0, 0, 0], 0, 0)
    return out

def rows_for(Arow, kap):
    """all 8x3 nonneg b with row sums Arow[j], sum_j b[j][d] = 9-[d=0]-kap_d, sum b^2 = 50 - 3|kap|^2"""
    tgt = [9 - (d == 0) - kap[d] for d in range(3)]; sq = 50 - 3 * sum(v * v for v in kap)
    # remaining capacity bound: suffix of A
    out = []; cur = []
    def go(j, s, q):
        if j == 8:
            if s == tgt and q == sq: out.append([v for t in cur for v in t])
            return
        for t in triples(Arow[j]):
            s2 = [s[d] + t[d] for d in range(3)]; q2 = q + t[0] * t[0] + t[1] * t[1] + t[2] * t[2]
            if q2 > sq or any(s2[d] > tgt[d] for d in range(3)): continue
            cur.append(t); go(j + 1, s2, q2); cur.pop()
    go(0, [0, 0, 0], 0)
    return np.array(out, np.int64).reshape(-1, 24)

def count(k, log):
    a0, C, W, A = load(k)
    eps = [0, 0, 0] if a0 == 2 else [0, 1, 0]
    w = 1 if any(eps) else 0
    kaps = assignments(C, [3 - (m == 0) - eps[(-m) % 3] for m in range(3)], 10 - 3 * w, 3 - 2 * w)
    etas = assignments(W, [3 - (m == 0) - eps[m] for m in range(3)], 10 - 3 * w, 3 - 2 * w)
    cache = {}
    total = 0; extra_ok = 0
    shift = [np.array([3 * j + (d - s) % 3 for j in range(8) for d in range(3)]) for s in range(3)]   # row R^s from R^0
    for eta in etas:
        Y = np.array([[eta[j][(c - d) % 3] for c in range(3)] for j in range(8) for d in range(3)], np.int64)  # (24,3)
        for kap in kaps:
            pools = []
            for i in range(8):
                key = (i, kap[i])
                if key not in cache: cache[key] = rows_for(A[i], kap[i])
                R = cache[key]
                tg = [9 - (c == 0) - 2 * kap[i][c] - 3 * sum(eps[(c - cp) % 3] * kap[i][cp] for cp in range(3)) for c in range(3)]
                pools.append(R[np.all(R @ Y == np.array(tg), 1)] if len(R) else R)
            if any(len(P) == 0 for P in pools): continue
            def tgt(i, i2, s): return 27 - 3 * (s == 0) - 3 * sum(kap[i][c] * kap[i2][(c - s) % 3] for c in range(3))
            sel = [None] * 8
            def dfs(order_left, pools):
                nonlocal total, extra_ok
                if not order_left:
                    total += 1
                    # extra (not imposed): same S-row pairs R_i^0, R_i^s (s = 1, 2)
                    ok = all(int(sel[i] @ sel[i][shift[s]]) == tgt(i, i, s) for i in range(8) for s in (1, 2))
                    extra_ok += ok
                    return
                i = min(order_left, key=lambda t: len(pools[t]))
                rest = [t for t in order_left if t != i]
                for r in pools[i]:
                    newp = list(pools); dead = False
                    for t in rest:
                        P = pools[t]
                        keep = np.ones(len(P), bool)
                        for s in range(3):   # row R_t^s against R_i^0: sum_j,d b[i][j][d] b[t][j][d-s]
                            keep &= (P[:, shift[s]] @ r) == tgt(i, t, s)
                        if not keep.any(): dead = True; break
                        newp[t] = P[keep]
                    if dead: continue
                    sel[i] = r; dfs(rest, newp); sel[i] = None
            dfs(list(range(8)), pools)
    return total, extra_ok, len(kaps), len(etas)

if __name__ == "__main__":
    print(idlev.LINE, flush=True)
    for k in map(int, sys.argv[1:]):
        t0 = time.time()
        tot, ex, nk, ne = count(k, print)
        print(f"cand {k}: M {tot} (kappa {nk}, eta {ne}; satisfying also the same-row pair equations: {ex}) {time.time()-t0:.1f}s", flush=True)
