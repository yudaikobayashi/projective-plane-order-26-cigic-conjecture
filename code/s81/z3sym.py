"""Heis-level split of the S81 orbit matrices (Z3-symmetric M).
b[i][j][d] = a(R_i^t, T_j^{t+d}), sum_d b = A_ij (coarse S81 matrix from orbmat_n26.txt, written by orbmat3.py).
usage: python -I z3sym.py start stop [step]   (resumable: z3sym_done_<step>_<start%step>.txt)"""
import sys, os, itertools, time
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
import idle
import numpy as np
HERE = os.path.dirname(os.path.abspath(__file__))

def comps(s):
    return [(a, b, s - a - b) for a in range(s + 1) for b in range(s + 1 - a)]

def load():
    out = []
    for line in open(os.path.join(HERE, "orbmat_n26.txt")):
        p = line.split("|")
        idx, a0 = map(int, p[0].split())
        C = list(map(int, p[1].split())); W = list(map(int, p[2].split()))
        A = [list(map(int, r.split())) for r in p[3].split("/")]
        out.append((idx, a0, C, W, A))
    return out

def attr_assignments(c, eps, col):
    """kappa (rows) / eta (cols) assignments.  sums: rows sum_i kappa_m = 3-[m=0]-eps[-m]; cols sum_j eta_m = 3-[m=0]-eps[m]"""
    w = 1 if any(eps) else 0
    tgt = [3 - (m == 0) - (eps[m % 3] if col else eps[(-m) % 3]) for m in range(3)]
    res = []
    opts = [comps(x) for x in c]
    def rec(i, cur, s, sq, cr):
        if any(s[m] > tgt[m] for m in range(3)) or sq > 10 - 3 * w or cr > 3 - 2 * w: return
        if i == len(c):
            if list(s) == tgt and sq == 10 - 3 * w and cr == 3 - 2 * w: res.append(tuple(cur))
            return
        for o in opts[i]:
            rec(i + 1, cur + [o], [s[m] + o[m] for m in range(3)], sq + sum(x * x for x in o), cr + o[0] * o[1] + o[1] * o[2] + o[2] * o[0])
    rec(0, [], [0, 0, 0], 0, 0)
    return res

def row_cands(Arow, kap):
    """all 8x3 arrays with row sums Arow, column sums 9-[d=0]-kap_d, square sum 50-3|kap|^2 -> (N,24) int16, index j*3+d"""
    bs = [9 - (d == 0) - kap[d] for d in range(3)]
    sq = 50 - 3 * sum(x * x for x in kap)
    def half(js):
        arrs = [np.zeros((1, 0), np.int16)]
        cur = np.zeros((1, 0), np.int16)
        for j in js:
            sp = np.array(comps(Arow[j]), np.int16)
            cur = np.concatenate([np.repeat(cur, len(sp), 0), np.tile(sp, (len(cur), 1))], 1)
            v = cur.reshape(len(cur), -1, 3)
            s = v.sum(1); q = (cur.astype(np.int32) ** 2).sum(1)
            ok = (s[:, 0] <= bs[0]) & (s[:, 1] <= bs[1]) & (s[:, 2] <= bs[2]) & (q <= sq)
            cur = cur[ok]
        return cur
    L = half(range(4)); Rr = half(range(4, 8))
    if len(L) == 0 or len(Rr) == 0: return np.zeros((0, 24), np.int16)
    def key(X):
        v = X.reshape(len(X), -1, 3).sum(1).astype(np.int64); q = (X.astype(np.int64) ** 2).sum(1)
        return v[:, 0], v[:, 1], q
    l0, l1, lq = key(L); r0, r1, rq = key(Rr)
    lk = l0 * 10000 + l1 * 100 + lq
    rk = (bs[0] - r0) * 10000 + (bs[1] - r1) * 100 + (sq - rq)
    order = np.argsort(rk, kind="stable"); rks = rk[order]
    lo = np.searchsorted(rks, lk, "left"); hi = np.searchsorted(rks, lk, "right")
    cnt = hi - lo; tot = int(cnt.sum())
    if tot == 0: return np.zeros((0, 24), np.int16)
    li = np.repeat(np.arange(len(L)), cnt)
    off = np.arange(tot) - np.repeat(np.cumsum(cnt) - cnt, cnt)
    ri = order[np.repeat(lo, cnt) + off]
    return np.concatenate([L[li], Rr[ri]], 1)

def shiftmat(s):
    """permutation P with (P v)[j*3+d] = v[j*3+(d-s)]"""
    idx = np.array([j * 3 + (d - s) % 3 for j in range(8) for d in range(3)])
    return idx

def solve(cand, log, maxsol=1, only=None):
    idx, a0, C, W, A = cand
    eps = [0, 0, 0] if a0 == 2 else [0, 1, 0]
    kaps = attr_assignments(C, eps, False); etas = attr_assignments(W, eps, True)
    if only is not None:   # restrict to one (kappa, eta) (used by the recount check)
        assert only[0] in kaps and only[1] in etas; kaps = [only[0]]; etas = [only[1]]
    cache = {}
    def rc(i, kap):
        if (i, kap) not in cache: cache[(i, kap)] = row_cands(A[i], kap)
        return cache[(i, kap)]
    nsol = 0; stats = dict(kap=len(kaps), eta=len(etas), combos=0, alive=0, nodes=0)
    kopts = [sorted(set(k[i] for k in kaps)) for i in range(8)]
    sh = [shiftmat(s) for s in range(3)]
    for eta in etas:
        # y_c(T_j^d) = eta_{c-d}(j)
        Y = np.array([[eta[j][(c - d) % 3] for c in range(3)] for j in range(8) for d in range(3)], np.int64)
        filt = {}
        for i in range(8):
            for kap in kopts[i]:
                X = rc(i, kap)
                tg = np.array([9 - (c == 0) - 2 * kap[c] - 3 * sum(eps[(c - cp) % 3] * kap[cp] for cp in range(3)) for c in range(3)])
                filt[(i, kap)] = X[np.all(X.astype(np.int64) @ Y == tg, 1)].astype(np.int64) if len(X) else X.astype(np.int64)
        for kass in kaps:
            stats["combos"] += 1
            Ls = [filt[(i, kass[i])] for i in range(8)]
            if any(len(L) == 0 for L in Ls): continue
            stats["alive"] += 1
            order = sorted(range(8), key=lambda i: len(Ls[i]))
            chosen = {}
            def tgt(i, ip, s):
                return 27 - 3 * (s == 0) - 3 * sum(kass[i][c] * kass[ip][(c - s) % 3] for c in range(3))
            def rec(pos, pools):
                nonlocal nsol
                stats["nodes"] += 1
                if pos == 8:
                    nsol += 1
                    log(f"SOLUTION cand {idx} a0 {a0} kappa {kass} eta {eta} rows " + " / ".join(" ".join(str(int(v)) for v in chosen[i]) for i in range(8)))
                    return
                i = min((ii for ii in pools if ii not in chosen), key=lambda ii: len(pools[ii]))
                rest = [ii for ii in pools if ii not in chosen and ii != i]
                for r3 in pools[i]:
                    r = r3[0]; chosen[i] = r
                    newp = dict(pools); ok = True
                    for ip in rest:
                        Q = pools[ip]          # (N,3,24): Q[:,s,:] = row R_ip^s
                        Q = Q[np.all(Q @ r == TG[(i, ip)], 1)]
                        if len(Q) == 0: ok = False; break
                        newp[ip] = Q
                    if ok: rec(pos + 1, newp)
                    del chosen[i]
                    if nsol >= maxsol: return
            TG = {(i, ip): np.array([tgt(i, ip, s) for s in range(3)], np.float64) for i in range(8) for ip in range(8)}
            rec(0, {i: np.stack([Ls[i][:, sh[s]] for s in range(3)], 1).astype(np.float64) for i in range(8)})
            if nsol >= maxsol: break
        if nsol >= maxsol: break
    return nsol, stats

if __name__ == "__main__":
    start, stop = int(sys.argv[1]), int(sys.argv[2]); step = int(sys.argv[3]) if len(sys.argv) > 3 else 1
    cands = load()
    tag = f"{step}_{start % step}"
    donef = os.path.join(HERE, f"z3sym_done_{tag}.txt"); logf = os.path.join(HERE, f"z3sym_{tag}.log")
    done = set(int(l.split()[0]) for l in open(donef)) if os.path.exists(donef) else set()
    def log(s):
        print(s, flush=True)
        with open(logf, "a") as f: f.write(s + "\n")
    log(f"priority class = 0x{idle.PRIORITY:x}")
    for k in range(start, min(stop, len(cands)), step):
        if k in done: continue
        t0 = time.time()
        nsol, st = solve(cands[k], log)
        with open(donef, "a") as f: f.write(f"{k} nsol {nsol} {st} {time.time()-t0:.1f}s\n")
        log(f"cand {k} a0 {cands[k][1]} nsol {nsol} {st} {time.time()-t0:.1f}s")
