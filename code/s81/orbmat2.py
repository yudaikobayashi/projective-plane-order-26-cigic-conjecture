"""Exact enumeration of S-orbit matrices for |S| = 3(n+1) (n = 8 or 26), up to relabelling of R_i and T_j.
Equations (orbit sizes 1, n+1, n+1, 3(n+1)):
 F line:  3 sum c = n - a0,  3 sum c^2 = 2n - a0^2;   Omega point: same with w.
 R_i:  c_i + sum_j m_ij = n;  sum_j m_ij w_j = n - a0 c_i;  sum_j m_ij m_kj = 3(n+1) + n[i=k] - 3 - 3 c_i c_k.
 T_j:  w_j + sum_i m_ij = n;  a0 w_j + sum_i c_i m_ij = n;  sum_i m_ij m_il = 3(n+1) + n[j=l] - 3 - 3 w_j w_l.
usage: python -I orbmat2.py n   -> orbmat_n<n>.txt"""
import sys, itertools, ctypes
try: ctypes.windll.kernel32.SetPriorityClass(ctypes.windll.kernel32.GetCurrentProcess(), 0x40)
except Exception: pass
n = int(sys.argv[1]); R = (n * n + n + 1 - 1 - 2 * (n + 1)) // (3 * (n + 1)); G = 3 * (n + 1)
def vecs(total, sq, length):   # nonincreasing multisets
    out = []
    def rec(pre, left, sqleft, mx):
        k = len(pre)
        if k == length:
            if left == 0 and sqleft == 0: out.append(tuple(pre))
            return
        for v in range(min(mx, left), -1, -1):
            if v * v > sqleft: continue
            r = length - k - 1
            if (left - v) > v * r: break
            # min sumsq of rest given sum left-v over r parts
            rest = left - v
            if r == 0 and rest: continue
            if r and (rest // r) ** 2 * r > sqleft - v * v: continue
            rec(pre + [v], rest, sqleft - v * v, v)
    rec([], total, sq, total); return out
def perms(t): return set(itertools.permutations(t))
results = set()
def canon(a0, C, W, M):
    best = None
    for rp in itertools.permutations(range(R)):
        if any(C[rp[k]] < C[rp[k + 1]] for k in range(R - 1)): continue
        cols = sorted(((W[j],) + tuple(M[rp[k]][j] for k in range(R)) for j in range(R)), reverse=True)
        key = (tuple(C[r] for r in rp), tuple(cols))
        if best is None or key > best: best = key
    return (a0,) + best
for a0 in range(2, n + 1, 3):
    if (n - a0) % 3: continue
    Cs = vecs((n - a0) // 3, (2 * n - a0 * a0) // 3, R) if (2 * n - a0 * a0) % 3 == 0 and 2 * n >= a0 * a0 else []
    for C in Cs:
        for W in Cs:
            # candidate rows for each c value: m (length R) with sum n - c, sumsq = 3(n+1)+n-3-3c^2, dot W = n - a0 c
            cand = {}
            for cv in set(C):
                sq = G + n - 3 - 3 * cv * cv
                rows = []
                for base in vecs(n - cv, sq, R):
                    for p in perms(base):
                        if sum(p[j] * W[j] for j in range(R)) == n - a0 * cv: rows.append(p)
                cand[cv] = sorted(rows, reverse=True)
            M = []
            def rec(i):
                if i == R:
                    for j in range(R):
                        col = [M[k][j] for k in range(R)]
                        if W[j] + sum(col) != n or a0 * W[j] + sum(C[k] * col[k] for k in range(R)) != n: return
                        for l in range(j, R):
                            if sum(M[k][j] * M[k][l] for k in range(R)) != G + n * (j == l) - 3 - 3 * W[j] * W[l]: return
                    results.add(canon(a0, C, W, [list(r) for r in M])); return
                for row in cand[C[i]]:
                    if i and C[i] == C[i - 1] and row > M[-1]: continue   # rows with equal c in decreasing order
                    ok = all(sum(row[j] * M[k][j] for j in range(R)) == G - 3 - 3 * C[i] * C[k] for k in range(i))
                    if not ok: continue
                    # partial column bound: column sums <= n - W[j]
                    if any(sum(M[k][j] for k in range(i)) + row[j] > n - W[j] for j in range(R)): continue
                    M.append(row); rec(i + 1); M.pop()
            rec(0)
            print("a0", a0, "C", C, "W", W, "rows/c", {k: len(v) for k, v in cand.items()}, "total so far", len(results), flush=True)
with open(f"orbmat_n{n}.txt", "w") as f:
    for k, (A0, C, cols) in enumerate(sorted(results)):
        W = [col[0] for col in cols]; Mm = [[col[1 + i] for col in cols] for i in range(R)]
        f.write(f"{k} {A0} | {' '.join(map(str, C))} | {' '.join(map(str, W))} | " + " / ".join(" ".join(map(str, r)) for r in Mm) + "\n")
print("n =", n, "canonical candidates:", len(results))
