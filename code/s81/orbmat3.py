"""Faster exact enumeration of S-orbit matrices (same equations as orbmat2.py), numpy-vectorised.
Row candidates are filtered incrementally by orthogonality to chosen rows and by column sum / sum-of-squares bounds.
Column symmetry: row 0 nonincreasing inside each class of equal w_j; rows with equal c_i in decreasing lex order.
Final dedupe by canonical form under all row/column relabellings.  usage: python -I orbmat3.py n"""
import sys, itertools, ctypes, time
import numpy as np
try: ctypes.windll.kernel32.SetPriorityClass(ctypes.windll.kernel32.GetCurrentProcess(), 0x40)
except Exception: pass
exec(open(__file__.replace("orbmat3.py", "orbmat2.py")).read().split("results = set()")[0].split("def vecs")[0])
src = open(__file__.replace("orbmat3.py", "orbmat2.py")).read()
exec("def vecs" + src.split("def vecs")[1].split("def perms")[0])
def perms(t): return set(itertools.permutations(t))
def canon(a0, C, W, M):
    best = None
    for rp in itertools.permutations(range(R)):
        if any(C[rp[k]] < C[rp[k + 1]] for k in range(R - 1)): continue
        cols = sorted(((W[j],) + tuple(M[rp[k]][j] for k in range(R)) for j in range(R)), reverse=True)
        key = (tuple(C[r] for r in rp), tuple(cols))
        if best is None or key > best: best = key
    return (a0,) + best
results = set(); t0 = time.time(); nodes = 0
for a0 in range(2, n + 1, 3):
    if (2 * n - a0 * a0) < 0 or (2 * n - a0 * a0) % 3 or (n - a0) % 3: continue
    Cs = vecs((n - a0) // 3, (2 * n - a0 * a0) // 3, R)
    for C in Cs:
        for W in Cs:
            Wa = np.array(W); colsq = np.array([G + n - 3 - 3 * w * w for w in W]); colsum = np.array([n - w for w in W])
            cand = {}
            for cv in set(C):
                rows = [p for b in vecs(n - cv, G + n - 3 - 3 * cv * cv, R) for p in perms(b)]
                A = np.array(sorted(rows, reverse=True), dtype=np.int64)
                A = A[A @ Wa == n - a0 * cv]
                cand[cv] = A
            classes = [[j for j in range(R) if W[j] == w] for w in sorted(set(W))]
            M = []
            def rec(i, pools, s1, s2):
                global nodes
                nodes += 1
                if i == R:
                    Mm = np.array(M)
                    if not np.all(Wa + Mm.sum(0) == n): return
                    if not np.all(a0 * Wa + np.array(C) @ Mm == n): return
                    Gm = Mm.T @ Mm; tgt = G - 3 - 3 * np.outer(Wa, Wa) + n * np.eye(R, dtype=np.int64)
                    if not np.array_equal(Gm, tgt): return
                    results.add(canon(a0, C, W, Mm.tolist())); return
                P = pools[C[i]]
                if i == 0:
                    keep = np.ones(len(P), bool)
                    for cl in classes:
                        for a, b in zip(cl, cl[1:]): keep &= P[:, a] >= P[:, b]
                    P = P[keep]
                if i and C[i] == C[i - 1]: P = P[[tuple(r) <= tuple(M[-1]) for r in P]] if len(P) else P
                # column bounds
                ok = np.all(s1 + P <= colsum, axis=1) & np.all(s2 + P * P <= colsq, axis=1)
                P = P[ok]
                for row in P:
                    # filter pools of remaining rows by orthogonality to row
                    newp = {}
                    for cv, Q in pools.items():
                        newp[cv] = Q[Q @ row == G - 3 - 3 * C[i] * cv] if len(Q) else Q
                    M.append(row); rec(i + 1, newp, s1 + row, s2 + row * row); M.pop()
            rec(0, cand, np.zeros(R, np.int64), np.zeros(R, np.int64))
            print(f"a0 {a0} C {C} W {W} rows {{{', '.join(f'{k}:{len(v)}' for k, v in cand.items())}}} total {len(results)} nodes {nodes} {time.time()-t0:.0f}s", flush=True)
with open(f"orbmat_n{n}.txt", "w") as f:
    for k, (A0, C, cols) in enumerate(sorted(results)):
        W = [col[0] for col in cols]; Mm = [[col[1 + i] for col in cols] for i in range(R)]
        f.write(f"{k} {A0} | {' '.join(map(str, C))} | {' '.join(map(str, W))} | " + " / ".join(" ".join(map(str, r)) for r in Mm) + "\n")
print("n =", n, "canonical candidates:", len(results), f"{time.time()-t0:.0f}s")
