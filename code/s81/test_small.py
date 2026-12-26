"""Small controls for k3v.py: brute force over ALL splittings (no gauge, no pruning) vs k3v.solve, on tiny N.
Also writes the same instances in k3x5 input format (small_in.txt / small_expect.txt) to run the original exe on them.
usage: python -I test_small.py seed count"""
import sys, os
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))

import sys, itertools, time
import numpy as np
import idlev, k3v

w = np.exp(2j * np.pi / 3)

def brute(b, T):
    N = len(b)
    opts = [[k3v.cell_options(b[i][j]) for j in range(N)] for i in range(N)]
    # build X for every combination (vectorised per row-combination is enough for tiny sizes)
    cells = [(i, j) for i in range(N) for j in range(N)]
    sizes = [len(opts[i][j]) for i, j in cells]
    tot = int(np.prod(sizes))
    if tot > 3_000_000: return None
    idx = np.array(list(itertools.product(*[range(s) for s in sizes])), np.int64)
    x = np.zeros((tot, N, N, 3), complex)
    for k, (i, j) in enumerate(cells):
        o = opts[i][j]; oc = o[..., 0] + o[..., 1] * w
        x[:, i, j, :] = oc[idx[:, k]]
    # C_delta(i,i2) = sum_j sum_d x[i][j][d] conj x[i2][j][d+delta]
    ok = np.ones(tot, bool)
    for de in range(3):
        xs = np.roll(x, -de, axis=3)
        C = np.einsum("nijd,nkjd->nik", x, xs.conj())
        Tc = T[de, :, :, 0] + T[de, :, :, 1] * w
        ok &= np.all(np.abs(C - Tc[None]) < 1e-6, axis=(1, 2))
    return int(ok.sum())

def corr(x):
    """exact T from an integer x (N,N,3,2)"""
    N = len(x); T = np.zeros((3, N, N, 2), np.int64)
    for de in range(3):
        for i in range(N):
            for i2 in range(N):
                acc = np.zeros(2, np.int64)
                for j in range(N):
                    for d in range(3): acc += k3v.cprod(x[i, j, d], x[i2, j, (d + de) % 3])
                T[de, i, i2] = acc
    return T

def D_from_T(T):
    """k3x5 convention D_s = sum_delta w^{-s delta} C_delta  (as (re, im) in basis 1, w)"""
    N = T.shape[1]; D = np.zeros((3, N, N, 2), np.int64)
    for s in range(3):
        for de in range(3):
            z = T[de].copy()
            for _ in range((-s * de) % 3): z = k3v.mulw(z)
            D[s] += z
    return D

if __name__ == "__main__":
    seed, count = int(sys.argv[1]), int(sys.argv[2])
    rng = np.random.default_rng(seed)
    print(idlev.LINE, flush=True)
    files = {}
    def fout(key):
        if key not in files: files[key] = (open(f"small_in_{seed}_{key}.txt", "w"), open(f"small_expect_{seed}_{key}.txt", "w"))
        return files[key]
    agree = disagree = skipped = 0
    for it in range(count):
        N = int(rng.choice([1, 2, 2, 2]))
        kind = rng.integers(3)
        if kind == 0:     # random b, target n I with n from a planted-free guess
            b = [[tuple(int(v) for v in rng.integers(0, 2, 3)) for j in range(N)] for i in range(N)]
            NT = int(rng.integers(1, 6)); T = k3v.targets_from_D(N, NT); D = None
        else:             # planted: random x -> its exact correlations; kind 2: perturb one b entry
            c = (rng.random((N, N, 3, 3)) < 0.22).astype(np.int64)
            x = np.stack([c[..., 0] - c[..., 2], c[..., 1] - c[..., 2]], -1)
            b = [[tuple(int(c[i, j, d].sum()) for d in range(3)) for j in range(N)] for i in range(N)]
            T = corr(x); NT = int(T[0, 0, 0, 0])
            if kind == 2:
                i, j, d = rng.integers(N), rng.integers(N), rng.integers(3)
                bl = [list(map(list, r)) for r in b]; bl[i][j][d] += 1 if bl[i][j][d] == 0 or rng.integers(2) else -1
                b = [[tuple(bl[i][j]) for j in range(N)] for i in range(N)]
            # if T happens to be n I (all rows equal norm, off-diagonal 0) treat as diagonal case
            Tn = k3v.targets_from_D(N, NT)
            D = None if np.array_equal(T, Tn) else D_from_T(T).tolist()
        nb = brute(b, T)
        if nb is None: skipped += 1; continue
        res, sol, info = k3v.solve(b, NT, D)
        good = (res == "found") == (nb > 0) and (res != "found" or info.get("check"))
        agree += good; disagree += (not good)
        if not good: print("DISAGREE", it, b, NT, D, nb, res, info, flush=True)
        line = f"s{seed}_{it} | " + " / ".join(" ".join(str(b[i][j][d]) for j in range(N) for d in range(3)) for i in range(N))
        if D is not None:
            line += " | " + " ".join(str(int(D[s][i][i2][c])) for s in range(3) for i in range(N) for i2 in range(N) for c in range(2))
        fin, fex = fout("x" if D is not None else f"n{NT}")
        fin.write(line + "\n"); fex.write(f"{it} {NT} {'found' if nb else 'contradiction'} brute_count {nb} diag {D is None}\n")
    print(f"seed {seed}: agree {agree} disagree {disagree} skipped {skipped}", flush=True)
