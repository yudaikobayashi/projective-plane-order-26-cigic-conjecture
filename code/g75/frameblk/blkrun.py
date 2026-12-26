# Run blk3.exe on every frame, rebuild each solution as the N x N matrix A, check all conditions, and keep one representative per isomorphism class.
# usage: python -I blkrun.py N f [seconds per frame = 3600]
#   input frame3_<N>_<f>.json; output blk3_<N>_<f>/frame<k>.out (raw blk3 output, ends with "DONE" when complete),
#   A3_<N>_<f>.json (representatives up to independent row and column permutations; transposition not identified), blkrun.log.
#   Restart: frames whose frame<k>.out ends with DONE are skipped. A time limit kills the process (subprocess timeout).
import sys, os, json, subprocess, time, itertools
HERE = os.path.dirname(os.path.abspath(__file__)); sys.path.insert(0, HERE)
import idle
sys.stdout.reconfigure(encoding="utf-8")
import numpy as np
import networkx as nx
N = int(sys.argv[1]); f = int(sys.argv[2]); TL = float(sys.argv[3]) if len(sys.argv) > 3 else 3600
PART, NPART = (int(v) for v in sys.argv[4].split('/')) if len(sys.argv) > 4 else (0, 1)
SUF = sys.argv[5] if len(sys.argv) > 5 else ''   # 'T': frames identified up to transposition, frame3_<N>_<f>T.json
r = (N - f) // 3; m = f + r; n = N + 1
frames = json.load(open(os.path.join(HERE, 'frame3_%d_%d%s.json' % (N, f, SUF))))
OUT = os.path.join(HERE, 'blk3_%d_%d' % (N, f)); os.makedirs(OUT, exist_ok=True)
log = open(os.path.join(HERE, 'blkrun.log'), 'a', encoding='utf-8')
def say(s):
    print(s, flush=True); log.write(s + '\n'); log.flush()
say('=== part %d/%d N=%d f=%d r=%d frames %d  [%s] %s' % (PART, NPART, N, f, r, len(frames), idle.banner(), time.strftime('%Y-%m-%d %H:%M')))

def assemble(B, X):
    # B: frame (m x m), X[t][s] = length 3
    A = np.zeros((N, N), dtype=np.int64)
    for i in range(f):
        for j in range(f): A[i, j] = B[i][j]
        for s in range(r): A[i, f + 3 * s: f + 3 * s + 3] = B[i][f + s]
    for t in range(r):
        for k in range(3):
            row = f + 3 * t + k
            for j in range(f): A[row, j] = B[f + t][j]
            for s in range(r):
                for l in range(3): A[row, f + 3 * s + l] = X[t][s][(l - k) % 3]
    return A

def check(A):
    tgt = n * np.eye(N, dtype=np.int64) + (N - 3)
    return (A >= 0).all() and (A.sum(0) == N - 1).all() and (A.sum(1) == N - 1).all() and (A @ A.T == tgt).all() and (A.T @ A == tgt).all()

from canon import canon

reps = {}      # canon -> A
nsol = 0; nbad = 0; nskip = 0
def cancomps_sq(v):
    out = []
    for a in range(v + 1):
        for b in range(v + 1 - a):
            w = (a, b, v - a - b)
            if min(w[i:] + w[:i] for i in range(3)) == w: out.append(a * a + b * b + (v - a - b) ** 2)
    return out
def count_row(xrow, T):
    dct = {0: 1}
    for v in xrow:
        nd = {}
        for q, c in dct.items():
            for s_ in cancomps_sq(v):
                if q + s_ <= T: nd[q + s_] = nd.get(q + s_, 0) + c
        dct = nd
    return dct.get(T, 0)
def best_first(B):
    # put first the orbit row with fewest row-0 candidates (each block taken up to rotation); permuting orbit rows is an equivalence
    if r == 0: return B
    cs = [count_row(B[f + t][f:], 2 * N - 2 - sum(v * v for v in B[f + t][:f])) for t in range(r)]
    t0_ = min(range(r), key=lambda t: cs[t])
    order = list(range(f)) + [f + t0_] + [f + t for t in range(r) if t != t0_]
    return [B[i] for i in order]
for k, B in enumerate(frames):
    if k % NPART != PART: continue
    B = best_first(B)
    import hashlib
    fn = os.path.join(OUT, 'frame_%s.out' % hashlib.md5(json.dumps(B).encode()).hexdigest()[:12])
    done = os.path.exists(fn) and open(fn, encoding='utf-8').read().rstrip().endswith('DONE')
    if not done and r > 0 and TL > 0:   # TL <= 0: only collect frames already completed
        x = [[B[f + t][f + s] for s in range(r)] for t in range(r)]
        d = [B[f + t][:f] for t in range(r)]
        dn = [sum(v * v for v in d[t]) for t in range(r)]
        dd = [[sum(a * b for a, b in zip(d[t], d[s])) for s in range(r)] for t in range(r)]
        inp = '%d %d\n' % (N, r) + ' '.join(str(v) for row in x for v in row) + '\n' + ' '.join(map(str, dn)) + '\n' + ' '.join(str(v) for row in dd for v in row) + '\n'
        t0 = time.time()
        with open(fn, 'w', encoding='utf-8') as fo:
            try:
                p = subprocess.run([os.path.join(HERE, 'blk3.exe')], input=inp, stdout=fo, stderr=subprocess.DEVNULL, text=True, timeout=TL)
                st = 'ok'
            except subprocess.TimeoutExpired:
                st = 'TIMEOUT'
        say('frame %d: blk3 %s %.1fs' % (k, st, time.time() - t0))
        if st != 'ok':
            continue
    if r == 0:
        sols = [[]]
    else:
        txt = open(fn, encoding='utf-8').read() if os.path.exists(fn) else ''
        if not txt.rstrip().endswith('DONE'):
            nskip += 1
            if TL > 0: say('frame %d: incomplete (skipped)' % k)
            continue
        sols = []
        for ln in txt.splitlines():
            if ln.startswith('SOL'):
                v = list(map(int, ln.split()[1:]))
                sols.append([[v[(t * r + s) * 3:(t * r + s) * 3 + 3] for s in range(r)] for t in range(r)])
    nk = 0
    for X in sols:
        A = assemble(B, X)
        if not check(A): nbad += 1; continue
        nsol += 1; nk += 1
        key = canon(A)
        if key not in reps: reps[key] = A
    if TL > 0: say('frame %d: %d solutions (check OK), total %d, representatives %d, check failures %d' % (k, nk, nsol, len(reps), nbad))
# classes up to transposition
tcls = set(min(k, canon(A.T)) for k, A in reps.items())
say('N=%d f=%d%s: %d solutions, %d up to isomorphism (%d also identifying transposes), check failures %d, incomplete frames %d / %d' % (N, f, SUF, nsol, len(reps), len(tcls), nbad, nskip, len(frames)))
json.dump([reps[k].tolist() for k in sorted(reps)], open(os.path.join(HERE, ('A3_%d_%d%s.json' % (N, f, SUF)) if NPART == 1 else ('A3_%d_%d%s_p%d.json' % (N, f, SUF, PART))), 'w'))
