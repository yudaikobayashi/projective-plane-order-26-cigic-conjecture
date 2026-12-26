"""Positive/negative controls for k3x.
(A) PG(2,8), G9 = <Frobenius, cyclic shift>; 'Heis' role H = <h> (order 3), K = 1, sigma in G9 \\ H.
    rows = G9-regular point orbits i (reps p_i, H-orbits H sigma^t p_i), cols likewise; b[i][j][d] = #{h : p_i in h sigma^d l_j};
    x[i][j][d] = sum over those h = g0^e of w^e.  Targets D_s = U_s U_s* (not diagonal here, because H-regular orbits inside
    G9-orbits of size 3 are left out) -> searched without row gauge.  The real x must be found; a b with one unit moved, or a target with +1, must give a contradiction.
(B) synthetic: random splittings x0 of a real n = 26 M (expected/n_matrices_sample.log), D_s = U_s U_s*; the planted lift must be found."""
import sys, os, re, random, itertools
here = os.path.dirname(os.path.abspath(__file__))
src = open(os.path.join(here, "control_k3.py")).read().split("ok_all = True")[0]
OUTNAME = sys.argv[1] if len(sys.argv) > 1 else "control_x_in.txt"  # output file
sys.argv = [sys.argv[0], "1"]
ns = {"__file__": os.path.join(here, "control_k3.py")}
exec(compile(src, "control_k3_head", "exec"), ns)
G, P, L, inc = ns["G"], ns["P"], ns["L"], ns["inc"]
def mw(u): return (-u[1], u[0] - u[1])
def wp(u, k):
    for _ in range(k % 3): u = mw(u)
    return u
def add(u, v): return (u[0] + v[0], u[1] + v[1])
def hp(u, v): (a, b), (c, d) = u, v; return (a * c + b * d - a * d, b * c - a * d)
def Us(x, n):
    return [[[ add(add(x[i][j][0], wp(x[i][j][1], s)), wp(x[i][j][2], 2 * s)) for j in range(n)] for i in range(n)] for s in range(3)]
def targets(U, n):
    out = []
    for s in range(3):
        for i in range(n):
            for k in range(n):
                t = (0, 0)
                for j in range(n): t = add(t, hp(U[s][i][j], U[s][k][j]))
                out += [t[0], t[1]]
    return out
def line(name, b, tg):
    n = len(b)
    return f"{name} | " + " / ".join(" ".join(str(b[i][j][d]) for j in range(n) for d in range(3)) for i in range(n)) + " | " + " ".join(map(str, tg)) + "\n"
out = open(os.path.join(here, OUTNAME), "w")
gp = lambda g, k: ((g[0] * k) % 3, (g[1] * k) % 3)
gm = lambda g, h: ((g[0] + h[0]) % 3, (g[1] + h[1]) % 3)
for hgen, sig in [((0, 1), (1, 0)), ((1, 0), (0, 1)), ((1, 1), (1, 0)), ((1, 2), (0, 1))]:
    n = len(P)
    b = [[[0] * 3 for _ in range(n)] for _ in range(n)]; x = [[[(0, 0)] * 3 for _ in range(n)] for _ in range(n)]
    for i, p in enumerate(P):
        for j, l in enumerate(L):
            for d in range(3):
                for e in range(3):
                    g = gm(gp(hgen, e), gp(sig, d))
                    if inc(p, G[g](l)): b[i][j][d] += 1; x[i][j][d] = add(x[i][j][d], wp((1, 0), e))
    # sanity: block circulant claim  X(sigma^t p, sigma^u l) depends only on u - t
    tg = targets(Us(x, n), n)
    out.write(line(f"pg28_H{hgen}_s{sig}_real", b, tg))
    random.seed(hash(hgen) % 1000)
    k = 0
    while k < 5:
        i, j = random.randrange(n), random.randrange(n); d1, d2 = random.sample(range(3), 2)
        if b[i][j][d1] == 0: continue
        b2 = [[c[:] for c in r] for r in b]; b2[i][j][d1] -= 1; b2[i][j][d2] += 1
        out.write(line(f"pg28_H{hgen}_neg_move{k}", b2, tg)); k += 1
    tg2 = tg[:]; tg2[0] += 1   # s = 0, (0,0) real part + 1  (not a legal norm change in all cases, but must not be 'found')
    out.write(line(f"pg28_H{hgen}_neg_target", b, tg2))
# (B) synthetic planted lifts on n = 26 shapes
def options(m): return sorted(set((c0 - c2, c1 - c2) for c0 in range(m + 1) for c1 in range(m + 1 - c0) for c2 in [m - c0 - c1]))
lines = [l for l in open(os.path.join(here, "expected", "n_matrices_sample.log")) if l.startswith("SOLUTION")]
random.seed(11)
for rep in range(4):
    m = re.match(r"SOLUTION cand (\d+) a0 (\d+) kappa (\(.*\)) eta (\(.*\)) rows (.*)", lines[rep * 37 % len(lines)])
    rows = [list(map(int, r.split())) for r in m.group(5).split("/")]
    b = [[[rows[i][3 * j + d] for d in range(3)] for j in range(8)] for i in range(8)]
    x = [[[random.choice(options(b[i][j][d])) for d in range(3)] for j in range(8)] for i in range(8)]
    out.write(line(f"synthetic_cand{m.group(1)}", b, targets(Us(x, 8), 8)))
out.close()
print("written")
