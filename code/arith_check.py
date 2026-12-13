"""Light checks for the paper (Section 3): arithmetic used in the hand proofs, and Hughes' conditions.
1. norm criterion: is n a norm from K=Q(zeta_d) to K^+ ?  (local criterion at unramified places;
   product formula handles the single ramified place when d is a prime power)
   - positive control: random collineations of PG(2,q), q prime nonsquare: e_d odd must imply "norm".
   - Hughes Thm 2.5 reproduced for n=26, p=3,5,13 (f even <=> e_p odd).
2. orbit arithmetic used in the hand proofs (Z25, Z9, Z3^2, Z5^2, Z3^4, |S|=81, multiplicities of candidates).
usage: python -I arith_check.py   (about 10 s; needs sympy, numpy)
"""
import sys, os, itertools, random, ctypes
from math import gcd
try:
    ctypes.windll.kernel32.SetPriorityClass(ctypes.windll.kernel32.GetCurrentProcess(), 0x40)
except Exception:
    pass
from sympy import factorint, totient
import numpy as np

def subgroup(q, d):
    s, x = set(), 1
    while True:
        x = x * q % d
        if x in s: return s
        s.add(x)

def is_norm(n, d):
    """n>0 integer, d>=3 odd/any. True iff n in N(Q(zeta_d)/Q(zeta_d)^+) (local test)."""
    if d % 2 == 0 and (d // 2) % 2 == 1: d //= 2
    for q, v in factorint(n).items():
        if d % q:
            e = 1; dd = d
        else:
            a = 0; dd = d
            while dd % q == 0: dd //= q; a += 1
            if dd in (1, 2): continue          # ramified place, product formula
            e = int(totient(q ** a)) if q != 2 else (1 if a == 1 else int(totient(2 ** a)))
        if dd <= 2: continue
        inert = (dd - 1) in subgroup(q % dd, dd)
        if inert and (v * e) % 2 == 1:
            return False
    return True

def divisors(m): return [d for d in range(1, m + 1) if m % d == 0]

# ---------- positive control on PG(2,q) ----------
def pg_points(q):
    pts = []
    for x in range(q):
        for y in range(q): pts.append((x, y, 1))
    for x in range(q): pts.append((x, 1, 0))
    pts.append((1, 0, 0))
    return pts

def normalize(v, q):
    for c in (2, 1, 0):
        if v[c] % q:
            inv = pow(v[c], q - 2, q)
            return tuple(x * inv % q for x in v)

def control(q, samples=3000, rng=random.Random(1)):
    pts = pg_points(q); idx = {p: i for i, p in enumerate(pts)}
    bad = 0; tested = 0
    for _ in range(samples):
        M = [[rng.randrange(q) for _ in range(3)] for _ in range(3)]
        det = (M[0][0]*(M[1][1]*M[2][2]-M[1][2]*M[2][1]) - M[0][1]*(M[1][0]*M[2][2]-M[1][2]*M[2][0])
               + M[0][2]*(M[1][0]*M[2][1]-M[1][1]*M[2][0])) % q
        if det == 0: continue
        perm = [idx[normalize(tuple(sum(M[r][c]*p[c] for c in range(3)) % q for r in range(3)), q)] for p in pts]
        seen = [False]*len(pts); cyc = []
        for i in range(len(pts)):
            if not seen[i]:
                L = 0; j = i
                while not seen[j]: seen[j] = True; j = perm[j]; L += 1
                cyc.append(L)
        m = 1
        for L in cyc: m = m * L // gcd(m, L)
        for d in divisors(m):
            if d < 3: continue
            e = sum(1 for L in cyc if L % d == 0)
            tested += 1
            if e % 2 == 1 and not is_norm(q, d): bad += 1
    return tested, bad

print("== 1a positive control PG(2,q): (d tested, false obstructions)")
for q in (2, 3, 5, 7, 11):
    print(" q=%d" % q, control(q, 3000 if q < 7 else 800))

print("== 1b n=26 norm table (True = no obstruction)")
for d in (3, 5, 9, 13, 15, 25, 27, 39, 45, 65, 75, 117, 169, 195):
    print(" d=%d" % d, is_norm(26, d))

print("== 1c Hughes Thm 2.5 for n=26: f, e_p parity, obstruction")
for p in (3, 5, 13):
    for f in range(0, 30):
        if (703 - f) % p: continue
        e = (703 - f) // p
        obs = (e % 2 == 1) and not is_norm(26, p)
        assert obs == (f % 2 == 0), (p, f)
print(" ok (obstruction exactly for f even)")

# ---------- 2. orbit arithmetic ----------
print("== 2a Z25: k with 25 | 703-(k+1):", [k for k in (2, 12, 22) if (703 - k - 1) % 25 == 0])
print("== 2b Z9 with cube Fano: 696 % 9 =", 696 % 9, "; cube antiflag: 702 % 9 =", 702 % 9,
      "; Z27: 702 % 27 =", 702 % 27, "; Z81: 702 % 81 =", 702 % 81)
print("== 2c Z3^2, t = #Fano subgroups allowed by Burnside:",
      [t for t in range(5) if (703 + 2 * (7 * t + (4 - t))) % 9 == 0])
# Z5^2: common Fix(E) = P + m points on L (m>=7: one L) ; count on L
sols = []
for m in (7, 12, 17, 22):
    for ks in itertools.combinations_with_replacement((12, 22), 6):
        if any(k < m or (k - m) % 5 for k in ks): continue
        r = 27 - m - sum(k - m for k in ks)
        if r >= 0 and r % 25 == 0: sols.append((m, ks))
print("== 2d Z5^2 with m>=7: solutions", sols)
# m=2 (triangle): per side, sum over subgroups with L_j = that side of (k_j - 2) must be 25-divisible and <= 25
side = [s for s in itertools.product((0, 10, 20), repeat=6) if sum(s) <= 25 and (25 - sum(s)) % 25 == 0]
print("   m=2: per-side choices of (k_j-2):", set(side))
print("== 2e Z3^4 (hyperplane of antiflag elems): orbits on L =", (27 + 27 * 2 * 3) / 81)
print("== 2f |S|=81 transitive on L: Fano subgroups N_F =", (81 - 27) / 6,
      "; orbits off L+P =", (675 + 9 * 2 * 3) / 81)

def mult_table(name, orbits):
    """orbits: list of (count, stabilizer-description) is too general; we pass e-values directly."""
    pass

print("== 2g multiplicities (must be even where field obstructs)")
cands = {
    "Z3 f=1": {3: 234}, "Z3 f=7": {3: 232},
    "Z9 (cube f=1)": {3: 78, 9: 78}, "Z27": {3: 26, 9: 26, 27: 26},
    "Z5 f=3,13,23": {5: 140}, "Z25 (f=3)": {5: 28, 25: 28},
    "Z15 (3:f=1, 5:f=13)": {3: 4 + 46, 5: 46, 15: 46},
    "Z13 f=1": {13: 54},
}
for k, v in cands.items():
    print(" ", k, {d: (e, "even" if e % 2 == 0 else ("odd,norm" if is_norm(26, d) else "ODD+OBSTRUCTED")) for d, e in v.items()})
