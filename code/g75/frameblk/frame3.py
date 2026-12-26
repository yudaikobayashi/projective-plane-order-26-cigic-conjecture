# Enumerate all "frames" of count matrices A (N x N) with an automorphism rho of order 3 (rows and columns: f fixed + r orbits of length 3).
# A: non-negative integers, row and column sums N-1, A A^T = A^T A = n I + (N-3) J (n = N+1).
# frame = quotient matrix B ((f+r) x (f+r)):
#   B[i][j] = F_ij (fixed x fixed), B[i][s] = c_is (value of one entry of fixed row x column orbit),
#   B[t][j] = d_tj (value of one entry of row orbit x fixed column), B[t][s] = x_ts (row sum of the 3x3 circulant block).
# Conditions (summed over orbits):
#   fixed row: sum F + 3 sum c = N-1, |F|^2 + 3|c|^2 = 2N-2. Two fixed rows: F.F' + 3 c.c' = N-3.
#   orbit row: sum d + sum x = N-1, 3|d|^2 + |x|^2 = 3(N-3) + n. Two orbit rows: 3 d.d' + x.x' = 3(N-3). Fixed x orbit: F.d + c.x = N-3.
#   The same for columns (transpose).
# MODE A7: f = 7 and F mod 3 is an incidence matrix of the Fano plane (entries mod 3 in {0,1}, three 1s in each row and column, any two rows / columns share one 1).
# Symmetry breaking: rows non-increasing lexicographically within a class, columns likewise (doubly lexical). Finally canonical forms under all permutations give the classes.
# usage: python -I frame3.py N f [A7]   -> frame3_<N>_<f>.json, frame3.log
import itertools, json, sys, time, os
HERE = os.path.dirname(os.path.abspath(__file__)); sys.path.insert(0, HERE)
import idle
sys.stdout.reconfigure(encoding="utf-8")
N = int(sys.argv[1]); f = int(sys.argv[2]); FANO = len(sys.argv) > 3 and sys.argv[3] == 'A7'
r = (N - f) // 3; assert f + 3 * r == N
n = N + 1; RS = N - 1; DG = 2 * N - 2; OD = N - 3
m = f + r
U = 1
while (U + 1) * U <= N - 1: U += 1     # bound for one entry: a(a-1) <= N-1
t0 = time.time()
log = open(os.path.join(HERE, 'frame3.log'), 'a', encoding='utf-8')
def say(s):
    print(s, flush=True); log.write(s + '\n'); log.flush()
say('=== N=%d f=%d r=%d %s [%s] %s' % (N, f, r, 'A7(Fano mod 3)' if FANO else '', idle.banner(), time.strftime('%Y-%m-%d %H:%M')))

def comps(k, S, Q, lo, hi):
    # k entries, each in lo..hi, sum S, sum of squares Q
    out = []
    def rec(j, s, q, cur):
        if j == k:
            if s == 0 and q == 0: out.append(tuple(cur))
            return
        for v in range(lo, hi + 1):
            if v > s or v * v > q: break
            rec(j + 1, s - v, q - v * v, cur + [v])
    rec(0, S, Q, [])
    return out

def gen_fixed():
    out = []
    for c in itertools.product(range(U + 1), repeat=r):
        sc = sum(c); qc = sum(v * v for v in c)
        if 3 * sc > RS or 3 * qc > DG: continue
        for F in comps(f, RS - 3 * sc, DG - 3 * qc, 0, U):
            if FANO:
                mm = [v % 3 for v in F]
                if any(v == 2 for v in mm) or sum(mm) != 3: continue
            out.append(F + c)
    return out

def gen_orbit():
    out = []
    for d in itertools.product(range(U + 1), repeat=f):
        sd = sum(d); qd = sum(v * v for v in d)
        if sd > RS or 3 * qd > 3 * OD + n: continue
        for x in comps(r, RS - sd, 3 * OD + n - 3 * qd, 0, 3 * U):
            out.append(d + x)
    return out

FX = sorted(gen_fixed(), reverse=True); OB = sorted(gen_orbit(), reverse=True)
say('fixed-row candidates %d, orbit-row candidates %d' % (len(FX), len(OB)))

import numpy as np
rows_kind = ['F'] * f + ['O'] * r
col_class = [0] * f + [1] * r
W = {('F', 'F'): np.array([1] * f + [3] * r), ('O', 'O'): np.array([3] * f + [1] * r),
     ('F', 'O'): np.array([1] * m), ('O', 'F'): np.array([1] * m)}
def target(ku, kv): return 3 * OD if (ku == 'O' and kv == 'O') else OD
FXa = np.array(FX, dtype=np.int64).reshape(-1, m); OBa = np.array(OB, dtype=np.int64).reshape(-1, m)

def col_ok(B, final):
    k = len(B)
    for j in range(m):
        if j < f:   # fixed column: 1 from a fixed row, 3 from an orbit row
            s = sum(B[i][j] * (1 if rows_kind[i] == 'F' else 3) for i in range(k))
            q = sum(B[i][j] ** 2 * (1 if rows_kind[i] == 'F' else 3) for i in range(k))
            S_, Q_ = RS, DG
        else:       # one column of a column orbit: c from fixed rows, x from orbit rows
            s = sum(B[i][j] for i in range(k))
            q = sum(B[i][j] ** 2 * (3 if rows_kind[i] == 'F' else 1) for i in range(k))
            S_, Q_ = RS, 3 * OD + n
        if s > S_ or q > Q_: return False
        if final and (s != S_ or q != Q_): return False
    return True

def cols_final_ok(B):
    for j in range(m):
        for j2 in range(j + 1, m):
            if j < f and j2 < f:
                v = sum(B[i][j] * B[i][j2] for i in range(f)) + 3 * sum(B[t][j] * B[t][j2] for t in range(f, m)); tg = OD
                if FANO and sum(1 for i in range(f) if B[i][j] % 3 == 1 and B[i][j2] % 3 == 1) != 1: return False
            elif j >= f and j2 >= f:
                v = 3 * sum(B[i][j] * B[i][j2] for i in range(f)) + sum(B[t][j] * B[t][j2] for t in range(f, m)); tg = 3 * OD
            else:
                v = sum(B[i][j] * B[i][j2] for i in range(m)); tg = OD
            if v != tg: return False
    return True

def lex_cols_ok(B, row):
    for j in range(m - 1):
        if col_class[j] != col_class[j + 1]: continue
        if all(Bi[j] == Bi[j + 1] for Bi in B) and row[j] < row[j + 1]: return False
    return True

def filt(cand, row, ku, kv):
    # rows of cand (an array of kv-rows) compatible with row (a ku-row)
    if len(cand) == 0: return cand
    ok = (cand * (np.array(row) * W[(ku, kv)])).sum(1) == target(ku, kv)
    if FANO and ku == 'F' and kv == 'F':
        ok &= ((cand[:, :f] % 3 == 1) & (np.array(row[:f]) % 3 == 1)).sum(1) == 1
    return cand[ok]

sols = []; B = []; nodes = 0
def rec(k, cand):
    global nodes
    nodes += 1
    if k == m:
        if col_ok(B, True) and cols_final_ok(B): sols.append([list(x) for x in B])
        return
    kind = rows_kind[k]
    C = cand[kind]
    for idx in range(len(C)):
        row = tuple(int(v) for v in C[idx])
        if not lex_cols_ok(B, row): continue
        B.append(row)
        if col_ok(B, False):
            nc = {}
            dead = False
            for kk in cand:
                base = cand[kk][idx:] if kk == kind else cand[kk]   # same class: lexicographically non-increasing (from idx on in the descending array)
                nc[kk] = filt(base, row, kind, kk)
            if all(len(nc[rows_kind[kk]]) for kk in range(k + 1, m)):
                rec(k + 1, nc)
        B.pop()
        if k == 0 and idx % 100 == 0: print('  top', idx, len(C), 'sols', len(sols), '%.0fs' % (time.time() - t0), flush=True)

cand0 = {}
if f: cand0['F'] = FXa
if r: cand0['O'] = OBa
rec(0, cand0)
say('labelled frames (doubly lexical) %d, nodes %d, %.1fs' % (len(sols), nodes, time.time() - t0))

# Isomorphism classes: bipartite graph (row/column vertices coloured by (side, class), edges by value), WL hash then VF2. Equivalent under any permutation within row and column classes.
import networkx as nx
def graph(B):
    G = nx.Graph()
    for i in range(m): G.add_node(('r', i), col=('r', rows_kind[i]))
    for j in range(m): G.add_node(('c', j), col=('c', rows_kind[j]))
    for i in range(m):
        for j in range(m):
            if B[i][j]: G.add_edge(('r', i), ('c', j), w=B[i][j])
    return G
nm = lambda a, b: a['col'] == b['col']; em = lambda a, b: a['w'] == b['w']
groups = {}; reps = []
for B_ in sols:
    G = graph(B_)
    for u in G.nodes: G.nodes[u]['lab'] = str(G.nodes[u]['col'])
    for e in G.edges: G.edges[e]['lab'] = str(G.edges[e]['w'])
    h = nx.weisfeiler_lehman_graph_hash(G, node_attr='lab', edge_attr='lab', iterations=4)
    lst = groups.setdefault(h, [])
    if any(nx.is_isomorphic(G, G2, node_match=nm, edge_match=em) for G2 in lst): continue
    lst.append(G); reps.append(B_)
say('frame classes (all row/col permutations within classes): %d  %.1fs' % (len(reps), time.time() - t0))
out = reps
json.dump(out, open(os.path.join(HERE, 'frame3_%d_%d.json' % (N, f)), 'w'))
say('wrote frame3_%d_%d.json (%d)  %.1fs' % (N, f, len(out), time.time() - t0))
