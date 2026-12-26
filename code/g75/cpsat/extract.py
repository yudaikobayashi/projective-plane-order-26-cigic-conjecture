# (c) Independent recomputation: for each A (../A3_25_7.json) find ALL row/col automorphisms of order 3 with 7 fixed rows & 7 fixed cols,
# extract the fixed-row subproblem for A (rows) and A^T (cols), canonicalize (own method), identify the transpose partner of each A.
import json, sys, itertools, time
from collections import Counter
from vmodel import set_idle
print('priority', hex(set_idle()), flush=True)
L = json.load(open('../A3_25_7.json'))
N = 25

def refine(A):
    """colour refinement on rows/cols of the weighted bipartite matrix; returns (rowcol, colcol) as ints of a canonical-ish key"""
    rc = [0] * N; cc = [0] * N
    for _ in range(6):
        rk = [(rc[u], tuple(sorted((cc[v], A[u][v]) for v in range(N)))) for u in range(N)]
        ck = [(cc[v], tuple(sorted((rc[u], A[u][v]) for u in range(N)))) for v in range(N)]
        rs = sorted(set(rk)); cs = sorted(set(ck))
        nrc = [rs.index(k) for k in rk]; ncc = [cs.index(k) for k in ck]
        if len(set(nrc)) == len(set(rc)) and len(set(ncc)) == len(set(cc)): rc, cc = nrc, ncc; break
        rc, cc = nrc, ncc
        # keep keys comparable across matrices: use the sorted key lists as hash
    return rc, cc, hash((tuple(rs), tuple(cs)))

def isos(A, B, first=False):
    """all (P,Q) with B[P[u]][Q[v]] == A[u][v]"""
    ra, ca, ha = refine(A); rb, cb, hb = refine(B)
    if ha != hb: return []
    out = []
    order = sorted(range(N), key=lambda u: sum(1 for x in ra if x == ra[u]))
    P = [None] * N; used = [False] * N
    def colcands():
        # for each column v of A, candidate cols w of B consistent with assigned rows
        C = []
        for v in range(N):
            c = [w for w in range(N) if cb[w] == ca[v] and all(B[P[u]][w] == A[u][v] for u in assigned)]
            if not c: return None
            C.append(c)
        return C
    assigned = []
    def cols_match(C):
        Q = [None] * N; usedc = [False] * N
        res = []
        def rec(v):
            if v == N: res.append(Q[:]); return first
            for w in C[v]:
                if not usedc[w]:
                    usedc[w] = True; Q[v] = w
                    if rec(v + 1): return True
                    usedc[w] = False
            return False
        rec(0); return res
    def rec(k):
        if k == N:
            C = colcands()
            if C is None: return False
            for Q in cols_match(C):
                out.append((P[:], Q))
                if first: return True
            return False
        u = order[k]
        for s in range(N):
            if used[s] or rb[s] != ra[u]: continue
            P[u] = s; used[s] = True; assigned.append(u)
            ok = colcands() is not None
            if ok and rec(k + 1): return True
            assigned.pop(); used[s] = False; P[u] = None
        return False
    rec(0)
    return out

def subproblem(A, P, Q):
    fr = [u for u in range(N) if P[u] == u]; fc = [v for v in range(N) if Q[v] == v]
    cyc = []; seen = set()
    for v in range(N):
        if v in seen or Q[v] == v: continue
        o = [v, Q[v], Q[Q[v]]]; assert Q[o[2]] == v; seen.update(o); cyc.append(o)
    rows = []
    for u in fr:
        assert all(A[u][o[0]] == A[u][o[1]] == A[u][o[2]] for o in cyc)
        rows.append([A[u][v] for v in fc] + [A[u][o[0]] for o in cyc])
    return rows

def canon(rows):
    """canonical form under row perms, fixed-col perms, cycle-col perms: min over row perms of (sorted fixed cols, sorted cycle cols)"""
    best = None
    for pr in itertools.permutations(range(7)):
        R = [rows[i] for i in pr]
        k = (tuple(sorted(tuple(r[j] for r in R) for j in range(7))), tuple(sorted(tuple(r[j] for r in R) for j in range(7, 13))))
        if best is None or k < best: best = k
    return best

t0 = time.time()
T = lambda A: [list(r) for r in zip(*A)]
H = [refine(A)[2] for A in L]
byh = {}
for i, h in enumerate(H): byh.setdefault(h, []).append(i)
res = []
for i, A in enumerate(L):
    auts = isos(A, A)
    r3 = [(P, Q) for P, Q in auts if any(P[u] != u for u in range(N)) and all(P[P[P[u]]] == u for u in range(N)) and all(Q[Q[Q[v]]] == v for v in range(N))
          and sum(P[u] == u for u in range(N)) == 7 and sum(Q[v] == v for v in range(N)) == 7]
    o3 = [(P, Q) for P, Q in auts if any(P[u] != u for u in range(N)) and all(P[P[P[u]]] == u for u in range(N)) and all(Q[Q[Q[v]]] == v for v in range(N))]
    AT = T(A)
    rowsubs = sorted(set(canon(subproblem(A, P, Q)) for P, Q in r3))
    colsubs = sorted(set(canon(subproblem(AT, Q, P)) for P, Q in r3))
    hT = refine(AT)[2]
    partner = [j for j in byh.get(hT, []) if isos(AT, L[j], first=True)]
    assert len(partner) == 1, (i, partner)
    res.append(dict(i=i, aut=len(auts), n_ord3=len(o3), n_rho7=len(r3), rowsubs=rowsubs, colsubs=colsubs, T=partner[0]))
    if i % 100 == 0: print(i, '%.0fs' % (time.time() - t0), flush=True)
json.dump(res, open('extract.json', 'w'))
print('aut/ord3/rho7 hist', Counter((r['aut'], r['n_ord3'], r['n_rho7']) for r in res))
print('distinct row-subproblems', len(set(s for r in res for s in r['rowsubs'])))
print('A with >1 distinct row subproblem', sum(len(r['rowsubs']) > 1 for r in res))
print('consistency: colsubs(A) == rowsubs(A^T):', all(r['colsubs'] == res[r['T']]['rowsubs'] for r in res))
print('T involution:', all(res[r['T']]['T'] == r['i'] for r in res), 'self-transpose', sum(r['T'] == r['i'] for r in res))
print('transpose classes', len(set(tuple(sorted((r['i'], r['T']))) for r in res)))
print('done %.0fs' % (time.time() - t0))
