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

