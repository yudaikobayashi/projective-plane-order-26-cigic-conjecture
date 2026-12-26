# Enumerate fixed-block assignments B (alpha-invariant subsets, sizes F) such that for every row pair and every column pair the block
# contribution does not exceed the target elementwise (wings only add non-negative amounts).  Pure necessary-condition pruning.
import json, sys, time
from vjoint import *
Gr = z5sq()
def opts(a):
    from itertools import combinations
    nz = [o for o in Gr.orbs if o != [0]]
    out = []
    for k in range(0, len(nz) + 1):
        if 3 * k > a: break
        r = a - 3 * k
        if r not in (0, 1): continue
        for c in combinations(nz, k): out.append(tuple(sorted(([0] if r else []) + [e for o in c for e in o])))
    return out
def diffvec(K1, K2):
    v = [0] * 25
    for x in K1:
        for y in K2: v[Gr.sub[x][y]] += 1
    return v
def enum_blocks(F, RC, CR, n=26, limit=None, T=None):
    size, rows, cols = lines_of(F, RC, CR)
    if T is None: T = all_targets(Gr, size, rows, cols, n)
    if T is None: return None, None
    cells = [(u, f) for u in range(7) for f in range(7) if F[u][f]]
    cells.sort(key=lambda c: -F[c[0]][c[1]])
    O = {c: opts(F[c[0]][c[1]]) for c in cells}
    # slack per pair
    SR = {(u, v): list(T['r', u, v]) for u in range(7) for v in range(u, 7)}
    SC = {(f, g): list(T['c', f, g]) for f in range(7) for g in range(f, 7)}
    cur = {}
    out = []
    cnt = [0]
    def ok_add(c, K, sgn):
        u, f = c; good = True; changes = []
        for (u2, f2), K2 in list(cur.items()) + [((u, f), K)]:
            pass
        return None
    def place(c, K):
        u, f = c; touched = []
        # row pairs: other placed cells in same column f, plus self
        for (u2, f2), K2 in list(cur.items()):
            if f2 == f:
                a, b = (u2, u) if u2 < u else (u, u2)
                d = diffvec(K2, K) if u2 < u else diffvec(K, K2)
                touched.append((SR[a, b], d))
            if u2 == u:
                a, b = (f2, f) if f2 < f else (f, f2)
                d = diffvec(K2, K) if f2 < f else diffvec(K, K2)
                touched.append((SC[a, b], d))
        dd = diffvec(K, K); touched.append((SR[u, u], dd)); touched.append((SC[f, f], dd))
        for s, d in touched:
            for e in range(25): s[e] -= d[e]
        good = all(min(s) >= 0 for s, d in touched)
        return touched, good
    def unplace(touched):
        for s, d in touched:
            for e in range(25): s[e] += d[e]
    def rec(i):
        cnt[0] += 1
        if limit and len(out) >= limit: return
        if i == len(cells): out.append(dict(cur)); return
        c = cells[i]
        for K in O[c]:
            touched, good = place(c, K)
            if good:
                cur[c] = K; rec(i + 1); del cur[c]
            unplace(touched)
    rec(0)
    return out, cnt[0]
if __name__ == '__main__':
    print('priority', hex(set_idle()), flush=True)
    C = json.load(open('jclasses_v.json'))
    for c in map(int, sys.argv[1:]):
        I = C[c]['inst']; t0 = time.time()
        bl, nn = enum_blocks(I['F'], I['RC'], I['CR'])
        print('cls%d blocks %s nodes %s %.1fs' % (c, None if bl is None else len(bl), nn, time.time() - t0), flush=True)
