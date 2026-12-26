# Joint (row+column) fixed-block instances for every A in ../A3_25_7.json, built from A and an order-3 automorphism (P,Q)
# with 7 fixed rows and 7 fixed cols.  Instance = (F 7x7, RC 7x7, CR 7x7):
#   F[u][f] = A[u][f] fixed row x fixed col;  RC[u][g] = A[u][rep of col 3-cycle g] (g=0..5) + pencil group (1);
#   CR[f][t] = A[rep of row 3-cycle t][f] (t=0..5) + edge-point group (1).
import json, time
from isocore import refine, isos
import psutil
p = psutil.Process(); p.nice(getattr(psutil, 'IDLE_PRIORITY_CLASS', 19)); print('priority', hex(p.nice()), flush=True)
L = json.load(open('../A3_25_7.json'))
N = 25
out = []
t0 = time.time()
for i, A in enumerate(L):
    auts = isos(A, A)
    r3 = [(P, Q) for P, Q in auts if any(P[u] != u for u in range(N)) and all(P[P[P[u]]] == u for u in range(N))
          and all(Q[Q[Q[v]]] == v for v in range(N)) and sum(P[u] == u for u in range(N)) == 7 and sum(Q[v] == v for v in range(N)) == 7]
    insts = []
    for P, Q in r3:
        fr = [u for u in range(N) if P[u] == u]; fc = [v for v in range(N) if Q[v] == v]
        def cyc(R):
            s = set(); o = []
            for x in range(N):
                if x in s or R[x] == x: continue
                c = [x, R[x], R[R[x]]]; assert R[c[2]] == x; s.update(c); o.append(c)
            return o
        cc = cyc(Q); rc = cyc(P)
        for u in fr:
            for c in cc: assert A[u][c[0]] == A[u][c[1]] == A[u][c[2]]
        for f in fc:
            for c in rc: assert A[c[0]][f] == A[c[1]][f] == A[c[2]][f]
        F = [[A[u][f] for f in fc] for u in fr]
        RC = [[A[u][c[0]] for c in cc] + [1] for u in fr]
        CR = [[A[c[0]][f] for c in rc] + [1] for f in fc]
        # row sums: general point on 27 regular lines; general line has 27 regular points
        for u in range(7): assert sum(F[u]) + 3 * sum(RC[u]) == 27
        for f in range(7): assert sum(F[u][f] for u in range(7)) + 3 * sum(CR[f]) == 27
        insts.append(dict(F=F, RC=RC, CR=CR))
    out.append(dict(i=i, n_rho=len(r3), insts=insts))
    if i % 200 == 0: print(i, '%.0fs' % (time.time() - t0), flush=True)
json.dump(out, open('joint_raw.json', 'w'))
print('done %.0fs' % (time.time() - t0))
