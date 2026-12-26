# Controls for zj.exe: python -I ctlj.py pg8 | plant1 <sub> <s0> <s1> | plantj <Aidx> <s0> <s1> [nodelimit] | decomp ... | pieces ...
import os, sys, json, subprocess, random
H = os.path.dirname(os.path.abspath(__file__)); sys.path.insert(0, H)
import idle
from genj import *
EXE = os.path.join(H, 'zj.exe')
def run(fn, maxsol, nodes, sol='-', **env):
    e = dict(os.environ); e.update({k: str(v) for k, v in env.items()})
    return subprocess.run([EXE, fn, str(maxsol), str(nodes), sol], capture_output=True, text=True, env=e).stdout.strip()
def both(tag, Gr, inst, T, real, nl=0, nosym=True):
    fn = os.path.join(H, 'tmp_cj.in'); s1 = os.path.join(H, 'tmp_cj1.sol'); s2 = os.path.join(H, 'tmp_cj2.sol')
    write_j(fn, tag, Gr, inst, T)
    for s in (s1, s2):
        if os.path.exists(s): os.remove(s)
    o1 = run(fn, 0, nl, s1); SGT = tsym(Gr, inst, T)
    S1 = read_sols(s1, inst); ok1 = all(check_sol(Gr, inst, S, T) for S in S1)
    c1 = [canon_sol(Gr, inst, S, SGT) for S in S1]
    rc = canon_sol(Gr, inst, real, SGT) if real is not None else None
    msg = '  %s | sym: %s | Tsym %d | sols %d verified %s classes %d nodup %s | real found %s' % (tag, ' '.join(o1.split()[2:8]), len(SGT), len(S1), ok1, len(set(c1)), len(set(c1)) == len(c1), (rc in set(c1)) if rc is not None else '-')
    good = ok1 and len(set(c1)) == len(c1) and (rc is None or rc in set(c1)) and 'undecided' not in o1
    if nosym:
        o2 = run(fn, 0, nl, s2, ZJ_NOGRP=1, ZJ_NOGLOB=1); S2 = read_sols(s2, inst); ok2 = all(check_sol(Gr, inst, S, T) for S in S2)
        c2 = set(canon_sol(Gr, inst, S, SGT) for S in S2)
        msg += ' | nosym: %s sols %d verified %s classes %d same set %s' % (' '.join(o2.split()[2:8]), len(S2), ok2, len(c2), set(c1) == c2)
        good = good and ok2 and set(c1) == c2 and 'undecided' not in o2
    print(msg, flush=True)
    return good
def fakes(tag, Gr, inst, T0, nfk, seed=1):
    rng = random.Random(seed); nf = ncon = nfound = nver = 0; NL = inst['NL']; side = inst['side']
    fn = os.path.join(H, 'tmp_cj.in'); sf = os.path.join(H, 'tmp_cjf.sol')
    while nf < nfk:
        x, y = sorted(rng.sample(range(NL), 2), reverse=True)
        if side[x] != side[y]: continue
        e1, e2 = rng.sample(range(1, Gr.nE), 2)
        o1 = [e1, Gr.alpha[e1], Gr.alpha[Gr.alpha[e1]]]; o2 = [e2, Gr.alpha[e2], Gr.alpha[Gr.alpha[e2]]]
        if e2 in o1 or T0[x][y][e1] == 0: continue
        T = [[r[:] for r in row] for row in T0]
        for e in o1: T[x][y][e] -= 1; T[y][x][Gr.neg(e)] -= 1
        for e in o2: T[x][y][e] += 1; T[y][x][Gr.neg(e)] += 1
        write_j(fn, '%s_fake%d' % (tag, nf), Gr, inst, T)
        if os.path.exists(sf): os.remove(sf)
        out = run(fn, 0, 0, sf); nf += 1; ncon += ('contradiction' in out)
        if 'found' in out:
            SS = read_sols(sf, inst); nfound += 1; nver += all(check_sol(Gr, inst, S, T) for S in SS) and len(SS) > 0
    print('  %s fakes %d contradiction %d found %d (all solutions verified against the fake target: %d)' % (tag, nf, ncon, nfound, nver), flush=True)
if __name__ == '__main__':
    print(idle.banner(), flush=True)
    mode = sys.argv[1]
    if mode == 'pg8':
        from pg import build
        def frob_cyc(v, mul): return (mul(v[1], v[1]), mul(v[2], v[2]), mul(v[0], v[0]))
        def frob(v, mul): return (mul(v[0], v[0]), mul(v[1], v[1]), mul(v[2], v[2]))
        def cyc(v, mul): return (v[1], v[2], v[0])
        for nm, rho in (('A7', frob_cyc), ('B', frob), ('A1', cyc)):
            d = build(3, 0b1011, 3, rho)
            Gr = zp(7, d['alpha']); K = d['K']; Rn = len(K); P = d['ppi']; Q = d['lpi']
            def orbs(perm):
                out = []; seen = set()
                for v in range(Rn):
                    if v in seen: continue
                    o = [v]; x = perm[v]
                    while x != v: o.append(x); x = perm[x]
                    seen.update(o); out.append(o)
                return out
            fr = [o[0] for o in orbs(P) if len(o) == 1]; rcy = [o for o in orbs(P) if len(o) == 3]
            fc = [o[0] for o in orbs(Q) if len(o) == 1]; ccy = [o for o in orbs(Q) if len(o) == 3]
            al = Gr.alpha
            for u in fr:
                for o in ccy: assert sorted(al[e] for e in K[u][o[0]]) == sorted(K[u][o[1]])
            for f in fc:
                for o in rcy: assert sorted(al[e] for e in K[o[0]][f]) == sorted(K[o[1]][f])
            F = [[len(K[u][f]) for f in fc] for u in fr]; RC = [[len(K[u][o[0]]) for o in ccy] for u in fr]; CR = [[len(K[o[0]][f]) for o in rcy] for f in fc]
            # row side only (fixed rows)
            A1 = [F[i] + RC[i] for i in range(len(fr))]; typ1 = [0] * len(fc) + [1] * len(ccy)
            i1 = inst_single(A1, typ1); real1 = [sorted(K[fr[u]][(fc + [o[0] for o in ccy])[g]]) for (a, [(u, g, ng)]) in i1['cells']]
            T0 = targets_j(Gr, i1, n=8); print(nm, 'rows only: real K satisfies D = 8δ + E:', targets_j(Gr, i1, sets=real1) == T0, flush=True)
            both('pg8_%s_rows' % nm, Gr, i1, T0, real1)
            if len(fr) >= 2: fakes('pg8_%s_rows' % nm, Gr, i1, T0, 20)
            # joint (both sides)
            ij = inst_joint(F, RC, CR); nr = len(fr); nc = len(fc); realj = []
            for (a, roles) in ij['cells']:
                l, g, ng = roles[0]
                if len(roles) == 2: realj.append(sorted(K[fr[l]][fc[g]]))
                elif ng == 0: realj.append(sorted(K[fr[l]][ccy[g - nc][0]]))
                else: realj.append(sorted(K[rcy[g - nc - len(ccy) - nr][0]][fc[l - nr]]))
            Tj = targets_j(Gr, ij, n=8); print(nm, 'joint: fixed rows', nr, 'fixed cols', nc, 'cells', len(ij['cells']), 'real K satisfies both sides:', targets_j(Gr, ij, sets=realj) == Tj, flush=True)
            both('pg8_%s_joint' % nm, Gr, ij, Tj, realj)
            if nr >= 2: fakes('pg8_%s_joint' % nm, Gr, ij, Tj, 20)
    elif mode == 'plant1':
        i, s0, s1 = map(int, sys.argv[2:5]); nl = int(sys.argv[5]) if len(sys.argv) > 5 else 0
        D = json.load(open(os.path.join(H, 'subs_distinct.json')))
        Gr = z5sq(); A, typ = sub_to_A(D[i]['sub']); inst = inst_single(A, typ); good = 0
        for seed in range(s0, s1):
            S = random_sets(Gr, inst, random.Random(seed)); T = targets_j(Gr, inst, sets=S)
            good += both('plant1_sub%d_s%d' % (i, seed), Gr, inst, T, S, nl)
        print('PLANT1 sub', i, 'seeds', s0, s1, 'all ok', good, 'of', s1 - s0, flush=True)
    elif mode == 'plantj':
        ai, s0, s1 = map(int, sys.argv[2:5]); nl = int(sys.argv[5]) if len(sys.argv) > 5 else 0
        from canon import rho_classes
        L = json.load(open(os.path.join(H, '..', 'A3_25_7.json')))
        reps, na = rho_classes(L[ai], 7); F, RC, CR = joint_from_A(L[ai], reps[0])
        Gr = z5sq(); inst = inst_joint(F, RC, CR); good = 0
        for seed in range(s0, s1):
            S = random_sets(Gr, inst, random.Random(seed)); T = targets_j(Gr, inst, sets=S)
            good += both('plantj_A%d_s%d' % (ai, seed), Gr, inst, T, S, nl, nosym=False)
        print('PLANTJ A', ai, 'seeds', s0, s1, 'all ok', good, 'of', s1 - s0, flush=True)
    elif mode == 'decomp':
        # Does the existence test with decomposition (as in production, maxsol = 1) give the same answer as full enumeration without decomposition? Planted solutions and fakes (one pair's target moved by one class on one side).
        ai, s0, s1 = map(int, sys.argv[2:5]); nl = int(sys.argv[5]) if len(sys.argv) > 5 else 2000000
        from canon import rho_classes
        L = json.load(open(os.path.join(H, '..', 'A3_25_7.json')))
        reps, na = rho_classes(L[ai], 7); F, RC, CR = joint_from_A(L[ai], reps[0])
        Gr = z5sq(); inst = inst_joint(F, RC, CR); NL = inst['NL']; side = inst['side']
        fn = os.path.join(H, 'tmp_cd.in'); sf = os.path.join(H, 'tmp_cd.sol')
        agree = tot = nfound = ncon = nver = nund = 0
        for seed in range(s0, s1):
            rng = random.Random(1000 + seed)
            S = random_sets(Gr, inst, rng); T0 = targets_j(Gr, inst, sets=S)
            for fake in range(0, 5):
                T = [[r[:] for r in row] for row in T0]
                if fake:
                    while True:
                        x, y = sorted(rng.sample(range(NL), 2), reverse=True)
                        if side[x] != side[y]: continue
                        e1, e2 = rng.sample(range(1, 25), 2)
                        o1 = [e1, Gr.alpha[e1], Gr.alpha[Gr.alpha[e1]]]; o2 = [e2, Gr.alpha[e2], Gr.alpha[Gr.alpha[e2]]]
                        if e2 in o1 or T[x][y][e1] == 0: continue
                        break
                    for e in o1: T[x][y][e] -= 1; T[y][x][Gr.neg(e)] -= 1
                    for e in o2: T[x][y][e] += 1; T[y][x][Gr.neg(e)] += 1
                write_j(fn, 'cd_A%d_s%d_f%d' % (ai, seed, fake), Gr, inst, T)
                ref = run(fn, 1, nl, '-', ZJ_DECOMP=0).split()[2]
                for fs in (0, 1):
                    if os.path.exists(sf): os.remove(sf)
                    st = run(fn, 1, nl, sf, ZJ_FIRST=fs).split()[2]
                    tot += 1; agree += (st == ref) or 'undecided' in (st, ref); nund += 'undecided' in (st, ref)
                    if st == 'found':
                        nfound += 1; SS = read_sols(sf, inst); nver += len(SS) == 1 and check_sol(Gr, inst, SS[0], T)
                    if st == 'contradiction': ncon += 1
                    if fake == 0 and st != 'found': print('  MISSED planted', seed, fs, st)
        print('DECOMP A%d seeds %d..%d: runs %d agree with no-decomposition %d (undecided in either: %d) found %d (verified %d) contradiction %d' % (ai, s0, s1, tot, agree, nund, nfound, nver, ncon), flush=True)
    elif mode == 'pieces':
        # With the production settings (pieces, ZJ_TIE, ZJ_ORDER, ZJ_FIRST, existence test), is the planted solution found in some piece?
        # python -I ctlj.py pieces joint <Aidx> <P> <first> <tie> <order> <s0> <s1>   /   pieces single <sub> <P> 0 <tie> <order> <s0> <s1>
        kind = sys.argv[2]; idx, P, fs, tie, order, s0, s1 = map(int, sys.argv[3:10]); Gr = z5sq()
        if kind == 'joint':
            from canon import rho_classes
            L = json.load(open(os.path.join(H, '..', 'A3_25_7.json')))
            reps, na = rho_classes(L[idx], 7); inst = inst_joint(*joint_from_A(L[idx], reps[0]))
        else:
            D = json.load(open(os.path.join(H, 'subs_distinct.json'))); A, typ = sub_to_A(D[idx]['sub']); inst = inst_single(A, typ)
        fn = os.path.join(H, 'tmp_cp.in'); sf = os.path.join(H, 'tmp_cp.sol'); good = 0
        for seed in range(s0, s1):
            S = random_sets(Gr, inst, random.Random(5000 + seed)); T = targets_j(Gr, inst, sets=S); write_j(fn, 'cp_%s%d_s%d' % (kind, idx, seed), Gr, inst, T)
            nfound = nver = 0; nodes = 0
            for j in range(P):
                if os.path.exists(sf): os.remove(sf)
                out = run(fn, 1, 0, sf, ZJ_PIECE=j, ZJ_NPIECES=P, ZJ_LEVEL=5, ZJ_FIRST=fs, ZJ_TIE=tie, ZJ_ORDER=order)
                nodes += int(out.split()[5])
                if out.split()[2] == 'found':
                    nfound += 1; SS = read_sols(sf, inst); nver += len(SS) == 1 and check_sol(Gr, inst, SS[0], T)
            good += nfound >= 1 and nver == nfound
            print('  seed %d: pieces %d, found in %d piece(s), verified %d, nodes %d' % (seed, P, nfound, nver, nodes), flush=True)
        print('PIECES %s %d P %d first %d tie %d order %d: planted found and verified in %d of %d seeds' % (kind, idx, P, fs, tie, order, good, s1 - s0), flush=True)
