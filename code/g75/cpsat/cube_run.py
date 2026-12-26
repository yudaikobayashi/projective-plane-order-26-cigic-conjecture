# Resumable driver for cube.py's method (same model, same cubes) on a list of joint classes.
# usage: python cube_run.py <worker_tag> [494]  (494 = the 48 classes of the g75_fix side)      (ROT=1 always; Idle)
# Claims classes in LIST order via claim/cls<c>.pid (a stale claim whose pid is dead is retaken); writes done/cls<c>.txt with the RESULT line.
# Per class, cube-level progress is appended to done/cls<c>.cubes: "I <key>" = cube INFEASIBLE, "S <key>" = cube split; on restart these are reused.
# If any cube is FEASIBLE: verify, write FOUND.txt and stop all work (other worker stops when it sees FOUND.txt).
import os, sys, json, time
os.environ['ROT'] = '1'
import cube
from cube import partial, solve_cube, GAM, Gr, C
from vjoint import lines_of, all_targets, check
import psutil
print('priority', hex(cube.PRI), flush=True)
LIST = [38, 36, 24, 4, 57, 37, 58, 80, 74, 62, 65, 45, 67, 81, 64, 78, 44, 73, 18, 68, 69, 33]
if len(sys.argv) > 2 and sys.argv[2] == 'all':   # draft addition: all 86 joint classes
    LIST = list(range(len(C)))
elif len(sys.argv) > 2 and sys.argv[2] == 'one':   # draft addition: the classes given after 'one'
    LIST = [int(a) for a in sys.argv[3:]]
elif len(sys.argv) > 2 and sys.argv[2] == '494':   # the 48 joint classes with no remaining (220-side) transpose class; most big cells first
    LIST = [i for _, i in sorted(((-sum(1 for r in c['inst']['F'] for x in r if x >= 3), i) for i, c in enumerate(C) if c['n_remaining'] == 0))]
PARAM = {33: (120, 6), 69: (120, 6)}     # (per-cube seconds, initial cube depth); default (60, 4)
os.makedirs('done', exist_ok=True); os.makedirs('claim', exist_ok=True)
tag = sys.argv[1]
def claim(c):
    if os.path.exists('done/cls%d.txt' % c): return False
    f = 'claim/cls%d.pid' % c
    try:
        fd = os.open(f, os.O_CREAT | os.O_EXCL | os.O_WRONLY); os.write(fd, str(os.getpid()).encode()); os.close(fd); return True
    except FileExistsError:
        try: pid = int(open(f).read().strip() or 0)
        except Exception: pid = 0
        if pid and psutil.pid_exists(pid) and 'python' in psutil.Process(pid).name().lower(): return False
        os.remove(f); return claim(c)
key = lambda B: ';'.join('%d,%d:%s' % (u, f, '.'.join(map(str, K))) for (u, f), K in sorted(B.items()))
def run(c):
    TL, D0 = PARAM.get(c, (60, 4))
    I = C[c]['inst']; F, RC, CR = I['F'], I['RC'], I['CR']; t0 = time.time()
    size, rows, cols = lines_of(F, RC, CR); T = all_targets(Gr, size, rows, cols, 26)
    if T is None: return 'RESULT cls%d INFEASIBLE(counts)' % c
    cells = sorted([(u, f) for u in range(7) for f in range(7) if F[u][f] >= 3], key=lambda x: (-F[x[0]][x[1]], x))
    order = []; rest = cells[:]
    while rest:
        best = max(rest, key=lambda x: (sum(1 for y in order if y[0] == x[0] or y[1] == x[1]), F[x[0]][x[1]], -x[0], -x[1]))
        order.append(best); rest.remove(best)
    d0 = min(D0, len(order))
    canon = lambda B: tuple(sorted(B.items()))
    cubes0 = partial(F, T, order, d0)
    cubes = [B for B in cubes0 if all(canon(B) <= canon({k: tuple(sorted(s[x] for x in v)) for k, v in B.items()}) for s in GAM)]
    logf = 'done/cls%d.cubes' % c
    I_done, S_done = set(), set()
    if os.path.exists(logf):
        for l in open(logf):
            w = l.split()
            if len(w) == 2: (I_done if w[0] == 'I' else S_done).add(w[1])
    print('cls%d big cells %d d0 %d TL %d cubes %d/%d (resume: %d infeasible, %d split)' % (c, len(order), d0, TL, len(cubes), len(cubes0), len(I_done), len(S_done)), flush=True)
    lf = open(logf, 'a')
    stack = [(B, d0) for B in cubes]; nsolved = nskip = nsplit = 0; undec = 0; tcp = 0.0
    while stack:
        if os.path.exists('FOUND.txt'): return None
        B, d = stack.pop(); k = key(B)
        if k in I_done: nskip += 1; continue
        if k in S_done:
            d2 = min(d + 2, len(order)); stack.extend((S, d2) for S in partial(F, T, order, d2, fixed=B)); continue
        tl = TL if d < len(order) else 8 * TL
        st, tm, sols, _ = solve_cube(size, rows, cols, T, B, tl); tcp += tm; nsolved += 1
        if st in ('OPTIMAL', 'FEASIBLE'):
            ok = check(Gr, sols[0], size, rows, cols, T)
            open('FOUND.txt', 'w').write('cls%d cube %s verified=%s\n%r\n' % (c, k, ok, sols[0]))
            return 'RESULT cls%d FOUND verified=%s cube %s' % (c, ok, k)
        if st == 'INFEASIBLE': lf.write('I %s\n' % k); lf.flush()
        elif d >= len(order): undec += 1
        else:
            lf.write('S %s\n' % k); lf.flush()
            d2 = min(d + 2, len(order)); stack.extend((S, d2) for S in partial(F, T, order, d2, fixed=B)); nsplit += 1
        if nsolved % 20 == 0: print('  progress cls%d solved %d skipped %d stack %d split %d %.0fs' % (c, nsolved, nskip, len(stack), nsplit, time.time() - t0), flush=True)
    st = 'UNDECIDED' if undec else 'INFEASIBLE'
    return 'RESULT cls%d %s cubes %d/%d models %d (this run) skipped %d splits %d undecided_full_depth %d cpsat %.1fs total %.1fs rem=%d ntc=%d' % (
        c, st, len(cubes), len(cubes0), nsolved, nskip, nsplit, undec, tcp, time.time() - t0, C[c]['n_remaining'], len(C[c]['tclasses']))
for c in LIST:
    if os.path.exists('FOUND.txt'): print('FOUND.txt exists: stop', flush=True); break
    if not claim(c): continue
    r = run(c)
    if r is None: print('stopped (FOUND by other worker)', flush=True); break
    print(r, flush=True)
    if 'UNDECIDED' not in r: open('done/cls%d.txt' % c, 'w').write(r + '\n')
    os.remove('claim/cls%d.pid' % c)
    if 'FOUND' in r: break
print('worker %s exit' % tag, flush=True)
