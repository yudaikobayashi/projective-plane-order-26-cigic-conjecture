# Re-solve the 45 subproblems on which the first program (zy) reported a contradiction, with the independently written zj.exe (row side, Stab(P) symmetry breaking).
# The setting (ZJ_TIE, ZJ_ORDER) is chosen among 25 by 300-sample estimates -> verify45b.log (resumable)
import os, sys, json, subprocess, re
H = os.path.dirname(os.path.abspath(__file__)); sys.path.insert(0, H)
import idle
# draft: the 45 row-side subproblems on which the first program (zy) reported a contradiction
subs = [int(x) for x in open(os.path.join(H, 'subs45.txt')).read().split()]
CFG = [(t, 0) for t in range(13)] + [(0, o) for o in range(1, 9)] + [(4, 1), (4, 2), (6, 1), (6, 2)]
LOG = os.path.join(H, 'verify45b.log'); done = set()
if os.path.exists(LOG):
    for l in open(LOG):
        m = re.match(r'VERIFY sub(\d+) ', l)
        if m: done.add(int(m.group(1)))
print(idle.banner(), 'subs', len(subs), flush=True)
EXE = os.path.join(H, 'zj.exe')
for s in subs:
    if s in done: continue
    fn = os.path.join(H, 'in1', 'sub%d.in' % s)
    if not os.path.exists(fn):
        os.makedirs(os.path.dirname(fn), exist_ok=True); subprocess.run([sys.executable, '-I', os.path.join(H, 'mk1.py'), str(s), fn])
    best = None
    for (t, o) in CFG:
        env = dict(os.environ); env.update(ZJ_TIE=str(t), ZJ_ORDER=str(o))
        out = subprocess.run([EXE, fn, '-300', '0'], capture_output=True, text=True, env=env).stdout
        e = float(re.search(r'total ([0-9.e+]+)', out).group(1))
        if best is None or e < best[0]: best = (e, t, o)
    env = dict(os.environ); env.update(ZJ_TIE=str(best[1]), ZJ_ORDER=str(best[2]))
    out = subprocess.run([EXE, fn, '1', '0'], capture_output=True, text=True, env=env).stdout.strip()
    with open(LOG, 'a') as f: f.write('VERIFY sub%d %s tie %d order %d est %.3g\n' % (s, ' '.join(out.split()[2:9]), best[1], best[2], best[0]))
print('done', flush=True)
