# Repeat A410 (joint, 22 pieces) with the zj.exe that numbers pieces by a hash of the choice sequence. RESULT lines go to a410b_w<k>.log (with comp_ok0).
# usage: python -I run_a410b.py w n     (pieces j = w mod n; pieces already in the log are skipped)
import os, sys, subprocess, re, glob, time
H = os.path.dirname(os.path.abspath(__file__)); sys.path.insert(0, H)
import idle
w, nw = int(sys.argv[1]), int(sys.argv[2]); P = 22
print(idle.banner(), flush=True)
def done():
    d = set()
    for fn in glob.glob(os.path.join(H, 'a410b_w*.log')):
        for l in open(fn):
            m = re.match(r'PIECE (\d+) ', l)
            if m: d.add(int(m.group(1)))
    return d
for j in range(P):
    if j % nw != w or j in done(): continue
    env = dict(os.environ); env.update(ZJ_FIRST='1', ZJ_TIE='6', ZJ_ORDER='1', ZJ_PIECE=str(j), ZJ_NPIECES=str(P), ZJ_LEVEL='5')
    sol = os.path.join(H, 'sol_A410b_p%d.txt' % j)
    out = subprocess.run([os.path.join(H, 'zj.exe'), os.path.join(H, 'inj', 'A410_r0.in'), '1', '0', sol], capture_output=True, text=True, env=env).stdout.strip()
    if 'found' not in out.split()[2] and os.path.exists(sol): os.remove(sol)
    with open(os.path.join(H, 'a410b_w%d.log' % w), 'a') as f: f.write('PIECE %d %s %s\n' % (j, time.strftime('%m-%d %H:%M'), out.split(' depth')[0]))
    print('piece', j, out.split()[2], flush=True)
print('done', flush=True)
