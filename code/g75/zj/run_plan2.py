# Production run (resumable): solve the 38 classes of plan2.json, each by the task with the smallest estimate.
#   task joint:<A>:<first>:<tie>:<order> = joint problem (with decomposition, starting with wing <first>); single:<sub>:0:<tie>:<order> = row-side subproblem (fixed rows only).
#   If a row-side task has a solution (found), the class moves on to its next candidate task (joint).
# Large tasks are split into P pieces (nodes at branching level 5, numbered; piece = number mod P). One line per piece in pres_w<k>.log; finished pieces and TASKDONE are skipped.
# usage: python -I run_plan2.py [w n]   (worker w of n; tasks are assigned to workers, so no task runs twice)
import os, sys, json, subprocess, time, re, glob
H = os.path.dirname(os.path.abspath(__file__)); sys.path.insert(0, H)
import idle
EXE = os.path.join(H, 'zj.exe')
w = int(sys.argv[1]) if len(sys.argv) > 2 else 0; nw = int(sys.argv[2]) if len(sys.argv) > 2 else 1
LOG = os.path.join(H, 'pres_w%d.log' % w)
ONLY = [a for a in sys.argv[3:] if a != 'rev']
plan = json.load(open(os.path.join(H, 'plan2.json')))
def key(c): return c[1]
EST = {}
for p in plan:
    for c in p['cands']: EST[key(c)] = min(EST.get(key(c), 1e99), c[0])
def npieces(k): return max(1, min(512, int(EST[k] / 2e7)))
def load():
    done = {}; task = {}
    for fn in glob.glob(os.path.join(H, 'pres_w*.log')):
        for l in open(fn):
            m = re.match(r'PIECE (\S+) (\d+) (\d+) (\w+)', l)
            if m: done[(m.group(1), int(m.group(2)))] = m.group(4)
            m = re.match(r'TASKDONE (\S+) (\w+)', l)
            if m: task[m.group(1)] = m.group(2)
    return done, task
def owner_table():
    # tasks in decreasing estimate, each to the less loaded worker (all workers compute the same table)
    ks = sorted(EST, key=lambda k: (-EST[k], k)); load_ = [0.0] * nw; own = {}
    for k in ks:
        j = min(range(nw), key=lambda i: load_[i]); own[k] = j; load_[j] += EST[k]
    return own
def run_task(k):
    typ, nm, fs, tie, order = k.split(':'); P = npieces(k)
    fn = os.path.join(H, 'inj' if typ == 'joint' else 'in1', nm + '.in')
    if not os.path.exists(fn):   # build the input (draft addition)
        os.makedirs(os.path.dirname(fn), exist_ok=True)
        if typ == 'joint':
            i, r = re.match(r'A(\d+)_r(\d+)', nm).groups(); subprocess.run([sys.executable, '-I', os.path.join(H, 'mkj.py'), i, r, fn], check=True)
        else:
            subprocess.run([sys.executable, '-I', os.path.join(H, 'mk1.py'), nm[3:], fn], check=True)
    for j in range(P):
        done, task = load()
        if (k, j) in done: continue
        env = dict(os.environ); env['ZJ_FIRST'] = fs; env['ZJ_TIE'] = tie; env['ZJ_ORDER'] = order
        if P > 1: env['ZJ_PIECE'] = str(j); env['ZJ_NPIECES'] = str(P); env['ZJ_LEVEL'] = '5'
        sol = os.path.join(H, 'sol_%s_%s_%s_%s_p%d.txt' % (nm, fs, tie, order, j))
        out = subprocess.run([EXE, fn, '1', '0', sol], capture_output=True, text=True, env=env).stdout.strip()
        m = re.search(r'RESULT \S+ (\w+) (\d+) nodes (\d+) time ([\d.]+) priority (\S+)', out)
        if not m: print('ERROR', k, j, out, flush=True); sys.exit(1)
        st = m.group(1)
        if st != 'found' and os.path.exists(sol): os.remove(sol)
        with open(LOG, 'a') as f: f.write('PIECE %s %d %d %s nodes %s time %s priority %s %s\n' % (k, j, P, st, m.group(3), m.group(4), m.group(5), time.strftime('%m-%d %H:%M')))
        if st == 'found': break
    done, task = load()
    sts = [done.get((k, j)) for j in range(P)]
    res = 'found' if 'found' in sts else ('contradiction' if all(s == 'contradiction' for s in sts) else 'incomplete')
    with open(LOG, 'a') as f: f.write('TASKDONE %s %s pieces %d\n' % (k, res, P))
    print('TASKDONE', k, res, 'est %.2g' % EST[k], time.strftime('%H:%M'), flush=True)
    return res
if __name__ == '__main__':
    print(idle.banner(), flush=True)
    own = owner_table()
    for p in sorted(plan, key=lambda p: p['cands'][0][0]):
        for c in p['cands']:
            k = key(c); done, task = load()
            if k in task:
                if task[k] == 'contradiction': break
                continue                      # found (row side has a solution) / incomplete -> next candidate
            if own[k] != w: break             # another worker's task
            res = run_task(k)
            if res == 'contradiction': break
            if k.startswith('joint') and res == 'found': print('JOINT SOLUTION FOUND', k, flush=True); break
