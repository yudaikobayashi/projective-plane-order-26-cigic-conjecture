# Summary: which of the 38 classes of plan2.json (= the remaining 220 transpose classes) are eliminated by tasks with a contradiction in pres_w*.log.
import os, sys, json, re, glob
H = os.path.dirname(os.path.abspath(__file__))
plan = json.load(open(os.path.join(H, 'plan2.json'))); J = json.load(open(os.path.join(H, 'jclasses.json')))
R = {('A%d_r0' % r[0]): r for r in json.load(open(os.path.join(H, 'remaining.json')))}
task = {}; nodes = {}; tm = {}
for fn in glob.glob(os.path.join(H, 'pres_w*.log')):
    for l in open(fn):
        m = re.match(r'TASKDONE (\S+) (\w+)', l)
        if m: task[m.group(1)] = m.group(2)
        m = re.match(r'PIECE (\S+) \d+ \d+ \w+ nodes (\d+) time ([\d.]+)', l)
        if m: nodes[m.group(1)] = nodes.get(m.group(1), 0) + int(m.group(2)); tm[m.group(1)] = tm.get(m.group(1), 0) + float(m.group(3))
dead_single = {k.split(':')[1] for k, v in task.items() if v == 'contradiction' and k.startswith('single')}
dead_joint = {k.split(':')[1] for k, v in task.items() if v == 'contradiction' and k.startswith('joint')}
kc = kt = 0; left = []
for ci, v in enumerate(J):
    by = None
    if any(nm in dead_joint for nm in v): by = 'joint'
    # row side: a member (A, A^T) is eliminated if its row or column subproblem is eliminated
    if all(('sub%d' % R[nm][3]) in dead_single or ('sub%d' % R[nm][4]) in dead_single for nm in v): by = by or 'single'
    if by: kc += 1; kt += len(v)
    else: left.append((ci, len(v)))
print('joint classes killed %d / %d, transpose classes killed %d / %d' % (kc, len(J), kt, sum(len(v) for v in J)))
print('remaining (class index, size):', left)
print('tasks done:', {s: sum(1 for v in task.values() if v == s) for s in set(task.values())}, 'total nodes %.4g' % sum(nodes[k] for k in task), 'time %.0f s' % sum(tm[k] for k in task))
for k in sorted(task, key=lambda k: -nodes.get(k, 0))[:12]: print('  ', k, task[k], 'nodes %d time %.0f s' % (nodes.get(k, 0), tm.get(k, 0)))
