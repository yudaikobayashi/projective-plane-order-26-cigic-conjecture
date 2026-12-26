# Group the joint instances of all 1416 A into classes under: permutations of fixed rows, fixed cols, row groups, col groups, and transpose.
import json, networkx as nx
from networkx.algorithms.isomorphism import GraphMatcher
from vjoint import set_idle
print('priority', hex(set_idle()))
R = json.load(open('joint_raw.json'))
X = json.load(open('extract.json'))   # written by extract.py
def graph(I, dual=False):
    F, RC, CR = I['F'], I['RC'], I['CR']
    if dual: F, RC, CR = [list(r) for r in zip(*F)], CR, RC
    G = nx.Graph()
    for u in range(7):
        G.add_node(('r', u), k=0); G.add_node(('c', u), k=1); G.add_node(('rg', u), k=2); G.add_node(('cg', u), k=3)
    for u in range(7):
        for f in range(7): G.add_edge(('r', u), ('c', f), w=F[u][f])
        for g in range(7): G.add_edge(('r', u), ('cg', g), w=RC[u][g])
    for f in range(7):
        for t in range(7): G.add_edge(('c', f), ('rg', t), w=CR[f][t])
    return G
def inv(G):
    return nx.weisfeiler_lehman_graph_hash(G, node_attr='k', edge_attr='w', iterations=4)
nm = lambda a, b: a['k'] == b['k']; em = lambda a, b: a['w'] == b['w']
def iso(G, H): return GraphMatcher(G, H, node_match=nm, edge_match=em).is_isomorphic()
for r in R: assert r['n_rho'] == 2 and iso(graph(r['insts'][0]), graph(r['insts'][1]))
for r in R:   # A and A^T give transposed instances
    j = X[r['i']]['T']; assert iso(graph(R[j]['insts'][0]), graph(r['insts'][0], dual=True))
print('checks: both rho give same instance; A^T instance = transpose of A instance: OK')
classes = []   # (rep graph, rep dual graph, hashes, members)
for r in R:
    G = graph(r['insts'][0]); h = inv(G)
    for c in classes:
        if h in c['h'] and (iso(G, c['G']) or iso(G, c['GD'])): c['m'].append(r['i']); break
    else:
        GD = graph(r['insts'][0], dual=True)
        classes.append(dict(G=G, GD=GD, h={h, inv(GD)}, m=[r['i']], inst=r['insts'][0]))
tcl = lambda i: min(i, X[i]['T'])
rem = json.load(open('../zj/remaining.json'))   # the 220 transpose classes left by the first program (zy)
remT = set(min(x[0], x[1]) for x in rem)
assert all(X[x[0]]['T'] == x[1] for x in rem)
out = []
for c in classes:
    tc = sorted(set(tcl(i) for i in c['m']))
    out.append(dict(rep=c['m'][0], inst=c['inst'], A=c['m'], tclasses=tc, n_remaining=len([t for t in tc if t in remT])))
json.dump(out, open('jclasses_v.json', 'w'))
print('joint classes over all 1416 A:', len(out), ' transpose classes covered:', len(set(t for o in out for t in o['tclasses'])))
print('remaining(220) transpose classes:', len(remT), ' joint classes touching them:', sum(o['n_remaining'] > 0 for o in out),
      ' mixed classes:', sum(0 < o['n_remaining'] < len(o['tclasses']) for o in out))
