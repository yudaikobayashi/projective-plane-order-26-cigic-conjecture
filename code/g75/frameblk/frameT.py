# Identify frames up to transposition (dual plane: A -> A^T; the types B/A1/A7 are preserved by duality, so one lift per transpose class suffices).
# usage: python -I frameT.py N f  -> frame3_<N>_<f>T.json
import sys, os, json
HERE = os.path.dirname(os.path.abspath(__file__)); sys.path.insert(0, HERE)
import idle
import networkx as nx
N = int(sys.argv[1]); f = int(sys.argv[2]); r = (N - f) // 3; m = f + r
fr = json.load(open(os.path.join(HERE, 'frame3_%d_%d.json' % (N, f))))
kind = ['F'] * f + ['O'] * r
def graph(B):
    G = nx.Graph()
    for i in range(m): G.add_node(('r', i), lab='r' + kind[i])
    for j in range(m): G.add_node(('c', j), lab='c' + kind[j])
    for i in range(m):
        for j in range(m):
            if B[i][j]: G.add_edge(('r', i), ('c', j), lab=str(B[i][j]))
    return G
nm = lambda a, b: a['lab'] == b['lab']; em = lambda a, b: a['lab'] == b['lab']
H = lambda G: nx.weisfeiler_lehman_graph_hash(G, node_attr='lab', edge_attr='lab', iterations=4)
keep = []; groups = {}; selfdual = 0
for B in fr:
    G = graph(B); Bt = [list(x) for x in zip(*B)]; Gt = graph(Bt)
    if any(nx.is_isomorphic(Gt, G2, node_match=nm, edge_match=em) for G2 in groups.get(H(Gt), [])): continue
    if nx.is_isomorphic(G, Gt, node_match=nm, edge_match=em): selfdual += 1
    groups.setdefault(H(G), []).append(G); keep.append(B)
json.dump(keep, open(os.path.join(HERE, 'frame3_%d_%dT.json' % (N, f)), 'w'))
print('N=%d f=%d: frames %d -> up to transpose %d (self-transpose %d) [%s]' % (N, f, len(fr), len(keep), selfdual, idle.banner()))
