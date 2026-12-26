# Row-side input (fixed rows only) in zj format: python -I mk1.py i out.in
import os, sys, json
H = os.path.dirname(os.path.abspath(__file__)); sys.path.insert(0, H)
from genj import *
D = json.load(open(os.path.join(H, 'subs_distinct.json')))
i = int(sys.argv[1]); A, typ = sub_to_A(D[i]['sub']); inst = inst_single(A, typ); Gr = z5sq()
write_j(sys.argv[2], 'sub%d' % i, Gr, inst, targets_j(Gr, inst, n=26))
