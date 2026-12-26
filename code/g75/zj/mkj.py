# Joint input from the index i of A (A3_25_7.json) and the rho class r: python -I mkj.py i r out.in
import os, sys, json
H = os.path.dirname(os.path.abspath(__file__)); sys.path.insert(0, H)
from genj import *
from canon import rho_classes
L = json.load(open(os.path.join(H, '..', 'A3_25_7.json')))
i = int(sys.argv[1]); r = int(sys.argv[2])
reps, na = rho_classes(L[i], 7)
F, RC, CR = joint_from_A(L[i], reps[r]); inst = inst_joint(F, RC, CR); Gr = z5sq()
write_j(sys.argv[3], 'A%d_r%d' % (i, r), Gr, inst, targets_j(Gr, inst, n=26))
