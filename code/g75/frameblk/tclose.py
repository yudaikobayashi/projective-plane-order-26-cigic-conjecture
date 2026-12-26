# Completeness check: is the enumerated list (isomorphism classes) closed under transposition? Transposition is not used as a symmetry in the enumeration (rows and columns are treated separately in frames and matrices),
# so an omission could break the closure.  usage: python -I tclose.py A3_<N>_<f>.json ...  -> tclose.log
import sys, os, json
HERE = os.path.dirname(os.path.abspath(__file__)); sys.path.insert(0, HERE)
import idle, numpy as np
sys.stdout.reconfigure(encoding="utf-8")
from canon import canon, rho_classes
for fn in sys.argv[1:]:
    As = [np.array(A) for A in json.load(open(os.path.join(HERE, fn)))]
    S = set(canon(A) for A in As)
    miss = sum(1 for A in As if canon(A.T) not in S)
    f = int(fn.split('_')[2].split('.')[0].rstrip('T'))
    norho = sum(1 for A in As if not rho_classes(A, f)[0])
    line = '%s: classes %d, transpose not in list %d, without an order-3 automorphism of the right type %d [%s]' % (fn, len(S), miss, norho, idle.banner())
    print(line); open(os.path.join(HERE, 'tclose.log'), 'a', encoding='utf-8').write(line + '\n')
