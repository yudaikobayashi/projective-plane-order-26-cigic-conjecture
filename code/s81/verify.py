"""Independent check of a Heis orbit matrix (31 x 31, n = 26) against the full orbit-matrix equations
(same orbit list and forced entries as ../p3_E_v3/heis.py, but nothing else is shared).
input: lines 'SOLUTION cand .. kappa (...) eta (...) rows ...' (Z3-symmetric form) or a json {e,k,y,M} (general form).
usage: python -I verify.py file"""
import sys, os, json, re, ast
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
import idle
import numpy as np
n = 26

def full_check(e, k, y, M):
    """e[c][c'] in {0,1}; k[R][c]; y[T][c]; M 24x24 (rows R = 8*type+i, cols T = 8*type+j). returns list of failures"""
    M = np.array(M, dtype=np.int64); fails = []
    if M.shape != (24, 24) or (M < 0).any(): fails.append("shape/negative")
    pts = [('P', 1)] + [('A%d' % c, 9) for c in range(3)] + [('W%d' % c, 9) for c in range(3)] + [('R%d' % i, 27) for i in range(24)]
    lns = [('L', 1)] + [('Pi%d' % c, 9) for c in range(3)] + [('La%d' % c, 9) for c in range(3)] + [('T%d' % i, 27) for i in range(24)]
    def typ(s): return int(s[1:]) // 8 if s[0] in 'RT' else int(s[-1])
    def val(p, l):   # number of points of orbit p on one line of orbit l
        if l == 'L': return 9 if p[0] == 'A' else 0
        if p == 'P': return 1 if l.startswith('Pi') else 0
        if p[0] == 'A': return 1 if typ(p) == typ(l) else 0
        if l.startswith('Pi'):
            if p[0] == 'W': return 1 if typ(p) == typ(l) else 0
            return 3 if typ(p) == typ(l) else 0
        if l.startswith('La'):
            c = typ(l)
            if p[0] == 'W': return 2 if typ(p) == c else 3 * e[c][typ(p)]
            return 3 * k[int(p[1:])][c]
        if p[0] == 'W': return y[int(l[1:])][typ(p)]
        return int(M[int(p[1:]), int(l[1:])])
    A = np.array([[val(p, l) for l, _ in lns] for p, _ in pts], dtype=np.int64)
    ps = np.array([s for _, s in pts]); ls = np.array([s for _, s in lns])
    if (A < 0).any(): fails.append("negative entry")
    if not (A.sum(0) == n + 1).all(): fails.append("line sizes")
    if not (A @ ls == (n + 1) * ps).all(): fails.append("point degrees")
    # entries must be consistent as counts: a[p,l]*|l| divisible by |p| (lines of l through a point of p)
    if ((A * ls[None, :]) % ps[:, None]).any(): fails.append("divisibility")
    GL = (A.T * (27 // ps)) @ A          # sum_p a[p,l]a[p,l'] 27/|p|
    tL = 27 * np.ones((31, 31), np.int64) + np.diag(27 * n // ls)
    if not (GL == tL).all(): fails.append("line pairs %d" % int((GL != tL).sum()))
    GP = (A * ls) @ A.T                  # sum_l a[p,l]a[p',l]|l|
    tP = np.outer(ps, ps) + np.diag(n * ps)
    if not (GP == tP).all(): fails.append("point pairs %d" % int((GP != tP).sum()))
    return fails, A

def from_z3(kappa, eta, rows, a0):
    eps = [0, 0, 0] if a0 == 2 else [0, 1, 0]
    e = [[eps[(cp - c) % 3] for cp in range(3)] for c in range(3)]
    b = np.array(rows).reshape(8, 8, 3)
    M = np.zeros((24, 24), np.int64); k = [None] * 24; y = [None] * 24
    for t in range(3):
        for i in range(8):
            k[8 * t + i] = [kappa[i][(c - t) % 3] for c in range(3)]
            y[8 * t + i] = [eta[i][(c - t) % 3] for c in range(3)]
            for d in range(3):
                for j in range(8): M[8 * t + i, 8 * d + j] = b[i, j, (d - t) % 3]
    return e, k, y, M

if __name__ == "__main__":
    f = sys.argv[1]; nok = nbad = 0
    if f.endswith(".json"):
        for d in json.load(open(f)):
            fails, A = full_check(d["e"], d["k"], d["y"], d["M"])
            print(d.get("name", "?"), "OK" if not fails else fails); nok += not fails; nbad += bool(fails)
    else:
        for line in open(f):
            if not line.startswith("SOLUTION"): continue
            m = re.match(r"SOLUTION cand (\d+) a0 (\d+) kappa (\(.*\)) eta (\(.*\)) rows (.*)", line)
            kappa = ast.literal_eval(m.group(3)); eta = ast.literal_eval(m.group(4))
            rows = [list(map(int, r.split())) for r in m.group(5).split("/")]
            e, k, y, M = from_z3(kappa, eta, rows, int(m.group(2)))
            fails, A = full_check(e, k, y, M)
            hist = np.bincount(M.ravel())
            print("cand", m.group(1), "a0", m.group(2), "OK" if not fails else fails, "entry histogram", hist.tolist(), "max", int(M.max()))
            nok += not fails; nbad += bool(fails)
    print("verified OK:", nok, "failed:", nbad)
