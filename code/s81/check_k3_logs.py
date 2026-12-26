"""Post-hoc check of a pipeline.py run: every candidate's verdict must come from k3x5 result lines of its own classes.

pipeline.py writes one line per candidate to pipe_done_<tag>.txt ("k verdict a0 .. M m classes C ..."), and k3x5 appends
one line per class to pipe_k3_<tag>.log ("q cand<k>_cls<q>: verdict ...").  For each candidate k in the done files this checks:
  - the verdict is "contradiction";
  - if C = 0 (no N-matrix): the k3x5 log has no line for cand<k>;
  - if C > 0: for every q = 0..C-1 the log has a line "q cand<k>_cls<q>: contradiction" (the class index matches the line
    number q), every line for that class says "contradiction", and there is no line for a class q >= C.
Read-only; the files may still be growing (the candidate being computed is reported as "in progress").
usage: python -I check_k3_logs.py [folder] [tag ...]     (default: this folder, all tags with a pipe_done_<tag>.txt)
Exit code 0 if no problem was found."""
import sys, os, re, glob
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
import idle  # sets idle priority

folder = os.path.abspath(sys.argv[1]) if len(sys.argv) > 1 else os.path.dirname(os.path.abspath(__file__))
tags = sys.argv[2:] or sorted(re.match(r"pipe_done_(.+)\.txt$", os.path.basename(p)).group(1)
                              for p in glob.glob(os.path.join(folder, "pipe_done_*.txt")))
LINE = re.compile(r"^(\d+) cand(\d+)_cls(\d+): (\S+)")
problems = []
ncand = nzero = ncls = nlines = 0
for tag in tags:
    donef = os.path.join(folder, f"pipe_done_{tag}.txt"); logf = os.path.join(folder, f"pipe_k3_{tag}.log")
    res = {}  # (k, q) -> list of verdicts
    if os.path.exists(logf):
        for line in open(logf):
            m = LINE.match(line)
            if not m: continue
            q, k, c, v = int(m.group(1)), int(m.group(2)), int(m.group(3)), m.group(4)
            nlines += 1
            if q != c: problems.append(f"{tag}: log line number {q} for cand{k}_cls{c}")
            res.setdefault((k, c), []).append(v)
    seen = set()
    for line in open(donef):
        f = line.split()
        if not f: continue
        k, verdict, C = int(f[0]), f[1], int(f[f.index("classes") + 1])
        if k in seen: problems.append(f"{tag}: candidate {k} twice in the done file")
        seen.add(k); ncand += 1
        if verdict != "contradiction": problems.append(f"{tag}: candidate {k} verdict {verdict}")
        if C == 0:
            nzero += 1
            if any(kk == k for (kk, _) in res): problems.append(f"{tag}: candidate {k} has 0 classes but k3x5 lines")
            continue
        for q in range(C):
            vs = res.get((k, q))
            if not vs: problems.append(f"{tag}: candidate {k} class {q}: no k3x5 line"); continue
            if any(v != "contradiction" for v in vs): problems.append(f"{tag}: candidate {k} class {q}: k3x5 says {vs}")
            ncls += 1
        extra = sorted(q for (kk, q) in res if kk == k and q >= C)
        if extra: problems.append(f"{tag}: candidate {k} has {C} classes but k3x5 lines for classes {extra}")
    running = sorted({k for (k, _) in res if k not in seen})
    if running: print(f"{tag}: in progress (k3x5 lines but no done line): candidates {running}")
print(f"folder {folder}, tags {tags}")
print(f"candidates {ncand} (no N-matrix: {nzero}), classes checked {ncls}, k3x5 result lines read {nlines}")
print("problems:", len(problems))
for p in problems[:50]: print("  " + p)
sys.exit(1 if problems else 0)
