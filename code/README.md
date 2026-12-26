# Code

Source licence: MIT (`LICENSE` in this directory).

## Hand proofs: `arith_check.py`

The results of Sections 1–3 of the paper are proved by hand. `arith_check.py` re-computes the small arithmetic used in the proofs of Section 3:

- Section 2 of the output (`== 2a` to `== 2f`): orbit counts used in Theorems 3.3 and 3.4 and in the proof of Theorem 1.4 (Z25: k = 2 only; Z9 / Z81 divisibility; Z3² with t ∈ {0, 3} by Burnside's lemma; Z5² with m ≥ 7 has no solution; Z3⁴ with a hyperplane of antiflag elements gives 7/3 orbits on L).
- Section 1 (`== 1a` to `== 1c`) and `== 2g`: background checks not used in the paper (a norm criterion for Hughes' conditions with a positive control in PG(2, q) for q = 2, 3, 5, 7, 11, and Hughes' condition for n = 26).

Run: `python -I arith_check.py > out.log` (about 10 seconds; Python 3 with `sympy` and `numpy`). Expected output: `expected/arith_check.log` (reproduced identically on 2026-12-14).

## Theorem 1.5 (1): no collineation group of order 81 (`s81/`)

Requirements: Python 3 with `numpy`; a C compiler: `gcc -O2 -o k3x5.exe k3x5.c`.

| Step (paper, Section 5) | Command | Output | Time |
|---|---|---|---|
| Computation 1: orbit matrices of S | `python -I orbmat3.py 26` | `orbmat_n26.txt` (3640 lines; log `expected/orbmat_n26.log`). `orbmat3.py 8` gives 1 line, the orbit matrix of PG(2,8) | 8 min |
| Computations 2 and 3 for candidates `start, start+step, … < stop` | `python -I pipeline.py start stop step` | `pipe_done_<step>_<start>.txt`, one line per candidate: `k contradiction a0 … M <N-matrices> classes <classes> …` | 10 s to a few hours per candidate on a free core (a0 = 2: mostly 10 s to 15 min; a0 = 5, candidates 3211–3639: mostly 45 min to 1.5 h, up to 5 h) |
| Full run | `python -I pipeline.py 0 3640 2` and `python -I pipeline.py 1 3640 2` (any split into ranges covers the same candidates) | `expected/pipe_done_<tag>.txt` for the 12 tags `2_0`, `2_1`, `6_0`–`6_5`, `4_0`–`4_3` (3640 lines in all, each candidate once; see below) | elapsed times add up to 1447 h (z3sym 835 h, k3x5 613 h) on a computer shared with other jobs; CPU time not recorded, smaller |
| Independent count of the orbit matrices of S | `gcc -O2 -o enum.exe enum.c`; `enum.exe enum 26 2> enum_n26.log \| sort -u > mine.txt` and `enum.exe canon 26 < orbmat_n26.txt \| sort -u > theirs.txt` | `expected/enum_n26.log` (4356 leaves, 3640 distinct canonical forms: 3211 with a0 = 2, 429 with a0 = 5); `mine.txt` and `theirs.txt` are identical (3640 lines, SHA-256 `e87e58cb…5f33d1ec`), and `canon` reports `failing 0` | 1 s |
| Positive control of `enum.c` | `python -I pg28_control.py > pg28.txt` (PG(2,8), a group of order 27 fixing (P, L)); `grep '\|' pg28.txt \| enum.exe canon 8` and `enum.exe enum 8` | `expected/pg28_control.log`; both print the line of `expected/enum_n8.txt` (= `orbmat_n8.txt`) | 1 s |
| Symmetry breaking of `enum.c` | `ONLYA0=2 NOSYM=1 enum.exe enum 26 0 0` (no symmetry breaking; only a0 = 2, c = w = (3,2,1,1,1,0,0,0)), compare after `sort -u` with `ONLYA0=2 enum.exe enum 26 0 0` | `expected/enum_nosym_check.log` (1790640 leaves); 1409 classes in both runs | 10 s |
| Independent Φ-lift search | `python -I k3v.py real_sel.txt 0 4` | `expected/real_k3v_*.log`: the 4 real N-matrices give a contradiction, with the same numbers of first-row candidates as `k3x5` | 1 h |
| Independent count of N-matrices | `python -I m_enum.py 3 4 1` | `expected/m_enum.log`: 48, 48, 384 N-matrices, as `pipeline.py` | 7 min |
| All orbit equations of N | `python -I verify.py expected/n_matrices_sample.log` | 335 / 335 OK | 1 min |
| Positive controls of `k3x5` | `k3x5.exe control_x_in.txt 0 28 8 1000 1000000000 cx5_done.txt cx5.log`, then `k3x5.exe control_x_in.txt 28 32 8 1000 1000000000 cx5_done.txt cx5.log` (two calls: one call over lines 0–31 stops after line 27, where the matrix size changes from 6 to 8; production calls `k3x5` on one line at a time). `control_x_in.txt` is written by `python -I mkcontrol_x.py` (needs `ortools`; reproduces the file byte for byte) | `expected/cx5_done.txt`: PG(2,8) lifts found 4/4, perturbed 24/24 contradiction, planted lifts found 4/4 | 2 min |
| Check that every verdict comes from the k3x5 lines of its own classes | extract `expected/pipe_k3_logs.tar.gz` (the 12 logs `pipe_k3_<tag>.log` of the full run) into a copy of `expected/`, then `python -I check_k3_logs.py <that folder>` | `candidates 3640 (no N-matrix: 239), classes checked 68104, k3x5 result lines read 68367`, `problems: 0`; for each candidate with C classes, lines `q cand<k>_cls<q>: contradiction` for q = 0..C−1 in `pipe_k3_<tag>.log` | 1 s |

`pipeline.py` takes the verdict of a class only from the k3x5 result line of that class (`q cand<k>_cls<q>`) and stops with an error if there is none. `pipeline.py` is resumable (candidates already in its `pipe_done_*` file are skipped) and reports `contradiction`, `survives` or `undecided` per candidate. Result of the full run (finished 2026-12-26): 3640 × `contradiction`, no `survives`, no `undecided`; 239 candidates without N-matrix, 103774 N-matrices in 68104 classes for the other 3401 (a0 = 2: 3211 candidates, 65620 N-matrices, 31492 classes; a0 = 5: 429 candidates, 38154 N-matrices, 36612 classes).

The full run was started as the two commands above (tags `2_0`, `2_1`) and later, to use more cores, continued from the `pipe_done` files with the remaining candidates split over more processes: `pipeline.py 0 2800 2`, `1 2800 2`, `pipeline.py 2800+i 3500 6` (i = 0..5, tags `6_*`) and `pipeline.py 3500+i 3640 4` (i = 0..3, tags `4_*`). The processes were stopped and restarted several times (a candidate that was interrupted is computed again from the start; this is why the logs have 68367 result lines for 68104 classes, all `contradiction`). The times in the `pipe_done` files are elapsed times on a shared computer and are not comparable between candidates.

**Sample re-run (about 30 minutes):** `python -I pipeline.py 0 40 1`, then compare `pipe_done_1_0.txt` with the lines of candidates 0–39 in `expected/pipe_done_2_0.txt` and `expected/pipe_done_2_1.txt` (the verdict and the numbers of N-matrices and classes must agree; the times differ).

## Theorem 1.5 (2): type A7 for Z5² ⋊ Z3 (`g75/`)

`A3_25_7.json`: the 1416 matrices 𝒜 of Section 6 (one per class under independent row and column permutations).

### Enumeration of 𝒜, first program (`g75/frameblk/`): this produced `A3_25_7.json`

Requirements: Python 3 with `numpy` and `networkx`; `gcc -O2 -o blk3.exe blk3.c`. Run from `g75/frameblk/`.

| Step | Command | Output | Time |
|---|---|---|---|
| Frames (quotient matrices under ρ, with F mod 3 a Fano incidence matrix) | `python -I frame3.py 25 7 A7` | `frame3_25_7.json`, `frame3.log` (`expected/frame3.log`: 1372 labelled frames, 191 classes; `expected/frame3_25_7.json`) | 2 min |
| Lift every frame to 𝒜 (`blk3.exe` on each frame, full check of every solution in Python, classes) | `python -I blkrun.py 25 7` | `A3_25_7.json`, `blkrun.log` (`expected/blkrun.log`: 7417 solutions, all checked, 1416 classes, 714 up to transposition, 0 incomplete frames) | 2 min |
| Closure under transposition | `python -I tclose.py A3_25_7.json` | `tclose.log` (`expected/tclose.log`: 1416 classes, transpose missing 0, without an order-3 automorphism of the right type 0) | 1 min |

The `A3_25_7.json` written by `blkrun.py` is byte-identical to `g75/A3_25_7.json` (re-run on 2026-12-17). `frameT.py` (identifying frames up to transposition) is an optional speed-up and was not used for `A3_25_7.json`.

### Enumeration of 𝒜, second program (`g75/enum/`)

`gcc -O2 -o enum7.exe enum7.c`; `enum7.exe 25 2 0 > sol_25_p0.txt 2> err_25_p0.txt` and `enum7.exe 25 2 1 > sol_25_p1.txt 2> err_25_p1.txt` (about 2 h 20 min each); concatenate the two parts to `sol_25.txt`; `python -I canon7.py classes sol_25.txt ../A3_25_7.json` (4 min). Expected (`canon_25.log`): 1416 classes, 714 up to transposition, the same set as `A3_25_7.json`. For n = 8, 14, 20 (`enum7.exe 7`, `13`, `19`) the numbers of classes are 1, 0, 1. `A3_25_7.json` itself was produced by the first program (`frameblk/`).

### Search 1: `zj` (`g75/zj/`)

`gcc -O2 -o zj.exe zj.c`. Inputs are generated from `subs_distinct.json` (row-side problems, `mk1.py`) and from `A3_25_7.json` (joint problems, `mkj.py`); `verify45b.py` and `run_plan2.py` generate missing inputs.

| Step | Command | Expected | Time |
|---|---|---|---|
| 45 row-side problems (`subs45.txt`) | `python -I verify45b.py` | `verify45b.log`: 45 × `contradiction`, node counts as in `expected/verify45b.log` | 10 min, plus the choice of search order |
| 36 problems covering the other 38 joint classes | `python -I run_plan2.py 0 2` and `python -I run_plan2.py 1 2` | `pres_w*.log`: 36 × `TASKDONE … contradiction` (`python -I status.py`) | 1.5 CPU hours |
| Positive controls | see below | `expected/ctlj_pg8.log`, `ctlj_final.log`, `ctlj_pieces.log` | 1 h in all |

`expected/verify45b.log` and `expected/pres_w*.log` are from a complete run of these two steps on 2026-12-26 with the `zj.c` and the scripts of this folder (81 problems, all `contradiction`; `status.py`: joint classes killed 38 / 38, transpose classes killed 220 / 220, 1.178e+09 nodes). The times in these logs are elapsed times on a computer shared with other jobs (5.4 h in all for the second step).

Positive controls (`ctlj.py` prints one line per run and a summary line; append the output of each group to one log):

- `ctlj_pg8.log`: `python -I ctlj.py pg8` (the real plane PG(2,8) for the types A7, B and A1: the real K satisfies the equations and is found; 20 fake targets each give a contradiction).
- `ctlj_final.log`, planted row-side problems: `python -I ctlj.py plant1 97 0 5`, `python -I ctlj.py plant1 97 5 8`, `python -I ctlj.py plant1 0 0 3`.
- `ctlj_final.log`, planted joint problems: `python -I ctlj.py plantj 410 0 5`, `python -I ctlj.py plantj 171 0 4`, `python -I ctlj.py plantj 123 0 3`.
- `ctlj_final.log`, decomposition against no decomposition: `python -I ctlj.py decomp 410 0 4`, `python -I ctlj.py decomp 410 4 8`, `python -I ctlj.py decomp 123 0 6`, `python -I ctlj.py decomp 290 0 6`.
- `ctlj_pieces.log`, splitting into pieces (arguments: kind, index, pieces, ZJ_FIRST, ZJ_TIE, ZJ_ORDER, first seed, last seed + 1): `python -I ctlj.py pieces joint 410 22 1 6 1 0 6`, `python -I ctlj.py pieces single 97 7 0 11 0 0 4`, `python -I ctlj.py pieces joint 123 8 0 0 3 0 4`.

**Sample re-run (1 minute):** `python -I mk1.py 2 in1/sub2.in` and `ZJ_TIE=0 ZJ_ORDER=3 zj.exe in1/sub2.in 1 0` print `RESULT sub2 contradiction 0 nodes 237545 …`; `python -I mkj.py 190 0 inj/A190_r0.in` and `ZJ_FIRST=1 ZJ_TIE=2 ZJ_ORDER=0 zj.exe inj/A190_r0.in 1 0` print `RESULT A190_r0 contradiction 0 nodes 67268 …`.

### Search 2: CP-SAT (`g75/cpsat/`)

Requirements: `ortools` (tested with 9.15), `networkx`, `psutil`. Run from `g75/cpsat/`.

| Step | Command | Expected | Time |
|---|---|---|---|
| Joint problems from 𝒜 | `python extract.py`, `python extractj.py`, `python dedupj.py` | `extract.json` (transpose partners; `expected/extract.log`: 134 row-side problems, 714 transpose classes), `joint_raw.json`, `jclasses_v.json` (86 classes; `expected/dedupj.log`) | 10 min |
| All 86 classes | `python cube_run.py w0 all` (and `python cube_run.py w1 all` in parallel) | `done/cls<c>.txt` with `RESULT cls<c> INFEASIBLE …` for all 86 classes | about 45 CPU hours |
| Positive controls | `python pgj.py` (PG(2,8)); for each class c in 33, 69, 24, 4, 18 and each P in `plant:0`, `fake:0`, `plant:1`, `fake:1`: `PLANT=P python cube.py 60 4 c` (a planted solution must be `FOUND` and `verified=True`; the target with one unit moved must be `INFEASIBLE`) | `expected/pgj.log`; `expected/cube_ctl.log` (the `control` and `RESULT` lines) | 5 min |

**Sample re-run (5 minutes):** `python cube_run.py w0 one 0 1` writes `done/cls0.txt` and `done/cls1.txt` with `INFEASIBLE` (compare `expected/done/`).

`expected/done/` has the result files of 70 classes; the other 16 classes were run with the same model by `cube.py` and `hyb.py` directly (`expected/cube_w*.log`, `expected/hyb_w1.log`, `expected/prod_cls70.log`).

## Portability

The programs set themselves to the lowest priority: on Windows with `SetPriorityClass` (C, `#ifdef _WIN32`) or `ctypes.windll` / `psutil` (Python), elsewhere with `nice(19)`. The C programs need only the C standard library (and `unistd.h` outside Windows); they were built here with MinGW-w64 gcc (`gcc -O2`), and their non-Windows branch was compiled with a non-Windows gcc toolchain (syntax check only; not run on Linux). Keep the output names `k3x5.exe`, `zj.exe`, `blk3.exe` on every system (also on Linux), since the Python drivers call the programs by these names; on Linux run them as `./zj.exe`. Commands with `VAR=value program` set an environment variable (in `cmd.exe`: `set VAR=value` first).
