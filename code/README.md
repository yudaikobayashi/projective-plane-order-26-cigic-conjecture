# Code

The results of the paper are proved by hand. `arith_check.py` re-computes the small arithmetic used in the proofs of Section 3:

- Section 2 of the output (`== 2a` to `== 2f`): orbit counts used in Theorems 3.3 and 3.4 and in the proof of Theorem 1.4 (Z25: k = 2 only; Z9 / Z81 divisibility; Z3² with t ∈ {0, 3} by Burnside's lemma; Z5² with m ≥ 7 has no solution; Z3⁴ with a hyperplane of antiflag elements gives 7/3 orbits on L).
- Section 1 (`== 1a` to `== 1c`) and `== 2g`: background checks not used in the paper (a norm criterion for Hughes' conditions with a positive control in PG(2, q) for q = 2, 3, 5, 7, 11, and Hughes' condition for n = 26).

Run: `python -I arith_check.py > out.log` (about 10 seconds; Python 3 with `sympy` and `numpy`). Expected output: `expected/arith_check.log` (reproduced identically on 2026-12-14).

Source licence: MIT (`LICENSE` in this directory).
