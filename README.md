# Cigić conjecture for the projective plane of order 26: no collineation of order 23, no elation of order 13, and the possible orders of the collineation group

**Main theorem (Corollary 1.3, Cigić's conjecture).** The full collineation group of a projective plane of order 26 is a {3, 5, 13}-group. In words: a projective plane of order 26, if it exists, has no collineation of order 23, and every prime dividing the order of its collineation group is 3, 5 or 13.

Why it matters: the existence of a projective plane of order 26 is open. In 1986 V. Cigić showed that the collineation group is a {3, 5, 13, 23}-group and conjectured that 23 does not occur; we found no later work on it in the literature we searched. We prove the conjecture, remove the elation of order 13, and show (Theorem 1.4) that the order of the collineation group is one of 11 numbers: 1, 3, 5, 9, 13, 15, 25, 27, 39, 75, 81. With computer assistance (Theorem 1.5) we remove 81 and one of the three possible actions for 75, leaving 10 numbers: 1, 3, 5, 9, 13, 15, 25, 27, 39, 75.

> **Status.** **Not peer reviewed.** The proofs of Corollary 1.3 and Theorem 1.4 are by hand (in the paper) and were re-derived and checked separately. The two ingredients from the companion repositories have their own status statements; the absence of collineations of order 23 was also confirmed by computer and by a Lean 4 formalization of its proof. Corollary 1.3 and Theorem 1.4 are formalized in Lean 4 in [`lean/`](lean/), with Cigić's 1986 results as explicit hypotheses (standard axioms only, no `sorry`).
> **Theorem 1.5 is computer-assisted.** The reductions to finite searches are proved by hand in the paper (Sections 5 and 6); the searches are exhaustive and found no solution in any case. Part (2) (order 75) was settled by two independently written programs (a dedicated search and a CP-SAT model), on an input list that was enumerated twice independently with identical results. Part (1) (order 81) was settled over all 3640 candidates by one program; an independently written program reproduced its results on a sample, and the earlier steps were re-implemented on samples; the list of 3640 candidates was enumerated twice independently with identical results. The order-81 run is complete: all 3640 candidates give a contradiction (239 have no N-matrix; the other 3401 give 103774 N-matrices in 68104 classes, none with a Φ-lift).
> The deduction of Theorem 1.5 from the two computations is formalized in Lean 4 (`Order26.theorem_1_5_81`, standard axioms only, no `sorry`): the hypotheses are Cigić's results and two statements `Computation81`, `Computation75` saying that the finite systems of Sections 5 and 6 have no solution. The searches themselves and the correctness of the programs are not formalized.
> We did not find a proof of Cigić's conjecture or a statement of Theorems 1.4 or 1.5 in the literature we searched (zbMATH and the web, December 2026). Corollary 1.2 is a consequence of older results (see Theorem 1.1 below).
> Most derivations were made by AI (Claude, Anthropic) under the author's direction. The results do not decide whether a projective plane of order 26 exists.

## Terms

- A **projective plane of order n** has n² + n + 1 points and as many lines; every line has n + 1 points, every point is on n + 1 lines, two points span one line and two lines meet in one point.
- A **collineation** is a permutation of the points that maps lines to lines; the collineations form the **collineation group** G.
- An **elation** with **centre** P and **axis** L (P on L) is a collineation that fixes every point of L and every line through P.
- A **semi-elation** (our name) is a collineation whose fixed structure is a single flag: it fixes exactly one point P and one line L, and P is on L.
- A **Fano element** is a collineation of order 3 that fixes a subplane of order 2 (a Fano plane) pointwise; an **antiflag element** fixes exactly one point P and one line L with P not on L.

## Results

Numbers as in the paper ([`paper/main.pdf`](paper/main.pdf)).

- **Theorem 1.1** (from [projective-planes-order-2p-collineations](https://github.com/yudaikobayashi/projective-planes-order-2p-collineations), Theorem 1.1). If n ≡ 2 (mod 4), n > 2, a projective plane of order n has no group of elations of order n/2 with a common centre and axis. The paper includes a one-paragraph sketch (a Hadamard matrix of order n would arise). It is the case n ≡ 2 (mod 4) of the count that Suetake (1999, 2001) made for n ≡ 0 (mod 4), where a Hadamard design arises. The result also follows from a theorem of Mann (1944) on Latin squares of side 4t + 2 with a subsquare of side 2t + 1, by the argument that Hughes (1957, *Illinois J. Math.*, §4) gives for n = 10.
- **Corollary 1.2.** A projective plane of order 26 has no elation of order 13.
- **Corollary 1.3 (Cigić's conjecture).** The collineation group of a projective plane of order 26 is a {3, 5, 13}-group. Proof: Cigić (1986) showed that G is a {3, 5, 13, 23}-group and that a collineation of order 23 fixes a subplane of order 3; there is no such collineation by [projective-planes-subplane-fixing-collineations](https://github.com/yudaikobayashi/projective-planes-subplane-fixing-collineations), Theorem 1.1 with m = 3.
- **Theorem 1.4.** |G| ∈ {1, 3, 5, 9, 13, 15, 25, 27, 39, 75, 81}. More precisely, G is a 3-group of order at most 81, or G ≅ Z5, Z25, Z5², Z13, Z15, Z13 ⋊ Z3 (non-abelian) or Z5² ⋊ Z3.
- **Theorem 1.5** (computer-assisted). (1) A projective plane of order 26 has no collineation group of order 81. (2) A collineation group of order 75 is Z5² ⋊ Z3, and its elements of order 3 are of type B or A1 (see below), not A7. Consequently |G| ∈ {1, 3, 5, 9, 13, 15, 25, 27, 39, 75}: G is a 3-group of order at most 27, or Z5, Z25, Z5², Z13, Z15, Z13 ⋊ Z3, or Z5² ⋊ Z3 of type B or A1.
- **Theorems 3.1–3.4** (lemmas on the group, each with its own number): which elements of prime order can commute (3.1); 13² does not divide |G| and C_G(σ) = ⟨σ⟩ for σ of order 13 (3.2; also a case of a general theorem for planes of order 2p); subgroups Z5², elements of order 25, Sylow 5-subgroups of order ≤ 25 (3.3); elements of order 9 and 81, subgroups Z3², Sylow 3-subgroups of order ≤ 81 (3.4).

**Types for order 75.** The subgroup Z5² fixes a triangle T. An element ρ of order 3 either fixes the three vertices of T (type B, a Fano element), or permutes them and is an antiflag element (type A1) or a Fano element (type A7).

**Remaining types** (what is not excluded): order 13, a semi-elation; order 5, a collineation fixing an antiflag (P, L) and 2, 12 or 22 points of L; order 3, an antiflag element or a Fano element. We do not know whether any of them, or any of the groups in Theorem 1.5 other than the trivial group, occurs.

**Other orders** ([`notes/s_type.md`](notes/s_type.md)). The group of order 81 of Theorem 1.5(1) is an instance of a configuration that makes sense in every order n: a collineation group S of order 3(n + 1) that fixes an antiflag (P, L), is transitive on L, and whose point stabilisers on L are generated by Fano elements (*S-type*). By hand, an S-type group forces n ≡ 2 (mod 6) and restricts the isomorphism type of S. Together with Theorem 1.5(1) (n = 26) and Theorem Z of [projective-plane-order-20-solvable-collineation-group](https://github.com/yudaikobayashi/projective-plane-order-20-solvable-collineation-group) (n = 20), both computer-assisted: **for n ≤ 50, a projective plane of order n with a collineation group of S-type exists only for n = 8.**

**Dependencies.** Cigić (1986) for the list of types of elements of prime order; Hughes (1957) for |G| odd; Feit–Thompson (1963) for solvability; the two companion repositories above; for Theorem 1.5 also OR-Tools CP-SAT (one of the two searches for order 75). Hughes' theorem is Theorem 3.2 with its Corollary (pp. 548–549) of the *Illinois J. Math.* paper; it is announced in the "Added in proof" of the *Trans. Amer. Math. Soc.* paper (p. 294). We read both.

## Contents

- Paper: [`paper/main.pdf`](paper/main.pdf) (source `paper/main.tex`).
- Code: [`code/arith_check.py`](code/arith_check.py), re-computing the small arithmetic used in the proofs (orbit counts, Burnside's lemma); expected output `code/expected/arith_check.log`.
- Code for Theorem 1.5: [`code/s81/`](code/s81/) (order 81) and [`code/g75/`](code/g75/) (order 75), with logs of the full runs. See [`code/README.md`](code/README.md).
- Note: [`notes/s_type.md`](notes/s_type.md), the configuration of the group of order 81 in other orders (Proposition S and the corollary for n ≤ 50).
- Lean: [`lean/`](lean/), Corollary 1.3, Theorem 1.4, and Theorem 1.5 from the two computations as hypotheses (see [`lean/README.md`](lean/README.md)).

## Reproduction

```
cd code
python -I arith_check.py > out.log    # about 10 s; Python 3 with sympy, numpy
```

Compare with `code/expected/arith_check.log` (reproduced identically on 2026-12-14). Paper: `make -C paper` (latexmk, about 10 s).

Theorem 1.5: a sample that runs in about an hour, and the commands for the full runs (order 81: about 1450 hours of elapsed process time on a shared computer, less in CPU time; order 75: about 1.5 CPU hours with the dedicated search, about 45 CPU hours with CP-SAT), are in [`code/README.md`](code/README.md).

## Related repositories

- [projective-planes-subplane-fixing-collineations](https://github.com/yudaikobayashi/projective-planes-subplane-fixing-collineations): no collineation of prime order n − m fixing a subplane of order m when n = (m+2)² + 1 (includes n = 26, order 23), with a Lean 4 formalization.
- [projective-planes-order-2p-collineations](https://github.com/yudaikobayashi/projective-planes-order-2p-collineations): no elation of order p in a projective plane of order 2p (Hadamard matrix argument), and the centraliser of a collineation of order p.
- [projective-plane-order-20-solvable-collineation-group](https://github.com/yudaikobayashi/projective-plane-order-20-solvable-collineation-group): collineation groups of a projective plane of order 20; its Theorem Z (no group Z₃ × F₂₁) is used in [`notes/s_type.md`](notes/s_type.md).

## How to cite

```bibtex
@misc{Kobayashi2026cigic,
  author       = {Yudai Kobayashi},
  title        = {Cigi{\'c}'s conjecture and the collineation group of a projective plane of order 26},
  year         = {2026},
  howpublished = {\url{https://github.com/yudaikobayashi/projective-plane-order-26-cigic-conjecture}},
  note         = {Not peer reviewed}
}
```

Machine-readable: [`CITATION.cff`](CITATION.cff).

## Licence

Paper and text: CC BY 4.0 (attribution required). Code and Lean: MIT. See [`LICENSE`](LICENSE) and [`code/LICENSE`](code/LICENSE).

## References

- V. Cigić, A study of the full collineation group of the projective plane of order 26, *Publ. Inst. Math. (Beograd) (N.S.)* 40(54) (1986), 153–159.
- D. R. Hughes, Generalized incidence matrices over group algebras, *Illinois J. Math.* 1 (1957), 545–551; Collineations and generalized incidence matrices, *Trans. Amer. Math. Soc.* 86 (1957), 284–296.
- H. B. Mann, On orthogonal Latin squares, *Bull. Amer. Math. Soc.* 50 (1944), 249–257.
- W. Feit and J. G. Thompson, Solvability of groups of odd order, *Pacific J. Math.* 13 (1963), 775–1029.
- R. H. Bruck and H. J. Ryser, The nonexistence of certain finite projective planes, *Canad. J. Math.* 1 (1949), 88–93.
- L. Perron and V. Furnon, OR-Tools, Google, https://developers.google.com/optimization/.
- C. Suetake, Projective planes and Hadamard designs, *RIMS Kôkyûroku* 1109 (1999), 90–100; *J. Combin. Theory Ser. A* 93 (2001), 93–111 (only the opening part of the 1999 version read).
