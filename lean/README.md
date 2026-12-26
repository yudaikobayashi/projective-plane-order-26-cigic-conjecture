# Lean 4 formalization

Lean 4 v4.37.0-rc1 with Mathlib v4.37.0-rc1. No `sorry`, no `native_decide`, no new `axiom`; `#print axioms` gives only `propext`, `Classical.choice`, `Quot.sound` for every result below (`Axioms.lean`).

`Collineation pl` is the full collineation group `G` of a projective plane `pl : ProjectivePlane P L 26`.

## Hypotheses

Cigić's results (V. Cigić, Publ. Inst. Math. (Beograd) 40(54) (1986), 153–159) are not formalized. They are the fields of one hypothesis `hC : Cigic pl` (`Order26/Cigic.lean`), stated as the paper uses them:

| Field | Statement |
|---|---|
| `primes` | every prime divisor of \|G\| is 3, 5, 13 or 23 (this contains Hughes' theorem that \|G\| is odd) |
| `order23` | a collineation of order 23 fixes a subplane of order 3 pointwise |
| `order13` | a collineation of order 13 is an elation or a semi-elation (`IsElation`, `IsSemiElation`) |
| `order5` | a collineation of order 5 is a semi-homology with k = 2, 12 or 22 (`IsSemiHomology c a k`: c ∉ a, a fixed, the fixed points are c and exactly k points of a) |
| `order3` | a collineation of order 3 is an antiflag element or a Fano element (`IsAntiflag`, `IsFano`) |

The Feit–Thompson theorem is not used: the proof of Theorem 1.4 here avoids solvability, Hall subgroups and Fitting subgroups (see below). Nothing else is assumed for the results up to Theorem 1.4.

Theorem 1.5 is computer-assisted. Its Lean statement has two more hypotheses, each a `Prop` saying that a finite system has no solution (`Order26/Theorem15.lean`); they are the results of the computer searches of the paper and are not proved in Lean:

| Hypothesis | Statement | Paper |
|---|---|---|
| `Computation81` | `∀ x : S81.Data, ¬ S81.System x`: the system of Section 5 (orbit equations `S81.OrbitEqs`, the N-matrix equations `S81.NEqs`, a Φ-lift `S81.Lift`) has no solution | Computations 1–3 |
| `Computation75` | `∀ x : G75.Data, ¬ G75.Joint G75.alpha0 x`: the joint problem of Section 6 has no solution, for any matrix 𝒜 satisfying `G75.MatrixConds` | Searches 1 and 2 |

What these hypotheses do and do not contain:

* `S81.NEqs` consists of the equations that `z3sym.py` imposes (compared with the code by hand). `Computation81` is stated for all data, not only for the 3640 canonical candidates and one N-matrix per class. The passage from the computation to this statement uses the invariance under renumbering of the orbits (`Moves81.system_perm_iff`), that a Φ-lift exists for all N-matrices of a class or for none (`Moves81.hasLift_app_iff`), and the phase and conjugation normalisations of `k3x5` (`Moves81.isLift_phase_iff`, `isLift_conj_iff`); these are proved in Lean.
* `G75.MatrixConds` is the list of conditions used by both enumerations of 𝒜. `Computation75` is stated for the automorphism α₀ of the programs; any other fixed-point-free α of order 3 is reduced to α₀ in Lean (`G75.joint_alpha0`). The symmetries of Lemma 6.3 used by the searches are proved (`Order26/Moves75.lean`), and so is the passage from the 1416 matrices to 86 input classes (`computation75_of_classes`, `Order26/Classes75.lean`).
* Not formalized: the searches themselves, and that the programs compute their canonical forms and class representatives correctly; that there are exactly 48 maps in Lemma 6.3 (ii).

## Results

| Paper | Lean | Hypotheses | File |
|---|---|---|---|
| Theorem 1.1 (no elation group of order n/2 with common centre and axis, n ≡ 2 mod 4, n > 2) | `Order26.ProjectivePlane.no_half_elation_group` | none | `Order26/Elation.lean` |
| Corollary 1.2 (no elation of order 13) | `Order26.corollary_1_2` | none | `Order26/Cigic.lean` |
| Corollary 1.3 (G is a {3, 5, 13}-group) | `Order26.corollary_1_3` | `hC` (`primes`, `order23`) | `Order26/Cigic.lean` |
| Theorem 3.1 (1) | `Order26.theorem_3_1_1_five`, `Order26.theorem_3_1_1_thirteen` | `hC` | `Order26/Types.lean` |
| Theorem 3.1 (2), (3) | `Order26.theorem_3_1_2`, `Order26.theorem_3_1_3` | `hC` | `Order26/Types.lean` |
| Theorem 3.1 (4) | `Order26.theorem_3_1_4` | none (ρ antiflag of order 3, τ a semi-homology) | `Order26/Types.lean` |
| Theorem 3.2 (C_G(σ) = ⟨σ⟩, 13² ∤ \|G\|) | `Order26.centralizer_eq_zpowers`, `Order26.not_sq_dvd_card`, `Order26.corollary_26` | `Order26.odd_card hC`, `Order26.semiElationCondition hC` | `Order26/Centralizer.lean` |
| Theorem 3.3 (1) (Z₅²: all elements ≠ 1 fix the same three points) | `Order26.theorem_3_3_1` | `hC` | `Order26/Five.lean` |
| Theorem 3.3 (2) (g of order 25: g⁵ has k = 2) | `Order26.theorem_3_3_2`, `Order26.card_fixedPts_pow_five` | `hC` for the second | `Order26/Five.lean` |
| Theorem 3.3 (3) (5³ ∤ \|G\|) | `Order26.theorem_3_3_3` | `hC` | `Order26/Five.lean` |
| Theorem 3.4 (1), first part, and (2) with t = 4 | `Order26.not_nine_dvd_of_fano` (9 ∤ \|V\| if all elements of order 3 of V are Fano elements) | none | `Order26/Three.lean` |
| Theorem 3.4 (3) (3⁵ ∤ \|G\|) | `Order26.theorem_3_4_3` | `hC` | `Order26/Three.lean` |
| Theorem 1.4 | `Order26.theorem_1_4`, `Order26.theorem_1_4_card` | `hC` | `Order26/Order.lean` |
| Theorem 1.5 | `Order26.theorem_1_5_81` | `hC`, `Computation81`, `Computation75` | `Order26/Eqs81.lean` |
| Equation (4.1) | `ProjectivePlane.orbit_equation` | none | `Order26/OrbitEq.lean` |
| Lemma 5.1 | `s81_frame`, `card_fano`, `card_omega`, `omega_orbit`, `regular_points`, `card_lambda`, `a0_mod3` and others | `hC` | `Order26/Reduce.lean`, `Lemma51.lean`, `Phi81.lean`, `Dual81.lean` |
| Section 5.1, orbit equations of S | `orbit_eqs`, `a0_two_or_five` | `hC` | `Order26/Orbit81.lean` |
| Lemma 5.2 (the equations of the N-matrix) | `reduction81R'''_holds` | `hC` | `Order26/Struct81.lean`, `Class81.lean`, `Split81.lean`, `Eq81.lean`, `Lemma52.lean`, `Eqs81.lean` |
| Lemma 5.3 (unitary condition), Lemma 5.4 (block-circulant) | `Unitary.lemma_5_3`, `Circulant.lemma_5_4` | none | `Order26/Unitary.lean`, `Circulant.lean` |
| Lemma 6.1 (types, vertices, counts, representatives) | `vertices`, `lemma_6_1_counts`, `reduction75''_holds` | `hC` | `Order26/Theorem15.lean`, `Lemma61.lean`, `Count61.lean`, `Transversal.lean`, `Rep75.lean` |
| Lemma 6.2 (group ring condition) | `GroupRing.lemma_6_2_row`, `GroupRing.lemma_6_2_col`, `G75.joint_of_full` | none | `Order26/GroupRing.lean`, `Geom75.lean`, `G75.lean` |
| Lemma 6.3 (symmetries) | `G75.trc_translate`, `G75.joint_map`, `G75.joint_beta`, `G75.joint_permRow` and others | none | `Order26/G75.lean`, `Moves75.lean` |

`theorem_1_5_81` states: \|G\| = 3ᵃ with a ≤ 3, or \|G\| ∈ {5, 25, 13}, or G is cyclic of order 15, or G is non-abelian of order 39, or G is non-abelian of order 75 and no element of order 3 is of type A7 (`IsTypeA7`). The parts are also available separately (`theorem_1_5_1`, `theorem_1_5_2` in `Order26/Theorem15.lean`, from reduction hypotheses that are proved later in `Rep75.lean` and `Eqs81.lean`).

`theorem_1_4` states: G is a 3-group of order at most 81, or \|G\| ∈ {5, 25, 13}, or G is cyclic of order 15, or G is non-abelian of order 39 or 75. `theorem_1_4_card` states \|G\| ∈ {1, 3, 5, 9, 13, 15, 25, 27, 39, 75, 81}. The isomorphism types of the paper (Z₁₃ ⋊ Z₃, Z₅² ⋊ Z₃) follow from these by the standard classification of groups of order 39 and 75, which is not formalized. The second part of Theorem 3.4 (1) (no element of order 81) and Theorem 3.4 (2) for t ∉ {0, 3, 4} are not stated separately; they are not needed.

## Proof of Theorem 1.4 in Lean

It differs from the paper's proof in the case analysis, not in the geometric inputs.

* `card_form`: \|G\| = 3ᵃ 5ᵇ 13ᶜ with a ≤ 4, b ≤ 2, c ≤ 1 (Corollary 1.3, Theorems 3.2, 3.3 (3), 3.4 (3)).
* `case_13` (c = 1): by Sylow's theorem and \|N_G(⟨σ⟩)\| ∣ 39, \|G\| ∈ {13, 39, 351, 1053}; order 39 is non-abelian since C_G(σ) = ⟨σ⟩. `no_351_1053` excludes 351 and 1053: a normal 3-subgroup R ≠ 1 exists (the Sylow 3-subgroup if it is normal, otherwise `exists_normal_of_card_sylow`, a class-formula argument), and `no_normal_three` rules it out (σ acts on R without non-trivial fixed points, so \|R\| = 27; Burnside's lemma and counting modulo 13 make all elements ≠ 1 of R antiflag elements; a central one and its σ-conjugate force σ to fix an antiflag).
* `case_35` (3, 5 ∣ \|G\|, 13 ∤ \|G\|): the number of Sylow 5-subgroups is 1 or 81. For 81, Burnside's normal p-complement theorem (Mathlib's `MonoidHom.ker_transferSylow_isComplement'`) gives a normal subgroup of order 81, excluded by `no_normal_81` (Burnside's lemma, counting modulo 5 and modulo 2). For 1, `case_15` (\|M\| = 5: \|G\| = 15, cyclic) or `case_75` (\|M\| = 25: \|G\| = 75, non-abelian).

## Files

`Order26/Basic.lean`, `Elation.lean`, `Flag.lean` and `Centralizer.lean` are copied from the companion repository [projective-planes-order-2p-collineations](https://github.com/yudaikobayashi/projective-planes-order-2p-collineations) (`lean/Order2p/`), with the namespace renamed. In `Centralizer.lean`, Hughes' condition (H2) is replaced by `SemiElationCondition pl p` (every element of order p is a semi-elation), which here follows from `hC` and Corollary 1.2 (`Order26.semiElationCondition`); the assumption p ≡ 5 (mod 8), used there only for (H2), is dropped (`card_normalizer_dvd` keeps p ≡ 1 (mod 4)).

`Order26/Subplane/` is copied from the companion repository [projective-planes-subplane-fixing-collineations](https://github.com/yudaikobayashi/projective-planes-subplane-fixing-collineations) (`lean/Plane26/`), unchanged except for the imports (its namespace `Plane26` is kept). `Plane26.Family.no_collineation` (no collineation of order 23 fixing a subplane of order 3 in a plane of order 26) is used for Corollary 1.3.

`Order26/Tools.lean`, `Cigic.lean`, `Types.lean`, `Count.lean`, `Five.lean`, `Three.lean` and `Order.lean` are new (Theorem 1.4).

Theorem 1.5: `Order26/S81.lean` and `G75.lean` define the finite systems; `Theorem15.lean` has the two computation hypotheses and the first form of the theorem; the other files (`OrbitEq`, `GroupRing`, `Unitary`, `Circulant`, `Geom75`, `Derive75`, `Reduce`, `Moves81`, `Moves75`, `Lemma61`, `Count61`, `Lemma51`, `Transversal`, `Rep75`, `Phi81`, `Dual81`, `Red81`, `Orbit81`, `Struct81`, `Class81`, `Split81`, `Eq81`, `Lemma52`, `Eqs81`, `Classes75`) prove the reductions of Sections 5 and 6. In Section 5 the subgroup Φ of the paper is taken as the commutator subgroup [S, S] (order 9); that it is the Frattini subgroup is not needed and not formalized.

`Axioms.lean` prints the axioms of every result (`lake env lean Axioms.lean`).

Build: `lake build` (downloads Mathlib on first use).
