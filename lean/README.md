# Lean 4 formalization

Lean 4 v4.37.0-rc1 with Mathlib v4.37.0-rc1. No `sorry`, no `native_decide`; `#print axioms` gives only `propext`, `Classical.choice`, `Quot.sound` for every result below.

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

The Feit–Thompson theorem is not used: the proof of Theorem 1.4 here avoids solvability, Hall subgroups and Fitting subgroups (see below). Nothing else is assumed.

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

`theorem_1_4` states: G is a 3-group of order at most 81, or \|G\| ∈ {5, 25, 13}, or G is cyclic of order 15, or G is non-abelian of order 39 or 75. `theorem_1_4_card` states \|G\| ∈ {1, 3, 5, 9, 13, 15, 25, 27, 39, 75, 81}. The isomorphism types of the paper (Z₁₃ ⋊ Z₃, Z₅² ⋊ Z₃) follow from these by the standard classification of groups of order 39 and 75, which is not formalized. The second part of Theorem 3.4 (1) (no element of order 81) and Theorem 3.4 (2) for t ∉ {0, 3, 4} are not stated separately; they are not needed.

## Proof of Theorem 1.4 in Lean

It differs from the paper's proof in the case analysis, not in the geometric inputs.

* `card_form`: \|G\| = 3ᵃ 5ᵇ 13ᶜ with a ≤ 4, b ≤ 2, c ≤ 1 (Corollary 1.3, Theorems 3.2, 3.3 (3), 3.4 (3)).
* `case_13` (c = 1): by Sylow's theorem and \|N_G(⟨σ⟩)\| ∣ 39, \|G\| ∈ {13, 39, 351, 1053}; order 39 is non-abelian since C_G(σ) = ⟨σ⟩. `no_351_1053` excludes 351 and 1053: a normal 3-subgroup R ≠ 1 exists (the Sylow 3-subgroup if it is normal, otherwise `exists_normal_of_card_sylow`, a class-formula argument), and `no_normal_three` rules it out (σ acts on R without non-trivial fixed points, so \|R\| = 27; Burnside's lemma and counting modulo 13 make all elements ≠ 1 of R antiflag elements; a central one and its σ-conjugate force σ to fix an antiflag).
* `case_35` (3, 5 ∣ \|G\|, 13 ∤ \|G\|): the number of Sylow 5-subgroups is 1 or 81. For 81, Burnside's normal p-complement theorem (Mathlib's `MonoidHom.ker_transferSylow_isComplement'`) gives a normal subgroup of order 81, excluded by `no_normal_81` (Burnside's lemma, counting modulo 5 and modulo 2). For 1, `case_15` (\|M\| = 5: \|G\| = 15, cyclic) or `case_75` (\|M\| = 25: \|G\| = 75, non-abelian).

## Files

`Order26/Basic.lean`, `Elation.lean`, `Flag.lean` and `Centralizer.lean` are copied from the companion repository [projective-planes-order-2p-collineations](https://github.com/yudaikobayashi/projective-planes-order-2p-collineations) (`lean/Order2p/`), with the namespace renamed. In `Centralizer.lean`, Hughes' condition (H2) is replaced by `SemiElationCondition pl p` (every element of order p is a semi-elation), which here follows from `hC` and Corollary 1.2 (`Order26.semiElationCondition`); the assumption p ≡ 5 (mod 8), used there only for (H2), is dropped (`card_normalizer_dvd` keeps p ≡ 1 (mod 4)).

`Order26/Subplane/` is copied from the companion repository [projective-planes-subplane-fixing-collineations](https://github.com/yudaikobayashi/projective-planes-subplane-fixing-collineations) (`lean/Plane26/`), unchanged except for the imports (its namespace `Plane26` is kept). `Plane26.Family.no_collineation` (no collineation of order 23 fixing a subplane of order 3 in a plane of order 26) is used for Corollary 1.3.

`Order26/Tools.lean`, `Cigic.lean`, `Types.lean`, `Count.lean`, `Five.lean`, `Three.lean` and `Order.lean` are new.

Build: `lake build` (downloads Mathlib on first use).
