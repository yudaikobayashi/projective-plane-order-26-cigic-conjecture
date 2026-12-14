import Order26.Tools
import Order26.Subplane.Family

/-!
# Cigić's list of types; Corollaries 1.2 and 1.3

The types of collineations used by Cigić (1986), as described in the paper:

* `IsElation`: an elation (all points of a line `a` and all lines through a point `c ∈ a` fixed);
* `IsSemiElation`: the fixed points and fixed lines are a single flag `(c, a)`, `c ∈ a`;
* `IsSemiHomology c a k`: `c ∉ a`, `a` is fixed, and the fixed points are `c` and exactly `k`
  points of `a`;
* `IsAntiflag`: the fixed points and fixed lines are a single antiflag `(c, a)`, `c ∉ a`;
* `IsFano`: the fixed points are the points of a subplane of order `2`.

`Cigic pl` collects Cigić's results for a plane of order `26` (they are **not** proved here):
every prime divisor of `|G|` is `3`, `5`, `13` or `23`, and the elements of these prime orders are
of the listed types. From it:

* `corollary_1_2`: no elation of order `13` (Theorem 1.1 of the companion repository, copied in
  `Order26.Elation`);
* `corollary_1_3`: `G` is a `{3, 5, 13}`-group (via `Plane26.Family.no_collineation`, copied in
  `Order26.Subplane`).
-/

open Finset
open scoped Classical

namespace Order26

variable {P L : Type*} [Fintype P] [Fintype L] {n : ℕ}

/-- `S` and `T`, with the induced incidence, form a projective plane of order `m`. -/
def IsSubplane (pl : ProjectivePlane P L n) (S : Finset P) (T : Finset L) (m : ℕ) : Prop :=
  ∃ sub : ProjectivePlane {x // x ∈ S} {ℓ // ℓ ∈ T} m, ∀ x ℓ, sub.inc x ℓ ↔ pl.inc x.1 ℓ.1

variable {pl : ProjectivePlane P L n}

section subplane

variable {S : Finset P} {T : Finset L} {m : ℕ}

lemma IsSubplane.card_S (hS : IsSubplane pl S T m) : S.card = m ^ 2 + m + 1 := by
  obtain ⟨sub, -⟩ := hS
  have := sub.card_points
  rwa [Fintype.card_coe] at this

lemma IsSubplane.card_on (hS : IsSubplane pl S T m) {ℓ : L} (hℓ : ℓ ∈ T) :
    (S.filter fun x => pl.inc x ℓ).card = m + 1 := by
  obtain ⟨sub, hinc⟩ := hS
  calc (S.filter fun x => pl.inc x ℓ).card
      = ((univ.filter fun x : {x // x ∈ S} => sub.inc x ⟨ℓ, hℓ⟩).map
          (Function.Embedding.subtype _)).card := by
        congr 1
        ext x
        simp only [mem_filter, mem_map, mem_univ, true_and, Function.Embedding.coe_subtype, hinc]
        constructor
        · rintro ⟨hx, hi⟩; exact ⟨⟨x, hx⟩, hi, rfl⟩
        · rintro ⟨y, hy, rfl⟩; exact ⟨y.2, hy⟩
    _ = m + 1 := by rw [card_map]; exact sub.card_on_line _

/-- The line through two points of the subplane is a line of the subplane. -/
lemma IsSubplane.mem_T (hS : IsSubplane pl S T m) {x y : P} (hx : x ∈ S) (hy : y ∈ S)
    (hxy : x ≠ y) {g : L} (hxg : pl.inc x g) (hyg : pl.inc y g) : g ∈ T := by
  obtain ⟨sub, hinc⟩ := hS
  obtain ⟨ℓ, ⟨h1, h2⟩, -⟩ := sub.line_through ⟨x, hx⟩ ⟨y, hy⟩ (fun h => hxy (congrArg Subtype.val h))
  rw [hinc] at h1 h2
  obtain ⟨g', -, hu⟩ := pl.line_through x y hxy
  rw [(hu g ⟨hxg, hyg⟩).trans (hu ℓ.1 ⟨h1, h2⟩).symm]
  exact ℓ.2

/-- Any line carries at most `m + 1` points of the subplane. -/
lemma IsSubplane.card_on_le (hS : IsSubplane pl S T m) (g : L) :
    (S.filter fun x => pl.inc x g).card ≤ m + 1 := by
  by_cases h : 1 < (S.filter fun x => pl.inc x g).card
  · obtain ⟨x, hx, y, hy, hxy⟩ := Finset.one_lt_card.mp h
    simp only [mem_filter] at hx hy
    rw [hS.card_on (hS.mem_T hx.1 hy.1 hxy hx.2 hy.2)]
  · omega

end subplane

namespace Collineation

/-- An elation: a collineation fixing every point of a line `a` and every line through a point
`c` of `a` (the identity included). -/
def IsElation (σ : Collineation pl) : Prop :=
  ∃ (c : P) (a : L), pl.inc c a ∧ σ ∈ pl.elations c a

/-- A semi-elation: the fixed points and fixed lines form a single flag. -/
def IsSemiElation (σ : Collineation pl) : Prop :=
  ∃ (c : P) (a : L), pl.inc c a ∧ σ.fixedPts = {c} ∧ σ.fixedLines = {a}

/-- A semi-homology with centre `c`, axis `a` (`c ∉ a`) and `k` fixed points on `a`: the fixed
points are `c` and exactly `k` points of `a`, and `a` is fixed. -/
def IsSemiHomology (σ : Collineation pl) (c : P) (a : L) (k : ℕ) : Prop :=
  ¬ pl.inc c a ∧ σ.toL a = a ∧
    σ.fixedPts = insert c (σ.fixedPts.filter fun x => pl.inc x a) ∧
    (σ.fixedPts.filter fun x => pl.inc x a).card = k

/-- An antiflag element: the fixed points and fixed lines form a single antiflag. -/
def IsAntiflag (σ : Collineation pl) : Prop :=
  ∃ (c : P) (a : L), ¬ pl.inc c a ∧ σ.fixedPts = {c} ∧ σ.fixedLines = {a}

/-- A Fano element: the fixed points are the points of a subplane of order `2`. -/
def IsFano (σ : Collineation pl) : Prop :=
  ∃ T : Finset L, IsSubplane pl σ.fixedPts T 2

end Collineation

open Collineation

/-- **Cigić's results** (V. Cigić, Publ. Inst. Math. (Beograd) 40(54) (1986), 153–159), as used in
the paper. They are hypotheses here, not proved:

* `primes`: every prime divisor of `|G|` is `3`, `5`, `13` or `23` (this contains Hughes' theorem
  that `|G|` is odd);
* `order23`: a collineation of order `23` fixes a subplane of order `3` pointwise;
* `order13`: a collineation of order `13` is an elation or a semi-elation;
* `order5`: a collineation of order `5` is a semi-homology with `k = 2`, `12` or `22`;
* `order3`: a collineation of order `3` is an antiflag element or a Fano element. -/
structure Cigic (pl : ProjectivePlane P L 26) : Prop where
  primes : ∀ p : ℕ, p.Prime → p ∣ Nat.card (Collineation pl) → p = 3 ∨ p = 5 ∨ p = 13 ∨ p = 23
  order23 : ∀ σ : Collineation pl, orderOf σ = 23 →
    ∃ (S : Finset P) (T : Finset L), IsSubplane pl S T 3 ∧ ∀ x ∈ S, σ.toP x = x
  order13 : ∀ σ : Collineation pl, orderOf σ = 13 → σ.IsElation ∨ σ.IsSemiElation
  order5 : ∀ σ : Collineation pl, orderOf σ = 5 →
    ∃ (c : P) (a : L) (k : ℕ), (k = 2 ∨ k = 12 ∨ k = 22) ∧ σ.IsSemiHomology c a k
  order3 : ∀ σ : Collineation pl, orderOf σ = 3 → σ.IsAntiflag ∨ σ.IsFano

/-- **Corollary 1.2.** A projective plane of order `26` has no elation of order `13`. -/
theorem corollary_1_2 (pl : ProjectivePlane P L 26) (σ : Collineation pl) (h : σ.IsElation) :
    orderOf σ ≠ 13 := by
  obtain ⟨c, a, hca, hσ⟩ := h
  exact ProjectivePlane.orderOf_elation_ne (p := 13) ⟨6, rfl⟩ (by norm_num) (by norm_num) hca hσ

variable {pl : ProjectivePlane P L 26}

/-- Every collineation of order `13` is a semi-elation (Cigić's list and Corollary 1.2). -/
theorem semiElationCondition (hC : Cigic pl) : SemiElationCondition pl 13 := by
  intro τ h1 h2
  have : Fact (Nat.Prime 13) := ⟨by norm_num⟩
  have hord : orderOf τ = 13 := orderOf_eq_prime h1 h2
  rcases hC.order13 τ hord with he | hs
  · exact absurd hord (corollary_1_2 pl τ he)
  · exact hs

/-- `|G|` is odd. -/
theorem odd_card (hC : Cigic pl) : Odd (Nat.card (Collineation pl)) := by
  rw [Nat.odd_iff]
  by_contra h
  have h2 : 2 ∣ Nat.card (Collineation pl) := Nat.dvd_of_mod_eq_zero (by omega)
  rcases hC.primes 2 Nat.prime_two h2 with h | h | h | h <;> norm_num at h

/-! ## Corollary 1.3 -/

/-- The same plane, as a `Plane26.ProjectivePlane` (the structures are identical copies). -/
def toP26 {P L : Type*} [Fintype P] [Fintype L] {n : ℕ} (pl : ProjectivePlane P L n) :
    Plane26.ProjectivePlane P L n where
  inc := pl.inc
  line_through := pl.line_through
  point_on := pl.point_on
  card_on_line := pl.card_on_line
  card_through := pl.card_through
  card_points := pl.card_points
  card_lines := pl.card_lines

lemma toP_pow_eq_one {n : ℕ} {pl : ProjectivePlane P L n} {σ : Collineation pl} {k : ℕ}
    (h : σ ^ k = 1) : σ.toP ^ k = 1 := by
  rw [← pow_toP, h]; rfl

lemma toP_ne_one {n : ℕ} {pl : ProjectivePlane P L n} (hn : 1 ≤ n) {σ : Collineation pl}
    (h : σ ≠ 1) : σ.toP ≠ 1 := fun h' => h (eq_one_of_toP_eq_one hn h')

/-- **Corollary 1.3 (Cigić's conjecture).** The collineation group of a projective plane of
order `26` is a `{3, 5, 13}`-group. -/
theorem corollary_1_3 (hC : Cigic pl) (p : ℕ) (hp : p.Prime)
    (hdvd : p ∣ Nat.card (Collineation pl)) : p = 3 ∨ p = 5 ∨ p = 13 := by
  rcases hC.primes p hp hdvd with h | h | h | h
  · exact Or.inl h
  · exact Or.inr (Or.inl h)
  · exact Or.inr (Or.inr h)
  exfalso
  subst h
  have : Fact (Nat.Prime 23) := ⟨by norm_num⟩
  obtain ⟨σ, hσ⟩ := exists_prime_orderOf_dvd_card' 23 hdvd
  obtain ⟨S, T, ⟨sub, hinc⟩, hfix⟩ := hC.order23 σ hσ
  have hσ1 : σ ≠ 1 := by
    rintro rfl
    rw [orderOf_one] at hσ
    norm_num at hσ
  exact Plane26.Family.no_collineation (toP26 pl) ⟨σ.toP, σ.toL, σ.inc_iff⟩ 3 23 le_rfl
    (by norm_num) (by norm_num) (toP_pow_eq_one (hσ ▸ pow_orderOf_eq_one σ))
    (toP_ne_one (by norm_num) hσ1) S T ⟨toP26 sub, hinc⟩ hfix

end Order26
