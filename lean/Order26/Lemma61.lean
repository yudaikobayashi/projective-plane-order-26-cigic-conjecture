import Order26.Reduce
import Order26.Derive75

/-!
# Lemma 6.1 (in part) and the reduced hypothesis for order `75`

For `ρ` of order `3` in a collineation group `H` of order `75`, with `ι : ℤ₅² ≅ E` and `α` from
`exists_iota_alpha`:

* `isVertex_of_fixed`, `iota_free`: an element of order `5` fixes only vertices, so `E` acts
  freely on the non-vertex points;
* `rho_vertices`: `ρ` maps vertices to vertices, and fixes all three or none (types B and A);
* `orbit_invariant_iff` (Lemma 6.1, "an `E`-orbit is mapped to itself by `ρ` iff it contains
  exactly one fixed point of `ρ`"), for the orbits of non-vertex points; `fixed_orbit_unique`:
  two fixed points of `ρ` in one such orbit coincide.

`Reduction75''` is `Reduction75'` with the conditions on `𝒜` replaced by the Fano condition
mod `3` only (`G75.Setup.CondsF`); the rest is derived by `G75.Setup.matrix_of`.
-/

open Finset
open scoped Classical

namespace Order26

variable {P L : Type*} [Fintype P] [Fintype L] {pl : ProjectivePlane P L 26}

open Collineation

/-- An element of order `5` of `H` (`|H| = 75`) fixes only vertices. -/
lemma isVertex_of_fixed (hC : Cigic pl) {H : Subgroup (Collineation pl)} (hH : Nat.card H = 75)
    {τ : Collineation pl} (hτH : τ ∈ H) (hτ : orderOf τ = 5) {q : P} (hq : τ.toP q = q) :
    IsVertex H q := by
  obtain ⟨K, hK, hHK⟩ := exists_K25 H hH
  obtain ⟨F, -, hF⟩ := fixedPts_eq_of_mem_25 hC hK
  intro τ' hτ'H hτ'
  have h1 : q ∈ F := by rw [← hF τ (hHK τ hτH hτ) hτ, mem_fixedPts]; exact hq
  rw [← mem_fixedPts, hF τ' (hHK τ' hτ'H hτ') hτ']
  exact h1

lemma nsmul5 : ∀ e : G75.E5, 5 • e = 0 := by decide

lemma orderOf_iota {ι : Multiplicative G75.E5 →* Collineation pl} (hinj : Function.Injective ι)
    {e : G75.E5} (he : e ≠ 0) : orderOf (ι (Multiplicative.ofAdd e)) = 5 := by
  have : Fact (Nat.Prime 5) := ⟨by norm_num⟩
  have h5 : ∀ e : G75.E5, 5 • e = 0 := nsmul5
  apply orderOf_eq_prime
  · rw [← map_pow, ← ofAdd_nsmul, h5, ofAdd_zero, map_one]
  · intro h1
    apply he
    rw [← map_one ι] at h1
    exact Multiplicative.ofAdd.injective (hinj h1)

/-- `E` acts freely on the non-vertex points. -/
lemma iota_free (hC : Cigic pl) {H : Subgroup (Collineation pl)} (hH : Nat.card H = 75)
    {ι : Multiplicative G75.E5 →* Collineation pl} (hinj : Function.Injective ι)
    (hιH : ∀ e, ι e ∈ H) {q : P} (hq : ¬ IsVertex H q) {e : G75.E5}
    (he : (ι (Multiplicative.ofAdd e)).toP q = q) : e = 0 := by
  by_contra h0
  exact hq (isVertex_of_fixed hC hH (hιH _) (orderOf_iota hinj h0) he)

/-- `ρ` maps vertices to vertices. -/
lemma rho_maps_vertex {H : Subgroup (Collineation pl)} {ρ : Collineation pl} (hρH : ρ ∈ H)
    {x : P} (hx : IsVertex H x) : IsVertex H (ρ.toP x) := by
  intro τ hτH hτ
  have hc : ρ⁻¹ * τ * ρ ∈ H := H.mul_mem (H.mul_mem (H.inv_mem hρH) hτH) hρH
  have ho : orderOf (ρ⁻¹ * τ * ρ) = 5 := by
    have := orderOf_injective (MulAut.conj ρ⁻¹).toMonoidHom (MulEquiv.injective _) τ
    simpa [MulAut.conj_apply] using this.trans hτ
  have h1 := hx _ hc ho
  simp only [mul_toP, Equiv.Perm.mul_apply] at h1
  have := congrArg ρ.toP h1
  simpa using this

/-- **Lemma 6.1, types**: `ρ` fixes all vertices (type B) or none (type A). -/
theorem rho_vertices (hC : Cigic pl) {H : Subgroup (Collineation pl)} (hH : Nat.card H = 75)
    {ρ : Collineation pl} (hρH : ρ ∈ H) (hρ : orderOf ρ = 3) :
    IsTypeB H ρ ∨ ∀ x, IsVertex H x → ρ.toP x ≠ x := by
  refine or_iff_not_imp_right.2 fun hnot => ?_
  push_neg at hnot
  obtain ⟨v, hv, hρv⟩ := hnot
  intro w hw
  by_contra hρw
  obtain ⟨F, hF3, hF⟩ := vertices hC H hH
  have h3 : ∀ x, ρ.toP (ρ.toP (ρ.toP x)) = x := by
    intro x
    have := congrArg (fun g : Collineation pl => g.toP x) (pow_of_orderOf hρ)
    simpa [pow_toP, pow_succ] using this
  have inj := ρ.toP.injective
  set w1 := ρ.toP w
  set w2 := ρ.toP w1
  have hw1 : IsVertex H w1 := rho_maps_vertex hρH hw
  have hw2 : IsVertex H w2 := rho_maps_vertex hρH hw1
  have hwv : w ≠ v := by rintro rfl; exact hρw hρv
  have hw1v : w1 ≠ v := fun h => hwv (inj (h.trans hρv.symm))
  have hw1w : w1 ≠ w := hρw
  have hsub : F ⊆ {v, w, w1} := by
    have hsub' : ({v, w, w1} : Finset P) ⊆ F := by
      intro x hx
      simp only [mem_insert, mem_singleton] at hx
      rcases hx with rfl | rfl | rfl
      · exact (hF _).1 hv
      · exact (hF _).1 hw
      · exact (hF _).1 hw1
    have hc : ({v, w, w1} : Finset P).card = 3 := by
      rw [card_insert_of_notMem, card_insert_of_notMem, card_singleton]
      · simpa using hw1w.symm
      · simp only [mem_insert, mem_singleton, not_or]
        exact ⟨hwv.symm, hw1v.symm⟩
    exact (eq_of_subset_of_card_le hsub' (by rw [hc, hF3])).symm.le
  have hw2F : w2 ∈ ({v, w, w1} : Finset P) := hsub ((hF _).1 hw2)
  simp only [mem_insert, mem_singleton] at hw2F
  rcases hw2F with h | h | h
  · exact hw1v (inj (h.trans hρv.symm))
  · have : ρ.toP (ρ.toP (ρ.toP w)) = w1 := by
      change ρ.toP w2 = w1
      rw [h]
    rw [h3] at this
    exact hw1w this.symm
  · exact hw1w (inj h)

section orbits

variable {ι : Multiplicative G75.E5 →* Collineation pl} {α : G75.E5 →+ G75.E5}
  {ρ : Collineation pl}

lemma iota_comp (x y : G75.E5) (z : P) :
    (ι (Multiplicative.ofAdd x)).toP ((ι (Multiplicative.ofAdd y)).toP z) =
      (ι (Multiplicative.ofAdd (x + y))).toP z := by
  rw [ofAdd_add, map_mul, mul_toP, Equiv.Perm.mul_apply]

lemma rho_iota (hconj : ∀ e, ρ * ι (Multiplicative.ofAdd e) * ρ⁻¹ = ι (Multiplicative.ofAdd (α e)))
    (e : G75.E5) (z : P) :
    ρ.toP ((ι (Multiplicative.ofAdd e)).toP z) =
      (ι (Multiplicative.ofAdd (α e))).toP (ρ.toP z) := by
  have h2 : ρ * ι (Multiplicative.ofAdd e) = ι (Multiplicative.ofAdd (α e)) * ρ := by
    rw [← hconj e]; group
  have := congrArg (fun g : Collineation pl => g.toP z) h2
  simpa only [mul_toP, Equiv.Perm.mul_apply] using this

/-- **Lemma 6.1, invariant orbits.** For a non-vertex point `q`, the orbit `E q` is mapped to
itself by `ρ` iff it contains exactly one fixed point of `ρ`. -/
theorem orbit_invariant_iff (hC : Cigic pl) {H : Subgroup (Collineation pl)}
    (hH : Nat.card H = 75) (hinj : Function.Injective ι) (hιH : ∀ e, ι e ∈ H)
    (hα : G75.IsFpf3 α)
    (hconj : ∀ e, ρ * ι (Multiplicative.ofAdd e) * ρ⁻¹ = ι (Multiplicative.ofAdd (α e)))
    {q : P} (hq : ¬ IsVertex H q) :
    (∃ e₀, ρ.toP q = (ι (Multiplicative.ofAdd e₀)).toP q) ↔
      ∃! e, ρ.toP ((ι (Multiplicative.ofAdd e)).toP q) = (ι (Multiplicative.ofAdd e)).toP q := by
  have hinjq : ∀ a b, (ι (Multiplicative.ofAdd a)).toP q = (ι (Multiplicative.ofAdd b)).toP q →
      a = b := by
    intro a b hab
    have : (ι (Multiplicative.ofAdd (-b + a))).toP q = q := by
      rw [← iota_comp, hab, iota_comp, neg_add_cancel, ofAdd_zero, map_one]; rfl
    have h0 := iota_free hC hH hinj hιH hq this
    rw [neg_add_eq_zero] at h0
    exact h0.symm
  -- `e ↦ e - α e` is bijective
  have hginj : Function.Injective fun e : G75.E5 => e - α e := by
    intro a b hab
    simp only at hab
    have h' : α (a - b) = a - b := by
      rw [map_sub]
      linear_combination -hab
    exact sub_eq_zero.1 (hα.2 _ h')
  have hgsurj := Finite.injective_iff_surjective.1 hginj
  constructor
  · rintro ⟨e₀, he₀⟩
    obtain ⟨e, he⟩ := hgsurj e₀
    simp only at he
    have key : ∀ e', ρ.toP ((ι (Multiplicative.ofAdd e')).toP q) =
        (ι (Multiplicative.ofAdd (α e' + e₀))).toP q := by
      intro e'
      rw [rho_iota hconj, he₀, iota_comp]
    refine ⟨e, ?_, fun e' he' => ?_⟩
    · beta_reduce
      rw [key]; congr 3; rw [← he]; abel
    · beta_reduce at he'
      rw [key] at he'
      have h1 := hinjq _ _ he'
      apply hginj
      show e' - α e' = e - α e
      rw [he]
      linear_combination -h1
  · rintro ⟨e, he, -⟩
    refine ⟨e - α e, (ι (Multiplicative.ofAdd (α e))).toP.injective ?_⟩
    rw [← rho_iota hconj, he, iota_comp]
    congr 3
    abel

/-- Two fixed points of `ρ` in the orbit of a non-vertex point coincide. -/
theorem fixed_orbit_unique (hC : Cigic pl) {H : Subgroup (Collineation pl)}
    (hH : Nat.card H = 75) (hinj : Function.Injective ι) (hιH : ∀ e, ι e ∈ H)
    (hα : G75.IsFpf3 α)
    (hconj : ∀ e, ρ * ι (Multiplicative.ofAdd e) * ρ⁻¹ = ι (Multiplicative.ofAdd (α e)))
    {q : P} (hq : ¬ IsVertex H q) (hfix : ρ.toP q = q) {e : G75.E5}
    (he : ρ.toP ((ι (Multiplicative.ofAdd e)).toP q) = (ι (Multiplicative.ofAdd e)).toP q) :
    (ι (Multiplicative.ofAdd e)).toP q = q := by
  have h := (orbit_invariant_iff hC hH hinj hιH hα hconj hq).1
    ⟨0, by rw [ofAdd_zero, map_one]; exact hfix⟩
  have h0 : ρ.toP ((ι (Multiplicative.ofAdd 0)).toP q) = (ι (Multiplicative.ofAdd 0)).toP q := by
    rw [ofAdd_zero, map_one]; exact hfix
  rw [h.unique he h0, ofAdd_zero, map_one]
  rfl

end orbits

/-! ## The reduced hypothesis for order `75` -/

/-- **Remaining hand part of Theorem 1.5 (2)**, with the conditions on `𝒜` other than the Fano
condition mod `3` derived (`G75.Setup.matrix_of`). -/
def Reduction75'' (pl : ProjectivePlane P L 26) : Prop :=
  ∀ H : Subgroup (Collineation pl), Nat.card H = 75 → ∀ ρ ∈ H, orderOf ρ = 3 → IsTypeA7 H ρ →
    ∀ (ι : Multiplicative G75.E5 →* Collineation pl) (α : G75.E5 →+ G75.E5),
      Function.Injective ι → (∀ e, ι e ∈ H) → (∀ τ ∈ H, orderOf τ = 5 → ∃ e, ι e = τ) →
      G75.IsFpf3 α → (∀ e, ρ * ι (Multiplicative.ofAdd e) * ρ⁻¹ = ι (Multiplicative.ofAdd (α e))) →
      ∃ (p : G75.Orb → P) (ℓ : G75.Orb → L), (G75.Setup.mk ι ρ p ℓ).CondsF α

theorem reduction75'_of (h : Reduction75'' pl) : Reduction75' pl := by
  intro H hH ρ hρH hρ hA7 ι α hinj hιH hHι hα hconj
  obtain ⟨p, ℓ, hS⟩ := h H hH ρ hρH hρ hA7 ι α hinj hιH hHι hα hconj
  exact ⟨p, ℓ, (G75.Setup.mk ι ρ p ℓ).conds_of_condsF rfl α hα hS⟩

/-- **Theorem 1.5 under the current hand hypotheses.** -/
theorem theorem_1_5'' (hC : Cigic pl) (hR81 : Reduction81' pl) (hc81 : Computation81)
    (hR75 : Reduction75'' pl) (hc75 : Computation75) :
    (∃ a ≤ 3, Nat.card (Collineation pl) = 3 ^ a) ∨
      Nat.card (Collineation pl) = 5 ∨ Nat.card (Collineation pl) = 25 ∨
      Nat.card (Collineation pl) = 13 ∨
      (Nat.card (Collineation pl) = 15 ∧ IsCyclic (Collineation pl)) ∨
      (Nat.card (Collineation pl) = 39 ∧ ¬ ∀ x y : Collineation pl, Commute x y) ∨
      (Nat.card (Collineation pl) = 75 ∧ (¬ ∀ x y : Collineation pl, Commute x y) ∧
        ∀ ρ : Collineation pl, orderOf ρ = 3 → ¬ IsTypeA7 ⊤ ρ) :=
  theorem_1_5' hC hR81 hc81 (reduction75'_of hR75) hc75

end Order26
