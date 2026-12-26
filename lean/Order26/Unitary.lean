import Order26.Elation

/-!
# Lemma 5.3: the unitary condition

Let a finite group `X` of collineations act on a projective plane of order `n`, and let
`χ : X →* ℂ` be a non-trivial linear character. Let `p R` be representatives of regular point
orbits and `ℓ T` representatives of regular line orbits (`X` acts freely on each, the orbits are
distinct). Put `𝐗(R, T) = ∑_{g ∈ X, p_R ∈ g ℓ_T} χ(g)`, and `𝐗'(R, T)` the same with `χ(g⁻¹)`
(for a character with values roots of unity, `χ(g⁻¹) = conj χ(g)`, so `𝐗' = conj 𝐗`).

If every line through a point `p_R` that is not in one of the orbits of the `ℓ_T` is fixed by an
element `y` with `χ(y) ≠ 1`, then `∑_T 𝐗(R, T) 𝐗'(R', T) = n δ_{RR'}`, i.e. `𝐗 𝐗^* = n I`
(`lemma_5_3`, and `lemma_5_3_star` with the complex conjugate).
-/

open Finset
open scoped Classical

namespace Order26

variable {P L : Type*} [Fintype P] [Fintype L] {n : ℕ} {pl : ProjectivePlane P L n}

namespace Unitary

variable {X : Subgroup (Collineation pl)} [Fintype X] (χ : X →* ℂ)

/-- `𝐗(R, T)` for a point `x` and a line `m`: `∑_{g : x ∈ g m} χ(g)`. -/
noncomputable def bX (x : P) (m : L) : ℂ :=
  ∑ g : X, if pl.inc x ((g : Collineation pl).toL m) then χ g else 0

/-- `𝐗'(R, T)`: the same with `χ(g⁻¹)`. -/
noncomputable def bX' (x : P) (m : L) : ℂ :=
  ∑ g : X, if pl.inc x ((g : Collineation pl).toL m) then χ g⁻¹ else 0

lemma incX_inv (g : X) (z : P) (m : L) :
    pl.inc (((g⁻¹ : X) : Collineation pl).toP z) m ↔ pl.inc z ((g : Collineation pl).toL m) := by
  rw [← (g : Collineation pl).inc_iff]
  simp

lemma chi_mul_inv (g : X) : χ g * χ g⁻¹ = 1 := by
  rw [← map_mul, mul_inv_cancel, map_one]

/-- `Φ(m) = ∑_{k : k⁻¹ q ∈ m} χ(k⁻¹)`. -/
noncomputable def Phi (q : P) (m : L) : ℂ :=
  ∑ k : X, if pl.inc (((k⁻¹ : X) : Collineation pl).toP q) m then χ k⁻¹ else 0

/-- The coset argument: if `y m = m` and `χ(y) ≠ 1`, then `Φ(m) = 0`. -/
lemma Phi_eq_zero (q : P) (m : L) (y : X) (hy : (y : Collineation pl).toL m = m) (hχ : χ y ≠ 1) :
    Phi χ q m = 0 := by
  have hshift : Phi χ q m = χ y⁻¹ * Phi χ q m := by
    unfold Phi
    rw [Finset.mul_sum]
    refine (Fintype.sum_equiv (Equiv.mulRight y) _ _ fun k => ?_).symm
    simp only [Equiv.coe_mulRight, mul_inv_rev, map_mul]
    have hiff : pl.inc ((((y⁻¹ * k⁻¹ : X)) : Collineation pl).toP q) m ↔
        pl.inc (((k⁻¹ : X) : Collineation pl).toP q) m := by
      rw [Subgroup.coe_mul, Collineation.mul_toP, Equiv.Perm.mul_apply, incX_inv, hy]
    by_cases h : pl.inc (((k⁻¹ : X) : Collineation pl).toP q) m
    · rw [if_pos (hiff.2 h), if_pos h]
    · rw [if_neg (fun h' => h (hiff.1 h')), if_neg h, mul_zero]
  have h1 : χ y⁻¹ ≠ 1 := by
    intro h; apply hχ
    have := chi_mul_inv χ y
    rw [h, mul_one] at this
    exact this
  have : (1 - χ y⁻¹) * Phi χ q m = 0 := by rw [sub_mul, one_mul, ← hshift, sub_self]
  rcases mul_eq_zero.1 this with h | h
  · exact absurd (sub_eq_zero.1 h).symm h1
  · exact h

/-- A non-trivial character sums to `0`. -/
lemma sum_chi_inv_eq_zero (hχ : ∃ g : X, χ g ≠ 1) : ∑ k : X, χ k⁻¹ = 0 := by
  obtain ⟨g, hg⟩ := hχ
  have hs : ∑ k : X, χ k⁻¹ = ∑ k : X, χ k :=
    Fintype.sum_equiv (Equiv.inv X) _ _ fun k => rfl
  rw [hs]
  have h : ∑ k : X, χ k = χ g * ∑ k : X, χ k := by
    rw [Finset.mul_sum]
    exact (Fintype.sum_equiv (Equiv.mulLeft g) _ _ fun k => by simp).symm
  have : (1 - χ g) * ∑ k : X, χ k = 0 := by rw [sub_mul, one_mul, ← h, sub_self]
  rcases mul_eq_zero.1 this with h' | h'
  · exact absurd (sub_eq_zero.1 h').symm hg
  · exact h'

/-- **Lemma 5.3.** -/
theorem lemma_5_3 {ι κ : Type*} [Fintype ι] [Fintype κ] (p : ι → P) (ℓ : κ → L)
    (hP : ∀ (R R' : ι) (g : X), (g : Collineation pl).toP (p R') = p R → R = R' ∧ g = 1)
    (hL : ∀ (T T' : κ) (g h : X),
      (g : Collineation pl).toL (ℓ T) = (h : Collineation pl).toL (ℓ T') → T = T' ∧ g = h)
    (hχ : ∃ g : X, χ g ≠ 1)
    (hnr : ∀ (R : ι) (m : L), pl.inc (p R) m → (¬ ∃ (T : κ) (g : X), (g : Collineation pl).toL (ℓ T) = m) →
      ∃ y : X, (y : Collineation pl).toL m = m ∧ χ y ≠ 1)
    (R R' : ι) :
    ∑ T, bX χ (p R) (ℓ T) * bX' χ (p R') (ℓ T) = if R = R' then (n : ℂ) else 0 := by
  set x := p R
  set q := p R'
  -- Step 1: the inner sum over `h` is `χ(g⁻¹) Φ(g ℓ_T)`.
  have step1 : ∀ (T : κ) (g : X), bX' χ q (ℓ T) = χ g⁻¹ * Phi χ q ((g : Collineation pl).toL (ℓ T)) := by
    intro T g
    unfold bX' Phi
    rw [Finset.mul_sum]
    refine Fintype.sum_equiv (Equiv.mulRight g⁻¹) _ _ fun h => ?_
    show _ = χ g⁻¹ * (if pl.inc ((((h * g⁻¹)⁻¹ : X) : Collineation pl).toP q)
      ((g : Collineation pl).toL (ℓ T)) then χ (h * g⁻¹)⁻¹ else 0)
    have hiff : pl.inc ((((h * g⁻¹)⁻¹ : X) : Collineation pl).toP q)
        ((g : Collineation pl).toL (ℓ T)) ↔ pl.inc q ((h : Collineation pl).toL (ℓ T)) := by
      rw [mul_inv_rev, inv_inv, Subgroup.coe_mul, Collineation.mul_toP, Equiv.Perm.mul_apply,
        Collineation.inc_iff, incX_inv]
    have hχ' : χ (h * g⁻¹)⁻¹ = χ g * χ h⁻¹ := by rw [mul_inv_rev, inv_inv, map_mul]
    split_ifs with h1 h2 h2
    · rw [hχ', ← mul_assoc, mul_comm (χ g⁻¹), chi_mul_inv, one_mul]
    · exact absurd (hiff.2 h1) h2
    · exact absurd (hiff.1 h2) h1
    · rw [mul_zero]
  -- Step 2: the sum over `(T, g)` becomes a sum over regular lines through `x`.
  have step2 : ∑ T, bX χ x (ℓ T) * bX' χ q (ℓ T) =
      ∑ T, ∑ g : X, if pl.inc x ((g : Collineation pl).toL (ℓ T)) then
        Phi χ q ((g : Collineation pl).toL (ℓ T)) else 0 := by
    refine Finset.sum_congr rfl fun T _ => ?_
    unfold bX
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun g _ => ?_
    split_ifs with h
    · rw [step1 T g, ← mul_assoc, chi_mul_inv, one_mul]
    · rw [zero_mul]
  -- Step 3: regroup by the line `m = g ℓ_T`.
  have step3 : (∑ T, ∑ g : X, if pl.inc x ((g : Collineation pl).toL (ℓ T)) then
        Phi χ q ((g : Collineation pl).toL (ℓ T)) else 0) =
      ∑ m : L, if pl.inc x m then Phi χ q m else 0 := by
    have hfib : ∀ T (g : X), (if pl.inc x ((g : Collineation pl).toL (ℓ T)) then
        Phi χ q ((g : Collineation pl).toL (ℓ T)) else 0) =
        ∑ m : L, if (g : Collineation pl).toL (ℓ T) = m then
          (if pl.inc x m then Phi χ q m else 0) else 0 := by
      intro T g
      rw [Finset.sum_ite_eq]
      simp
    simp_rw [hfib]
    rw [Finset.sum_congr rfl fun T _ => Finset.sum_comm, Finset.sum_comm]
    refine Finset.sum_congr rfl fun m _ => ?_
    by_cases hreg : ∃ (T : κ) (g : X), (g : Collineation pl).toL (ℓ T) = m
    · obtain ⟨T0, g0, h0⟩ := hreg
      rw [Finset.sum_eq_single T0, Finset.sum_eq_single g0]
      · rw [if_pos h0]
      · intro g _ hg; rw [if_neg]; intro h; exact hg (hL T0 T0 g g0 (h.trans h0.symm)).2
      · intro h; exact absurd (mem_univ _) h
      · intro T _ hT; apply Finset.sum_eq_zero; intro g _; rw [if_neg]; intro h
        exact hT (hL T T0 g g0 (h.trans h0.symm)).1
      · intro h; exact absurd (mem_univ _) h
    · have hne : ∀ T (g : X), ¬ (g : Collineation pl).toL (ℓ T) = m := fun T g h => hreg ⟨T, g, h⟩
      simp only [hne, if_false, Finset.sum_const_zero]
      split_ifs with hx
      · obtain ⟨y, hy, hχy⟩ := hnr R m hx hreg
        exact (Phi_eq_zero χ q m y hy hχy).symm
      · rfl
  -- Step 4: swap the sums over `m` and `k`.
  have step4 : (∑ m : L, if pl.inc x m then Phi χ q m else 0) =
      ∑ k : X, χ k⁻¹ * (((univ.filter fun m => pl.inc x m ∧
        pl.inc (((k⁻¹ : X) : Collineation pl).toP q) m).card : ℕ) : ℂ) := by
    unfold Phi
    simp_rw [Finset.card_filter]
    push_cast
    simp_rw [Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun m _ => ?_
    by_cases hx : pl.inc x m
    · simp only [hx, if_true, true_and]
      refine Finset.sum_congr rfl fun k _ => ?_
      split_ifs <;> simp
    · simp [hx]
  rw [step2, step3, step4]
  simp_rw [pl.card_lines_through]
  have step5 : ∀ k : X, χ k⁻¹ * (((if x = ((k⁻¹ : X) : Collineation pl).toP q then n + 1 else 1 : ℕ)) : ℂ) =
      χ k⁻¹ + if x = ((k⁻¹ : X) : Collineation pl).toP q then χ k⁻¹ * n else 0 := by
    intro k
    split_ifs <;> push_cast <;> ring
  simp_rw [step5]
  rw [Finset.sum_add_distrib, sum_chi_inv_eq_zero χ hχ, zero_add]
  by_cases hRR : R = R'
  · rw [if_pos hRR]
    rw [Finset.sum_eq_single (1 : X)]
    · have : x = ((1⁻¹ : X) : Collineation pl).toP q := by
        simp [x, q, hRR]
      rw [if_pos this, inv_one, map_one, one_mul]
    · intro k _ hk
      rw [if_neg]
      intro h
      exact hk (inv_eq_one.1 (hP R R' k⁻¹ h.symm).2)
    · intro h; exact absurd (mem_univ _) h
  · rw [if_neg hRR]
    apply Finset.sum_eq_zero
    intro k _
    rw [if_neg]
    intro h
    exact hRR (hP R R' k⁻¹ h.symm).1

/-- **Lemma 5.3, with the complex conjugate.** If moreover `χ(g⁻¹) = conj χ(g)` (true for a
character of a finite group), then `𝐗 𝐗^* = n I`. -/
theorem lemma_5_3_star {ι κ : Type*} [Fintype ι] [Fintype κ] (p : ι → P) (ℓ : κ → L)
    (hP : ∀ (R R' : ι) (g : X), (g : Collineation pl).toP (p R') = p R → R = R' ∧ g = 1)
    (hL : ∀ (T T' : κ) (g h : X),
      (g : Collineation pl).toL (ℓ T) = (h : Collineation pl).toL (ℓ T') → T = T' ∧ g = h)
    (hχ : ∃ g : X, χ g ≠ 1)
    (hnr : ∀ (R : ι) (m : L), pl.inc (p R) m → (¬ ∃ (T : κ) (g : X), (g : Collineation pl).toL (ℓ T) = m) →
      ∃ y : X, (y : Collineation pl).toL m = m ∧ χ y ≠ 1)
    (hconj : ∀ g : X, χ g⁻¹ = star (χ g))
    (R R' : ι) :
    ∑ T, bX χ (p R) (ℓ T) * star (bX χ (p R') (ℓ T)) = if R = R' then (n : ℂ) else 0 := by
  rw [← lemma_5_3 χ p ℓ hP hL hχ hnr R R']
  refine Finset.sum_congr rfl fun T _ => ?_
  congr 1
  unfold bX bX'
  rw [star_sum]
  refine Finset.sum_congr rfl fun g _ => ?_
  split_ifs <;> simp [hconj]

end Unitary

end Order26
