import Order26.Elation

/-!
# Lemma 6.2: the group ring condition

Let `E` be a group of collineations of a projective plane of order `n`. For a point `x` and a line
`m` the *cell* `K(x, m) = {f ∈ E : f x ∈ m}`. For two cells the coefficient of `e` in
`K K'^{(-1)}` is the number of `(f, f') ∈ K × K'` with `f'⁻¹ f = e` (rows) or `f f'⁻¹ = e`
(columns); for abelian `E` both are `f - f' = e` in additive notation, as in the paper.

* `lemma_6_2_row`: if the line representatives `ℓ v` lie in distinct regular `E`-orbits and every
  line through `y` lies in one of these orbits, then
  `∑_v K(x, ℓ_v) K(y, ℓ_v)^{(-1)} = (n + 1) [e x = y] + [e x ≠ y]` coefficientwise, i.e.
  `n δ + E̲` for `x = p_u`, `y = p_{u'}` general.
* `lemma_6_2_col`: dually, if the point representatives `p u` lie in distinct regular orbits and
  every point of `m` lies in one of them, then
  `∑_u K(p_u, m) K(p_u, m')^{(-1)} = (n + 1) [m = e m'] + [m ≠ e m']` coefficientwise.

Here `n = 26`, `E ≅ ℤ₅²`, and "general" points and lines satisfy the covering hypothesis
(every line through a general point and every point of a general line lies in a regular orbit).
-/

open Finset
open scoped Classical

namespace Order26

variable {P L : Type*} [Fintype P] [Fintype L] {n : ℕ} {pl : ProjectivePlane P L n}

namespace GroupRing

variable (E : Subgroup (Collineation pl)) [Fintype E]

/-- The cell `K(x, m) = {f ∈ E : f x ∈ m}`. -/
noncomputable def cell (x : P) (m : L) : Finset E :=
  univ.filter fun f => pl.inc ((f : Collineation pl).toP x) m

/-- The coefficient of `e` in `K K'^{(-1)}` for the row equation: `#{(f, f') : f'⁻¹ f = e}`. -/
noncomputable def coefR (K K' : Finset E) (e : E) : ℕ :=
  ((K ×ˢ K').filter fun q => q.2⁻¹ * q.1 = e).card

/-- The coefficient of `e` in `K K'^{(-1)}` for the column equation: `#{(f, f') : f f'⁻¹ = e}`. -/
noncomputable def coefC (K K' : Finset E) (e : E) : ℕ :=
  ((K ×ˢ K').filter fun q => q.1 * q.2⁻¹ = e).card

variable {E}

lemma inc_inv_toL {g : Collineation pl} {z : P} {m : L} :
    pl.inc z (g⁻¹.toL m) ↔ pl.inc (g.toP z) m := by
  rw [← g.inc_iff z (g⁻¹.toL m)]
  simp [Collineation.inv_toL]

lemma inc_inv_toP {g : Collineation pl} {z : P} {m : L} :
    pl.inc (g⁻¹.toP z) m ↔ pl.inc z (g.toL m) := by
  rw [← g.inc_iff (g⁻¹.toP z) m]
  simp [Collineation.inv_toP]

/-- **Lemma 6.2, first equation (rows).** -/
theorem lemma_6_2_row {ι : Type*} [Fintype ι] (ℓ : ι → L)
    (hreg : ∀ (v v' : ι) (f g : E),
      (f : Collineation pl).toL (ℓ v) = (g : Collineation pl).toL (ℓ v') → v = v' ∧ f = g)
    (x y : P) (hy : ∀ m : L, pl.inc y m → ∃ (v : ι) (f : E), (f : Collineation pl).toL (ℓ v) = m)
    (e : E) :
    ∑ v, coefR E (cell E x (ℓ v)) (cell E y (ℓ v)) e =
      if (e : Collineation pl).toP x = y then n + 1 else 1 := by
  rw [← pl.card_lines_through ((e : Collineation pl).toP x) y]
  have hsum : ∑ v, coefR E (cell E x (ℓ v)) (cell E y (ℓ v)) e =
      ((univ : Finset (ι × (E × E))).filter fun q =>
        pl.inc ((q.2.1 : Collineation pl).toP x) (ℓ q.1) ∧
        pl.inc ((q.2.2 : Collineation pl).toP y) (ℓ q.1) ∧ q.2.2⁻¹ * q.2.1 = e).card := by
    rw [card_filter, Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun v _ => ?_
    have hprod : cell E x (ℓ v) ×ˢ cell E y (ℓ v) = (univ : Finset (E × E)).filter fun q =>
        pl.inc ((q.1 : Collineation pl).toP x) (ℓ v) ∧
          pl.inc ((q.2 : Collineation pl).toP y) (ℓ v) := by
      ext q; simp [cell]
    rw [coefR, card_filter, hprod, Finset.sum_filter]
    refine Finset.sum_congr rfl fun q _ => ?_
    by_cases h1 : pl.inc ((q.1 : Collineation pl).toP x) (ℓ v) <;>
      by_cases h2 : pl.inc ((q.2 : Collineation pl).toP y) (ℓ v) <;> simp [h1, h2]
  rw [hsum]
  refine Finset.card_bij (fun q _ => ((q.2.2 : Collineation pl)⁻¹).toL (ℓ q.1)) ?_ ?_ ?_
  · rintro ⟨v, f, f'⟩ hq
    simp only [mem_filter, mem_univ, true_and] at hq ⊢
    obtain ⟨h1, h2, h3⟩ := hq
    have hf : (f : Collineation pl) = (f' : Collineation pl) * (e : Collineation pl) := by
      rw [← h3, ← Subgroup.coe_mul, mul_inv_cancel_left]
    refine ⟨inc_inv_toL.2 ?_, inc_inv_toL.2 h2⟩
    rw [hf] at h1
    simpa using h1
  · rintro ⟨v, f, f'⟩ hq ⟨w, g, g'⟩ hq' heq
    simp only [mem_filter, mem_univ, true_and] at hq hq'
    have heq' : ((f'⁻¹ : E) : Collineation pl).toL (ℓ v) = ((g'⁻¹ : E) : Collineation pl).toL (ℓ w) := by
      simpa using heq
    obtain ⟨rfl, h⟩ := hreg v w _ _ heq'
    have h' : f' = g' := inv_injective h
    subst h'
    have : f = g := by
      have e1 := hq.2.2; have e2 := hq'.2.2
      rw [← e2] at e1
      exact mul_left_cancel e1
    subst this
    rfl
  · intro m hm
    simp only [mem_filter, mem_univ, true_and] at hm
    obtain ⟨v, g, hg⟩ := hy m hm.2
    refine ⟨(v, g⁻¹ * e, g⁻¹), ?_, ?_⟩
    · simp only [mem_filter, mem_univ, true_and]
      refine ⟨?_, ?_, by group⟩
      · have : pl.inc ((e : Collineation pl).toP x) ((g : Collineation pl).toL (ℓ v)) := by
          rw [hg]; exact hm.1
        rw [← inc_inv_toP] at this
        simpa using this
      · have : pl.inc y ((g : Collineation pl).toL (ℓ v)) := by rw [hg]; exact hm.2
        rw [← inc_inv_toP] at this
        simpa using this
    · simp [hg]

/-- **Lemma 6.2, second equation (columns).** -/
theorem lemma_6_2_col {ι : Type*} [Fintype ι] (p : ι → P)
    (hreg : ∀ (u u' : ι) (f g : E),
      (f : Collineation pl).toP (p u) = (g : Collineation pl).toP (p u') → u = u' ∧ f = g)
    (m m' : L) (hm : ∀ z : P, pl.inc z m → ∃ (u : ι) (f : E), (f : Collineation pl).toP (p u) = z)
    (e : E) :
    ∑ u, coefC E (cell E (p u) m) (cell E (p u) m') e =
      if m = (e : Collineation pl).toL m' then n + 1 else 1 := by
  rw [← pl.card_points_on m ((e : Collineation pl).toL m')]
  have hsum : ∑ u, coefC E (cell E (p u) m) (cell E (p u) m') e =
      ((univ : Finset (ι × (E × E))).filter fun q =>
        pl.inc ((q.2.1 : Collineation pl).toP (p q.1)) m ∧
        pl.inc ((q.2.2 : Collineation pl).toP (p q.1)) m' ∧ q.2.1 * q.2.2⁻¹ = e).card := by
    rw [card_filter, Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun u _ => ?_
    have hprod : cell E (p u) m ×ˢ cell E (p u) m' = (univ : Finset (E × E)).filter fun q =>
        pl.inc ((q.1 : Collineation pl).toP (p u)) m ∧
          pl.inc ((q.2 : Collineation pl).toP (p u)) m' := by
      ext q; simp [cell]
    rw [coefC, card_filter, hprod, Finset.sum_filter]
    refine Finset.sum_congr rfl fun q _ => ?_
    by_cases h1 : pl.inc ((q.1 : Collineation pl).toP (p u)) m <;>
      by_cases h2 : pl.inc ((q.2 : Collineation pl).toP (p u)) m' <;> simp [h1, h2]
  rw [hsum]
  refine Finset.card_bij (fun q _ => (q.2.1 : Collineation pl).toP (p q.1)) ?_ ?_ ?_
  · rintro ⟨u, f, f'⟩ hq
    simp only [mem_filter, mem_univ, true_and] at hq ⊢
    obtain ⟨h1, h2, h3⟩ := hq
    have hf : (f : Collineation pl) = (e : Collineation pl) * (f' : Collineation pl) := by
      rw [← h3, ← Subgroup.coe_mul, inv_mul_cancel_right]
    refine ⟨h1, ?_⟩
    rw [hf, Collineation.mul_toP, Equiv.Perm.mul_apply, (e : Collineation pl).inc_iff]
    exact h2
  · rintro ⟨u, f, f'⟩ hq ⟨w, g, g'⟩ hq' heq
    simp only [mem_filter, mem_univ, true_and] at hq hq'
    obtain ⟨rfl, rfl⟩ := hreg u w f g heq
    have : f' = g' := by
      have e1 := hq.2.2; have e2 := hq'.2.2
      rw [← e2] at e1
      exact inv_injective (mul_left_cancel e1)
    subst this
    rfl
  · intro z hz
    simp only [mem_filter, mem_univ, true_and] at hz
    obtain ⟨u, g, hg⟩ := hm z hz.1
    refine ⟨(u, g, e⁻¹ * g), ?_, hg⟩
    simp only [mem_filter, mem_univ, true_and]
    refine ⟨by rw [hg]; exact hz.1, ?_, by group⟩
    have := hz.2
    rw [← inc_inv_toP, ← hg] at this
    simpa using this

end GroupRing

end Order26
