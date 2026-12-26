import Order26.Elation
import Order26.G75

/-!
# Section 6: from the geometric set-up to the conditions `G75.FullConds`

The geometric data of Section 6 for an element `ρ` of type A7: an injective homomorphism
`ι : ℤ₅² → G` onto `E`, with `ρ ι(e) ρ⁻¹ = ι(α e)`; `ρ`-equivariant representatives `p u` of the
`28` regular point orbits and `ℓ v` of the `28` regular line orbits (`ρ p_u = p_{Pu}`,
`ρ ℓ_v = ℓ_{Qv}`, with `P = Q = rotR`); `E` acts freely on these orbits and they are distinct;
every line through a general point and every point of a general line lies in one of them.
The cells are `K u v = {e : ι(e) p_u ∈ ℓ_v}`.

`fullConds_of_setup` proves, from these data and the remaining hand facts (the conditions on the
matrix `𝒜 = (|K u v|)` and the cell sizes `1` for pencils and sides), the conditions
`G75.FullConds`: the group ring equations are Lemma 6.2 (proved here again for `ι`, in additive
notation) and the equivariance `K_{Pu,Qv} = α(K_uv)` follows from `ρ ι(e) ρ⁻¹ = ι(α e)`.
-/

open Finset
open scoped Classical

namespace Order26.G75

variable {P L : Type*} [Fintype P] [Fintype L] {n : ℕ} {pl : ProjectivePlane P L n}

/-- The geometric data of Section 6. -/
structure Setup (pl : ProjectivePlane P L n) where
  ι : Multiplicative E5 →* Collineation pl
  ρ : Collineation pl
  p : Orb → P
  ℓ : Orb → L

namespace Setup

variable (S : Setup pl)

/-- `ι(e)` for `e ∈ ℤ₅²` written additively. -/
def act (e : E5) : Collineation pl := S.ι (Multiplicative.ofAdd e)

lemma act_add (e f : E5) : S.act (e + f) = S.act e * S.act f := by
  unfold act; rw [ofAdd_add, map_mul]

lemma act_zero : S.act 0 = 1 := by unfold act; rw [ofAdd_zero, map_one]

lemma act_neg (e : E5) : S.act (-e) = (S.act e)⁻¹ := by
  unfold act; rw [ofAdd_neg, map_inv]

/-- The cell `K u v = {e : ι(e) p_u ∈ ℓ_v}`. -/
noncomputable def cell (u v : Orb) : Finset E5 :=
  univ.filter fun e => pl.inc ((S.act e).toP (S.p u)) (S.ℓ v)

/-- The cells and the matrix `𝒜` of the general orbits. -/
noncomputable def toFull : Full where
  A u v := (S.cell (.inl u) (.inl v)).card
  K := S.cell

/-- The hypotheses on the set-up, without the conditions on `𝒜`. -/
structure Conds0 (α : E5 →+ E5) : Prop where
  conj : ∀ e, S.ρ * S.act e * S.ρ⁻¹ = S.act (α e)
  rho_p : ∀ u, S.ρ.toP (S.p u) = S.p (rotR u)
  rho_l : ∀ v, S.ρ.toL (S.ℓ v) = S.ℓ (rotR v)
  regP : ∀ u u' f g, (S.act f).toP (S.p u) = (S.act g).toP (S.p u') → u = u' ∧ f = g
  regL : ∀ v v' f g, (S.act f).toL (S.ℓ v) = (S.act g).toL (S.ℓ v') → v = v' ∧ f = g
  covL : ∀ (u : Gen) (m : L), pl.inc (S.p (.inl u)) m → ∃ v f, (S.act f).toL (S.ℓ v) = m
  covP : ∀ (v : Gen) (z : P), pl.inc z (S.ℓ (.inl v)) → ∃ u f, (S.act f).toP (S.p u) = z
  pencil : ∀ u k, (S.cell (.inl u) (.inr k)).card = 1
  side : ∀ k v, (S.cell (.inr k) (.inl v)).card = 1

/-- The hypotheses on the set-up. -/
structure Conds (α : E5 →+ E5) extends S.Conds0 α : Prop where
  matrix : MatrixConds S.toFull.A

lemma inc_inv_toL {g : Collineation pl} {z : P} {m : L} :
    pl.inc z (g⁻¹.toL m) ↔ pl.inc (g.toP z) m := by
  rw [← g.inc_iff z (g⁻¹.toL m)]
  simp

lemma inc_inv_toP {g : Collineation pl} {z : P} {m : L} :
    pl.inc (g⁻¹.toP z) m ↔ pl.inc z (g.toL m) := by
  rw [← g.inc_iff (g⁻¹.toP z) m]
  simp

/-- **Lemma 6.2, rows**, for `ι`: `∑_v K(u, v) K(u', v)^{(-1)} = n [ι(e) p_u = p_{u'}] + E̲`. -/
theorem row_eq (α : E5 →+ E5) (h : S.Conds0 α) (u u' : Gen) (e : E5) :
    ∑ v, dc (S.cell (.inl u) v) (S.cell (.inl u') v) e =
      if (S.act e).toP (S.p (.inl u)) = S.p (.inl u') then n + 1 else 1 := by
  rw [← pl.card_lines_through ((S.act e).toP (S.p (.inl u))) (S.p (.inl u'))]
  have hsum : ∑ v, dc (S.cell (.inl u) v) (S.cell (.inl u') v) e =
      ((univ : Finset (Orb × (E5 × E5))).filter fun q =>
        pl.inc ((S.act q.2.1).toP (S.p (.inl u))) (S.ℓ q.1) ∧
        pl.inc ((S.act q.2.2).toP (S.p (.inl u'))) (S.ℓ q.1) ∧ q.2.1 - q.2.2 = e).card := by
    rw [card_filter, Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun v _ => ?_
    have hprod : S.cell (.inl u) v ×ˢ S.cell (.inl u') v = (univ : Finset (E5 × E5)).filter fun q =>
        pl.inc ((S.act q.1).toP (S.p (.inl u))) (S.ℓ v) ∧
          pl.inc ((S.act q.2).toP (S.p (.inl u'))) (S.ℓ v) := by
      ext q; simp [cell]
    rw [dc, card_filter, hprod, Finset.sum_filter]
    refine Finset.sum_congr rfl fun q _ => ?_
    by_cases h1 : pl.inc ((S.act q.1).toP (S.p (.inl u))) (S.ℓ v) <;>
      by_cases h2 : pl.inc ((S.act q.2).toP (S.p (.inl u'))) (S.ℓ v) <;> simp [h1, h2]
  rw [hsum]
  refine Finset.card_bij (fun q _ => (S.act (-q.2.2)).toL (S.ℓ q.1)) ?_ ?_ ?_
  · rintro ⟨v, f, f'⟩ hq
    simp only [mem_filter, mem_univ, true_and] at hq ⊢
    obtain ⟨h1, h2, h3⟩ := hq
    rw [act_neg]
    refine ⟨inc_inv_toL.2 ?_, inc_inv_toL.2 h2⟩
    have hf : f = f' + e := by rw [← h3]; abel
    rw [hf, act_add] at h1
    simpa using h1
  · rintro ⟨v, f, f'⟩ hq ⟨w, g, g'⟩ hq' heq
    simp only [mem_filter, mem_univ, true_and] at hq hq'
    obtain ⟨rfl, hfg⟩ := h.regL v w (-f') (-g') heq
    have : f' = g' := neg_injective hfg
    subst this
    have : f = g := by
      have e1 := hq.2.2; have e2 := hq'.2.2
      rw [← e2] at e1
      exact sub_left_injective e1
    subst this
    rfl
  · intro m hm
    simp only [mem_filter, mem_univ, true_and] at hm
    obtain ⟨v, g, hg⟩ := h.covL u' m hm.2
    refine ⟨(v, -g + e, -g), ?_, ?_⟩
    · simp only [mem_filter, mem_univ, true_and]
      refine ⟨?_, ?_, by abel⟩
      · have : pl.inc ((S.act e).toP (S.p (.inl u))) ((S.act g).toL (S.ℓ v)) := by
          rw [hg]; exact hm.1
        rw [← inc_inv_toP, ← act_neg] at this
        rw [act_add]
        simpa using this
      · have : pl.inc (S.p (.inl u')) ((S.act g).toL (S.ℓ v)) := by rw [hg]; exact hm.2
        rw [← inc_inv_toP, ← act_neg] at this
        exact this
    · simp [hg]

/-- **Lemma 6.2, columns**, for `ι`: `∑_u K(u, f) K(u, f')^{(-1)} = n [ℓ_f = ι(e) ℓ_{f'}] + E̲`. -/
theorem col_eq (α : E5 →+ E5) (h : S.Conds0 α) (f f' : Gen) (e : E5) :
    ∑ u, dc (S.cell u (.inl f)) (S.cell u (.inl f')) e =
      if S.ℓ (.inl f) = (S.act e).toL (S.ℓ (.inl f')) then n + 1 else 1 := by
  rw [← pl.card_points_on (S.ℓ (.inl f)) ((S.act e).toL (S.ℓ (.inl f')))]
  have hsum : ∑ u, dc (S.cell u (.inl f)) (S.cell u (.inl f')) e =
      ((univ : Finset (Orb × (E5 × E5))).filter fun q =>
        pl.inc ((S.act q.2.1).toP (S.p q.1)) (S.ℓ (.inl f)) ∧
        pl.inc ((S.act q.2.2).toP (S.p q.1)) (S.ℓ (.inl f')) ∧ q.2.1 - q.2.2 = e).card := by
    rw [card_filter, Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun u _ => ?_
    have hprod : S.cell u (.inl f) ×ˢ S.cell u (.inl f') = (univ : Finset (E5 × E5)).filter fun q =>
        pl.inc ((S.act q.1).toP (S.p u)) (S.ℓ (.inl f)) ∧
          pl.inc ((S.act q.2).toP (S.p u)) (S.ℓ (.inl f')) := by
      ext q; simp [cell]
    rw [dc, card_filter, hprod, Finset.sum_filter]
    refine Finset.sum_congr rfl fun q _ => ?_
    by_cases h1 : pl.inc ((S.act q.1).toP (S.p u)) (S.ℓ (.inl f)) <;>
      by_cases h2 : pl.inc ((S.act q.2).toP (S.p u)) (S.ℓ (.inl f')) <;> simp [h1, h2]
  rw [hsum]
  refine Finset.card_bij (fun q _ => (S.act q.2.1).toP (S.p q.1)) ?_ ?_ ?_
  · rintro ⟨u, g, g'⟩ hq
    simp only [mem_filter, mem_univ, true_and] at hq ⊢
    obtain ⟨h1, h2, h3⟩ := hq
    refine ⟨h1, ?_⟩
    have hg : g = e + g' := by rw [← h3]; abel
    rw [hg, act_add, Collineation.mul_toP, Equiv.Perm.mul_apply, (S.act e).inc_iff]
    exact h2
  · rintro ⟨u, g, g'⟩ hq ⟨w, k, k'⟩ hq' heq
    simp only [mem_filter, mem_univ, true_and] at hq hq'
    obtain ⟨rfl, rfl⟩ := h.regP u w g k heq
    have : g' = k' := by
      have e1 := hq.2.2; have e2 := hq'.2.2
      rw [← e2] at e1
      exact sub_right_injective e1
    subst this
    rfl
  · intro z hz
    simp only [mem_filter, mem_univ, true_and] at hz
    obtain ⟨u, g, hg⟩ := h.covP f z hz.1
    refine ⟨(u, g, -e + g), ?_, hg⟩
    simp only [mem_filter, mem_univ, true_and]
    refine ⟨by rw [hg]; exact hz.1, ?_, by abel⟩
    have := hz.2
    rw [← inc_inv_toP, ← hg, ← act_neg, ← Equiv.Perm.mul_apply, ← Collineation.mul_toP,
      ← act_add] at this
    exact this

/-- The equivariance `K_{Pu, Qv} = α(K_uv)`. -/
theorem equivariant (α : E5 →+ E5) (hα : IsFpf3 α) (h : S.Conds0 α) (u v : Orb) :
    S.cell (rotR u) (rotR v) = (S.cell u v).image α := by
  have hinv : ∀ e, S.ρ⁻¹ * S.act e * S.ρ = S.act (α (α e)) := by
    intro e
    have := h.conj (α (α e))
    rw [hα.1] at this
    rw [← this]; group
  ext e
  simp only [cell, mem_filter, mem_univ, true_and, mem_image]
  rw [← h.rho_p, ← h.rho_l]
  have key : pl.inc ((S.act e).toP (S.ρ.toP (S.p u))) (S.ρ.toL (S.ℓ v)) ↔
      pl.inc ((S.act (α (α e))).toP (S.p u)) (S.ℓ v) := by
    rw [← hinv, Collineation.mul_toP, Collineation.mul_toP, Equiv.Perm.mul_apply,
      Equiv.Perm.mul_apply, inc_inv_toP]
  rw [key]
  constructor
  · intro hx
    exact ⟨α (α e), hx, hα.1 e⟩
  · rintro ⟨x, hx, rfl⟩
    rw [hα.1]
    exact hx

/-- **From the geometric set-up to `FullConds`.** -/
theorem fullConds_of_setup (hn : n = 26) (α : E5 →+ E5) (hα : IsFpf3 α) (h : S.Conds α) :
    FullConds α S.toFull := by
  subst hn
  refine ⟨h.matrix, fun u v => rfl, h.pencil, h.side, S.equivariant α hα h.toConds0, ?_, ?_⟩
  · intro u u' e
    change ∑ v, dc (S.cell (.inl u) v) (S.cell (.inl u') v) e = _
    rw [S.row_eq α h.toConds0 u u' e]
    by_cases hc : (S.act e).toP (S.p (.inl u)) = S.p (.inl u')
    · have h0 : (S.act e).toP (S.p (.inl u)) = (S.act 0).toP (S.p (.inl u')) := by
        rw [act_zero]; exact hc
      obtain ⟨huu, he⟩ := h.regP _ _ _ _ h0
      rw [if_pos hc, if_pos ⟨Sum.inl.inj huu, he⟩]
    · rw [if_neg hc, if_neg]
      rintro ⟨rfl, rfl⟩
      apply hc; rw [act_zero]; rfl
  · intro f f' e
    change ∑ u, dc (S.cell u (.inl f)) (S.cell u (.inl f')) e = _
    rw [S.col_eq α h.toConds0 f f' e]
    by_cases hc : S.ℓ (.inl f) = (S.act e).toL (S.ℓ (.inl f'))
    · have h0 : (S.act 0).toL (S.ℓ (.inl f)) = (S.act e).toL (S.ℓ (.inl f')) := by
        rw [act_zero]; exact hc
      obtain ⟨hff, he⟩ := h.regL _ _ _ _ h0
      rw [if_pos hc, if_pos ⟨Sum.inl.inj hff, he.symm⟩]
    · rw [if_neg hc, if_neg]
      rintro ⟨rfl, rfl⟩
      apply hc; rw [act_zero]; rfl

end Setup

end Order26.G75
