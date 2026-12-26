import Order26.Geom75

/-!
# Section 6.3: the conditions on `𝒜` from the set-up

`matrix_of` derives the conditions `G75.MatrixConds` on the orbit matrix `𝒜 = (|K_uv|)` of the
general orbits from the other conditions of the set-up (`Setup.Conds0`): the row and column sums
`24` and `𝒜𝒜ᵀ = 𝒜ᵀ𝒜 = 26 I + 22 J` from Lemma 6.2 summed over `e ∈ E` and the cell sizes `1` of
pencils and sides, and the invariance under `ρ` from the equivariance of the cells. Only the
Fano condition mod `3` on the fixed block remains a hypothesis (`Setup.CondsF.fano`).
-/

open Finset
open scoped Classical

namespace Order26.G75

variable {P L : Type*} [Fintype P] [Fintype L] {n : ℕ} {pl : ProjectivePlane P L n}

/-- `∑_e (K K'^{(-1)})(e) = |K| |K'|`. -/
lemma sum_dc (K K' : Finset E5) : ∑ e, dc K K' e = K.card * K'.card := by
  rw [← card_product]
  unfold dc
  exact (card_eq_sum_card_fiberwise (f := fun p : E5 × E5 => p.1 - p.2) (t := univ)
    (fun _ _ => mem_univ _)).symm

lemma sum_ite_count (c : E5 → Prop) [DecidablePred c] (m : ℕ) :
    ∑ e, (if c e then m + 1 else 1) = 25 + m * (univ.filter c).card := by
  rw [Finset.sum_ite, sum_const, sum_const, smul_eq_mul, smul_eq_mul, mul_one]
  have h := Finset.card_filter_add_card_filter_not (s := (univ : Finset E5)) (p := c)
  rw [card_univ] at h
  have h25 : Fintype.card E5 = 25 := rfl
  rw [h25] at h
  zify at h ⊢
  linear_combination h

namespace Setup

variable (S : Setup pl)

/-- The lines through a general point `p_u`: `∑_v |K_uv| = n + 1`. -/
theorem row_card (α : E5 →+ E5) (h : S.Conds0 α) (u : Gen) :
    ∑ v, (S.cell (.inl u) v).card = n + 1 := by
  rw [← pl.card_through (S.p (.inl u))]
  have hsum : ∑ v, (S.cell (.inl u) v).card =
      ((univ : Finset (Orb × E5)).filter fun q =>
        pl.inc ((S.act q.2).toP (S.p (.inl u))) (S.ℓ q.1)).card := by
    rw [card_filter, Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun v _ => ?_
    rw [cell, card_filter]
  rw [hsum]
  refine Finset.card_bij (fun q _ => (S.act (-q.2)).toL (S.ℓ q.1)) ?_ ?_ ?_
  · rintro ⟨v, f⟩ hq
    simp only [mem_filter, mem_univ, true_and] at hq ⊢
    rw [act_neg]
    exact inc_inv_toL.2 hq
  · rintro ⟨v, f⟩ _ ⟨w, g⟩ _ heq
    obtain ⟨rfl, hfg⟩ := h.regL v w (-f) (-g) heq
    rw [neg_injective hfg]
  · intro m hm
    simp only [mem_filter, mem_univ, true_and] at hm
    obtain ⟨v, g, hg⟩ := h.covL u m hm
    refine ⟨(v, -g), ?_, by simp [hg]⟩
    simp only [mem_filter, mem_univ, true_and]
    have : pl.inc (S.p (.inl u)) ((S.act g).toL (S.ℓ v)) := by rw [hg]; exact hm
    rw [← inc_inv_toP, ← act_neg] at this
    exact this

/-- The points of a general line `ℓ_f`: `∑_u |K_uf| = n + 1`. -/
theorem col_card (α : E5 →+ E5) (h : S.Conds0 α) (f : Gen) :
    ∑ u, (S.cell u (.inl f)).card = n + 1 := by
  rw [← pl.card_on_line (S.ℓ (.inl f))]
  have hsum : ∑ u, (S.cell u (.inl f)).card =
      ((univ : Finset (Orb × E5)).filter fun q =>
        pl.inc ((S.act q.2).toP (S.p q.1)) (S.ℓ (.inl f))).card := by
    rw [card_filter, Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun u _ => ?_
    rw [cell, card_filter]
  rw [hsum]
  refine Finset.card_bij (fun q _ => (S.act q.2).toP (S.p q.1)) ?_ ?_ ?_
  · rintro ⟨u, g⟩ hq
    simp only [mem_filter, mem_univ, true_and] at hq ⊢
    exact hq
  · rintro ⟨u, g⟩ _ ⟨w, k⟩ _ heq
    obtain ⟨rfl, rfl⟩ := h.regP u w g k heq
    rfl
  · intro z hz
    simp only [mem_filter, mem_univ, true_and] at hz
    obtain ⟨u, g, hg⟩ := h.covP f z hz
    refine ⟨(u, g), ?_, hg⟩
    simp only [mem_filter, mem_univ, true_and]
    rw [hg]; exact hz

/-- **The conditions on `𝒜`** (Section 6.3), except the Fano condition mod `3`, follow from the
set-up. -/
theorem matrix_of (hn : n = 26) (α : E5 →+ E5) (hα : IsFpf3 α) (h : S.Conds0 α)
    (hfano : ∃ M : Fin 7 → Fin 7 → ℕ, (∀ i j, M i j ≤ 1) ∧
      (∀ i i', ∑ j, M i j * M i' j = if i = i' then 3 else 1) ∧
      ∀ i j, S.toFull.A (.inl i) (.inl j) % 3 = M i j) :
    MatrixConds S.toFull.A := by
  subst hn
  have h3 : Fintype.card (ZMod 3) = 3 := ZMod.card 3
  refine ⟨fun u => ?_, fun v => ?_, fun u u' => ?_, fun v v' => ?_, fun u v => ?_, hfano⟩
  · have := S.row_card α h u
    rw [Fintype.sum_sum_type] at this
    simp only [h.pencil, sum_const, card_univ, h3, smul_eq_mul, mul_one] at this
    show ∑ v, (S.cell (.inl u) (.inl v)).card = 24
    omega
  · have := S.col_card α h v
    rw [Fintype.sum_sum_type] at this
    simp only [h.side, sum_const, card_univ, h3, smul_eq_mul, mul_one] at this
    show ∑ u, (S.cell (.inl u) (.inl v)).card = 24
    omega
  · show ∑ v, (S.cell (.inl u) (.inl v)).card * (S.cell (.inl u') (.inl v)).card = _
    have hr : ∑ e, ∑ v, dc (S.cell (.inl u) v) (S.cell (.inl u') v) e =
        ∑ e, (if (S.act e).toP (S.p (.inl u)) = S.p (.inl u') then 26 + 1 else 1) :=
      Finset.sum_congr rfl fun e _ => S.row_eq α h u u' e
    rw [Finset.sum_comm] at hr
    simp only [sum_dc] at hr
    rw [Fintype.sum_sum_type] at hr
    simp only [h.pencil, mul_one, sum_const, card_univ, h3, smul_eq_mul] at hr
    rw [sum_ite_count] at hr
    have hc : (univ.filter fun e => (S.act e).toP (S.p (.inl u)) = S.p (.inl u')).card =
        if u = u' then 1 else 0 := by
      by_cases huu : u = u'
      · subst huu
        rw [if_pos rfl, card_eq_one]
        refine ⟨0, ?_⟩
        ext e
        simp only [mem_filter, mem_univ, true_and, mem_singleton]
        constructor
        · intro he
          have h0 : (S.act e).toP (S.p (.inl u)) = (S.act 0).toP (S.p (.inl u)) := by
            rw [act_zero]; exact he
          exact (h.regP _ _ _ _ h0).2
        · rintro rfl
          rw [act_zero]; rfl
      · rw [if_neg huu, card_eq_zero, filter_eq_empty_iff]
        intro e _ he
        have h0 : (S.act e).toP (S.p (.inl u)) = (S.act 0).toP (S.p (.inl u')) := by
          rw [act_zero]; exact he
        exact huu (Sum.inl.inj (h.regP _ _ _ _ h0).1)
    rw [hc] at hr
    split_ifs at hr ⊢ <;> omega
  · show ∑ u, (S.cell (.inl u) (.inl v)).card * (S.cell (.inl u) (.inl v')).card = _
    have hr : ∑ e, ∑ u, dc (S.cell u (.inl v)) (S.cell u (.inl v')) e =
        ∑ e, (if S.ℓ (.inl v) = (S.act e).toL (S.ℓ (.inl v')) then 26 + 1 else 1) :=
      Finset.sum_congr rfl fun e _ => S.col_eq α h v v' e
    rw [Finset.sum_comm] at hr
    simp only [sum_dc] at hr
    rw [Fintype.sum_sum_type] at hr
    simp only [h.side, mul_one, sum_const, card_univ, h3, smul_eq_mul] at hr
    rw [sum_ite_count] at hr
    have hc : (univ.filter fun e => S.ℓ (.inl v) = (S.act e).toL (S.ℓ (.inl v'))).card =
        if v = v' then 1 else 0 := by
      by_cases hvv : v = v'
      · subst hvv
        rw [if_pos rfl, card_eq_one]
        refine ⟨0, ?_⟩
        ext e
        simp only [mem_filter, mem_univ, true_and, mem_singleton]
        constructor
        · intro he
          have h0 : (S.act 0).toL (S.ℓ (.inl v)) = (S.act e).toL (S.ℓ (.inl v)) := by
            rw [act_zero]; exact he
          exact (h.regL _ _ _ _ h0).2.symm
        · rintro rfl
          rw [act_zero]; rfl
      · rw [if_neg hvv, card_eq_zero, filter_eq_empty_iff]
        intro e _ he
        have h0 : (S.act 0).toL (S.ℓ (.inl v)) = (S.act e).toL (S.ℓ (.inl v')) := by
          rw [act_zero]; exact he
        exact hvv (Sum.inl.inj (h.regL _ _ _ _ h0).1)
    rw [hc] at hr
    split_ifs at hr ⊢ <;> omega
  · show (S.cell (rotR (.inl u)) (rotR (.inl v))).card = (S.cell (.inl u) (.inl v)).card
    rw [S.equivariant α hα h]
    exact card_image_of_injective _ (Function.LeftInverse.injective (g := fun x => α (α x)) hα.1)

/-- The hypotheses on the set-up with only the Fano condition mod `3` on `𝒜`. -/
structure CondsF (α : E5 →+ E5) extends S.Conds0 α : Prop where
  fano : ∃ M : Fin 7 → Fin 7 → ℕ, (∀ i j, M i j ≤ 1) ∧
    (∀ i i', ∑ j, M i j * M i' j = if i = i' then 3 else 1) ∧
    ∀ i j, (S.cell (.inl (.inl i)) (.inl (.inl j))).card % 3 = M i j

theorem conds_of_condsF (hn : n = 26) (α : E5 →+ E5) (hα : IsFpf3 α) (h : S.CondsF α) :
    S.Conds α :=
  { h.toConds0 with matrix := S.matrix_of hn α hα h.toConds0 h.fano }

end Setup

end Order26.G75
