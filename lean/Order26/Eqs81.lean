import Order26.Lemma52

/-!
# Lemma 5.2 (2): the values `a(O, ℓ)` for all lines and points, and the ten equations
-/

open Finset
open scoped Classical

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

namespace Order26

lemma eps_d (cyc : Bool) (C d : ZMod 3) : S81.eps cyc C (C + d) = S81.eps cyc 0 d := by
  unfold S81.eps
  simp only [add_right_inj, zero_add]

variable {P L : Type*} [Fintype P] [Fintype L] {pl : ProjectivePlane P L 26}

open Collineation

namespace E81

variable {S : Subgroup (Collineation pl)} {z : Collineation pl} {c : P} {a : L}
  (E : E81 S z c a)

/-! ### Values on lines -/

lemma AA_inter {m : L} (hma : m ≠ a) (d : ZMod 3) :
    ((E.AA d).filter fun q => pl.inc q m).card = if E.Y.cL m = d then 1 else 0 := by
  obtain ⟨R, ⟨hRm, hRa⟩, hu⟩ := pl.point_on m a hma
  rw [E.Y.cL_eq hma hRa hRm]
  split_ifs with hd
  · rw [card_eq_one]
    refine ⟨R, ?_⟩
    ext q
    simp only [AA, mem_filter, mem_univ, true_and, mem_singleton]
    constructor
    · rintro ⟨⟨hqa, -⟩, hqm⟩
      exact hu q ⟨hqm, hqa⟩
    · rintro rfl
      exact ⟨⟨hRa, hd⟩, hRm⟩
  · rw [card_eq_zero, filter_eq_empty_iff]
    intro q hq hqm
    simp only [AA, mem_filter, mem_univ, true_and] at hq
    exact hd (by rw [← hu q ⟨hqm, hq.1⟩]; exact hq.2)

lemma AA_on_a (d : ZMod 3) : ((E.AA d).filter fun q => pl.inc q a).card = 9 := by
  rw [filter_true_of_mem (fun q hq => (mem_filter.1 hq).2.1), E.card_AA]

lemma WW_on_a (k : ZMod 3) : ((E.WW k).filter fun q => pl.inc q a).card = 0 := by
  rw [card_eq_zero, filter_eq_empty_iff]
  intro q hq
  exact (omega_sub (mem_filter.1 hq).1).2

lemma RR_on_a (i : Fin 8) (s : ZMod 3) : ((E.RR i s).filter fun q => pl.inc q a).card = 0 := by
  rw [card_eq_zero, filter_eq_empty_iff]
  intro q hq
  exact E.reg_na (mem_filter.1 hq).1

lemma WW_pencil {m : L} (hcm : pl.inc c m) (k : ZMod 3) :
    ((E.WW k).filter fun q => pl.inc q m).card = if E.Y.cL m = k then 1 else 0 := by
  obtain ⟨ω0, hω0⟩ := card_eq_one.1 (omega_on_pencil E.hF hcm (E.Y.ne_a hcm))
  have hω0m : ω0 ∈ (Omega pl S c a).filter fun q => pl.inc q m := by
    rw [hω0]; exact mem_singleton_self _
  rw [mem_filter] at hω0m
  have hcl : E.Y.cL m = E.Y.cP ω0 := E.Y.cL_pencil hcm (omega_sub hω0m.1).1 hω0m.2
  have e : (E.WW k).filter (fun q => pl.inc q m) =
      ((Omega pl S c a).filter fun q => pl.inc q m).filter fun q => E.Y.cP q = k := by
    ext q
    simp only [WW, mem_filter]
    tauto
  rw [e, hω0, filter_singleton, hcl]
  split_ifs <;> simp

lemma RR_pencil {m : L} (hcm : pl.inc c m) (i : Fin 8) (s : ZMod 3) :
    ((E.RR i s).filter fun q => pl.inc q m).card = if E.Y.cL m = s then 3 else 0 := by
  have hall : ∀ q ∈ orbP S (E.p i), pl.inc q m → E.Y.cP q = E.Y.cL m := fun q hq hqm =>
    (E.Y.cL_pencil hcm (E.reg_ne hq) hqm).symm
  split_ifs with hs
  · rw [← pencil_inter_R E.hF E.hS E.hp i hcm]
    congr 1
    ext q
    simp only [RR, mem_filter]
    constructor
    · rintro ⟨⟨hq, -⟩, hqm⟩
      exact ⟨hq, hqm⟩
    · rintro ⟨hq, hqm⟩
      exact ⟨⟨hq, (hall q hq hqm).trans hs⟩, hqm⟩
  · rw [card_eq_zero, filter_eq_empty_iff]
    intro q hq hqm
    simp only [RR, mem_filter] at hq
    exact hs ((hall q hq.1 hqm).symm.trans hq.2)

lemma WW_lam {f : L} (hf : f ∈ Lambda pl S c a) (k : ZMod 3) :
    ((E.WW k).filter fun q => pl.inc q f).card =
      2 * (if E.Y.cL f = k then 1 else 0) + 3 * epsN E.cyc (E.Y.cL f) k := by
  have h := E.hsplit f hf k
  have e : (E.WW k).filter (fun q => pl.inc q f) =
      (Omega pl S c a).filter fun q => pl.inc q f ∧ E.Y.cP q = k := by
    ext q
    simp only [WW, mem_filter]
    tauto
  rw [e]
  rw [← epsN_cast] at h
  unfold S81.ind at h
  by_cases hk : k = E.Y.cL f
  · rw [if_pos hk] at h
    rw [if_pos hk.symm]
    omega
  · rw [if_neg hk] at h
    rw [if_neg (Ne.symm hk)]
    omega

lemma RR_lam {f : L} (hf : f ∈ Lambda pl S c a) (i : Fin 8) (s : ZMod 3) :
    ((E.RR i s).filter fun q => pl.inc q f).card = 3 * E.kap i (E.Y.cL f - s) :=
  E.inter_RR_LL (mem_filter.2 ⟨hf, rfl⟩) i s

lemma RR_T {m : L} {j : Fin 8} (hm : m ∈ orbL S (E.ℓ j)) (i : Fin 8) (s : ZMod 3) :
    ((E.RR i s).filter fun q => pl.inc q m).card = E.bb i j (E.Y.cL m - s) :=
  E.inter_RR_TT (mem_filter.2 ⟨hm, rfl⟩) i s

/-! ### Values at points -/

lemma PP_through {q : P} (hq : q ≠ c) (k : ZMod 3) :
    ((E.PP k).filter fun m => pl.inc q m).card = if E.Y.cP q = k then 1 else 0 := by
  obtain ⟨m0, ⟨hcm0, hqm0⟩, hu⟩ := pl.line_through c q (Ne.symm hq)
  rw [← E.Y.cL_pencil hcm0 hq hqm0]
  split_ifs with hk
  · rw [card_eq_one]
    refine ⟨m0, ?_⟩
    ext m
    simp only [PP, mem_filter, mem_univ, true_and, mem_singleton]
    constructor
    · rintro ⟨⟨hcm, -⟩, hqm⟩
      exact hu m ⟨hcm, hqm⟩
    · rintro rfl
      exact ⟨⟨hcm0, hk⟩, hqm0⟩
  · rw [card_eq_zero, filter_eq_empty_iff]
    intro m hm hqm
    simp only [PP, mem_filter, mem_univ, true_and] at hm
    exact hk (by rw [← hu m ⟨hm.1, hqm⟩]; exact hm.2)

lemma PP_c (k : ZMod 3) : ((E.PP k).filter fun m => pl.inc c m).card = 9 := by
  rw [filter_true_of_mem (fun m hm => (mem_filter.1 hm).2.1), E.card_PP]

lemma LL_c (k : ZMod 3) : ((E.LL k).filter fun m => pl.inc c m).card = 0 := by
  rw [card_eq_zero, filter_eq_empty_iff]
  intro m hm
  exact (lambda_sub (mem_filter.1 hm).1).2

lemma LL_onA {R : P} (hR : pl.inc R a) (k : ZMod 3) :
    ((E.LL k).filter fun m => pl.inc R m).card = if E.Y.cP R = k then 1 else 0 := by
  obtain ⟨f0, hf0⟩ := card_eq_one.1 (lambda_on_point E.hF hR)
  have hf0m : f0 ∈ (Lambda pl S c a).filter fun m => pl.inc R m := by
    rw [hf0]; exact mem_singleton_self _
  rw [mem_filter] at hf0m
  have hcl : E.Y.cL f0 = E.Y.cP R := by
    rw [E.Y.cL_eq (lambda_sub hf0m.1).1 hR hf0m.2, E.Y.cP_on hR]
  have e : (E.LL k).filter (fun m => pl.inc R m) =
      ((Lambda pl S c a).filter fun m => pl.inc R m).filter fun m => E.Y.cL m = k := by
    ext m
    simp only [LL, mem_filter]
    tauto
  rw [e, hf0, filter_singleton, hcl]
  split_ifs <;> simp

lemma LL_omega {ω : P} (hω : ω ∈ Omega pl S c a) (k : ZMod 3) :
    ((E.LL k).filter fun m => pl.inc ω m).card =
      2 * (if k = E.Y.cP ω then 1 else 0) + 3 * epsN E.cyc k (E.Y.cP ω) := by
  obtain ⟨f0, hf0⟩ := card_pos.1 (by rw [card_lambda E.hF]; norm_num)
  have h1 := E.Y.n_eq hf0 (k := E.Y.cP ω) (d := E.Y.cP ω - k) hω rfl
  rw [sub_sub_cancel] at h1
  unfold LL
  rw [h1]
  unfold Sig.MM
  have h := E.hsplit f0 hf0 (E.Y.cL f0 + (E.Y.cP ω - k))
  rw [eps_d] at h
  have e2 : S81.eps E.cyc k (E.Y.cP ω) = S81.eps E.cyc 0 (E.Y.cP ω - k) := by
    rw [← eps_d E.cyc k, add_sub_cancel]
  rw [← e2, ← epsN_cast] at h
  unfold S81.ind at h
  by_cases hk : k = E.Y.cP ω
  · rw [if_pos (by rw [hk, sub_self, add_zero])] at h
    rw [if_pos hk]
    omega
  · rw [if_neg (fun e => hk (by linear_combination -e))] at h
    rw [if_neg hk]
    omega

/-! ### The equations at `p0_i` -/

lemma p0_notin_W (i : Fin 8) (k : ZMod 3) : E.p0 i ∉ E.WW k := fun h =>
  E.reg_nom (E.hp0 i) (mem_filter.1 h).1

lemma p0_notin_A (i : Fin 8) (k : ZMod 3) : E.p0 i ∉ E.AA k := fun h =>
  E.reg_na (E.hp0 i) (mem_filter.1 h).2.1

/-- **`∑_j b_ij(d) = 9 - [0 = d] - κ_i(d)`**. -/
theorem eq7 (i : Fin 8) (d : ZMod 3) :
    ∑ j, (E.bb i j d : ℤ) = 9 - S81.ind (0 = d) - E.kap i d := by
  have hq := E.hp0 i
  have h := E.orb_at (E.AA d) 9 (fun k => if k = d then 1 else 0) (fun k => if k = d then 1 else 0)
    (fun _ k => if k = d then 1 else 0) (E.AA_on_a d)
    (fun m hcm => E.AA_inter (E.Y.ne_a hcm) d) (fun m hm => E.AA_inter (lambda_sub hm).1 d)
    (fun j m hm => E.AA_inter (E.regL_ne hm) d) (E.p0 i)
  simp only [if_neg (E.reg_na hq), if_neg (E.p0_notin_A i d), E.PP_through (E.reg_ne hq), E.hp0c,
    E.kap_through hq, E.b_through hq, sub_zero, E.card_AA, mul_ite, mul_one, mul_zero,
    sum_ite_eq', sum_ite_eq, mem_univ, if_true, zero_mul, zero_add, add_zero] at h
  rw [← Nat.cast_sum]
  unfold S81.ind
  split_ifs at h ⊢ <;> omega

/-- **`∑_{j,d} b_ij(d)² = 50 - 3 ∑_c κ_i(c)²`**. -/
theorem eq8 (i : Fin 8) :
    ∑ j, ∑ d, (E.bb i j d : ℤ) ^ 2 = 50 - 3 * ∑ c, (E.kap i c : ℤ) ^ 2 := by
  have hq := E.hp0 i
  have hin : E.p0 i ∈ E.RR i 0 := mem_filter.2 ⟨hq, E.hp0c i⟩
  have h := E.orb_at (E.RR i 0) 0 (fun k => if k = 0 then 3 else 0)
    (fun k => 3 * E.kap i (k - 0)) (fun j k => E.bb i j (k - 0)) (E.RR_on_a i 0)
    (fun m hcm => E.RR_pencil hcm i 0) (fun m hm => E.RR_lam hm i 0)
    (fun j m hm => E.RR_T hm i 0) (E.p0 i)
  simp only [if_neg (E.reg_na hq), if_pos hin, E.PP_through (E.reg_ne hq), E.hp0c,
    E.kap_through hq, E.b_through hq, sub_zero, E.card_RR, ite_mul, one_mul, zero_mul,
    sum_ite_eq, mem_univ, if_true, zero_add] at h
  have e1 : ∑ k, E.kap i k * (3 * E.kap i k) = 3 * ∑ k, E.kap i k ^ 2 := by
    rw [mul_sum]; exact sum_congr rfl fun k _ => by ring
  have e2 : ∑ j, ∑ k, E.bb i j k * E.bb i j k = ∑ j, ∑ k, E.bb i j k ^ 2 :=
    sum_congr rfl fun j _ => sum_congr rfl fun k _ => by ring
  rw [e1, e2] at h
  have c1 : ∑ j, ∑ d, (E.bb i j d : ℤ) ^ 2 = ((∑ j, ∑ d, E.bb i j d ^ 2 : ℕ) : ℤ) := by push_cast; rfl
  have c2 : ∑ c, (E.kap i c : ℤ) ^ 2 = ((∑ c, E.kap i c ^ 2 : ℕ) : ℤ) := by push_cast; rfl
  rw [c1, c2]
  omega

lemma sum_ii (u v : ZMod 3) :
    ∑ k, (if u = k then 1 else 0) * (if k = v then 1 else 0) = if u = v then 1 else 0 := by
  simp only [ite_mul, one_mul, zero_mul, sum_ite_eq, mem_univ, if_true]

/-- **`∑_j b_ij(d) η_j(c - d) = 9 - [0 = c] - 2κ_i(c) - 3 ∑_c' e(c', c) κ_i(c')`**. -/
theorem eq9 (i : Fin 8) (w : ZMod 3) :
    ∑ j, ∑ d, (E.bb i j d : ℤ) * E.eta j (w - d) =
      9 - S81.ind (0 = w) - 2 * E.kap i w - 3 * ∑ c', S81.eps E.cyc c' w * E.kap i c' := by
  have hq := E.hp0 i
  have h := E.orb_at (E.WW w) 0 (fun k => if k = w then 1 else 0)
    (fun k => 2 * (if k = w then 1 else 0) + 3 * epsN E.cyc k w) (fun j k => E.eta j (w - k))
    (E.WW_on_a w) (fun m hcm => E.WW_pencil hcm w) (fun m hm => E.WW_lam hm w)
    (fun j m hm => E.eta_inter hm w) (E.p0 i)
  simp only [if_neg (E.reg_na hq), if_neg (E.p0_notin_W i w), E.PP_through (E.reg_ne hq), E.hp0c,
    E.kap_through hq, E.b_through hq, sub_zero, E.card_WW, zero_mul, zero_add, add_zero,
    sum_ii] at h
  have e1 : ∑ k, E.kap i k * (2 * (if k = w then 1 else 0) + 3 * epsN E.cyc k w) =
      2 * E.kap i w + 3 * ∑ k, epsN E.cyc k w * E.kap i k := by
    have : ∀ k, E.kap i k * (2 * (if k = w then 1 else 0) + 3 * epsN E.cyc k w) =
        (if k = w then 2 * E.kap i k else 0) + 3 * (epsN E.cyc k w * E.kap i k) := fun k => by
      split_ifs <;> ring
    rw [sum_congr rfl fun k _ => this k, sum_add_distrib, sum_ite_eq', if_pos (mem_univ _),
      ← mul_sum]
  rw [e1] at h
  have c1 : ∑ j, ∑ d, (E.bb i j d : ℤ) * E.eta j (w - d) =
      ((∑ j, ∑ d, E.bb i j d * E.eta j (w - d) : ℕ) : ℤ) := by push_cast; rfl
  have c2 : ∑ c', S81.eps E.cyc c' w * E.kap i c' =
      ((∑ c', epsN E.cyc c' w * E.kap i c' : ℕ) : ℤ) := by
    push_cast; simp only [epsN_cast]
  rw [c1, c2]
  unfold S81.ind
  split_ifs at h ⊢ <;> omega

/-- **`∑_{j,d} b_ij(d) b_i'j(d - s) = 27 - 3[s = 0] - 3 ∑_c κ_i(c) κ_i'(c - s)`** (`i ≠ i'`). -/
theorem eq10 (i i' : Fin 8) (s : ZMod 3) (hii : i ≠ i') :
    ∑ j, ∑ d, (E.bb i j d : ℤ) * E.bb i' j (d - s) =
      27 - 3 * S81.ind (s = 0) - 3 * ∑ c, (E.kap i c : ℤ) * E.kap i' (c - s) := by
  have hq := E.hp0 i
  have hnin : E.p0 i ∉ E.RR i' s := fun h =>
    hii ((E.orbP_iff hq i').1 (mem_filter.1 h).1).symm
  have h := E.orb_at (E.RR i' s) 0 (fun k => if k = s then 3 else 0)
    (fun k => 3 * E.kap i' (k - s)) (fun j k => E.bb i' j (k - s)) (E.RR_on_a i' s)
    (fun m hcm => E.RR_pencil hcm i' s) (fun m hm => E.RR_lam hm i' s)
    (fun j m hm => E.RR_T hm i' s) (E.p0 i)
  simp only [if_neg (E.reg_na hq), if_neg hnin, E.PP_through (E.reg_ne hq), E.hp0c,
    E.kap_through hq, E.b_through hq, sub_zero, E.card_RR, ite_mul, one_mul, zero_mul,
    sum_ite_eq, mem_univ, if_true, zero_add, add_zero] at h
  have e1 : ∑ k, E.kap i k * (3 * E.kap i' (k - s)) = 3 * ∑ k, E.kap i k * E.kap i' (k - s) := by
    rw [mul_sum]; exact sum_congr rfl fun k _ => by ring
  rw [e1] at h
  have c1 : ∑ j, ∑ d, (E.bb i j d : ℤ) * E.bb i' j (d - s) =
      ((∑ j, ∑ d, E.bb i j d * E.bb i' j (d - s) : ℕ) : ℤ) := by push_cast; rfl
  have c2 : ∑ c, (E.kap i c : ℤ) * E.kap i' (c - s) =
      ((∑ c, E.kap i c * E.kap i' (c - s) : ℕ) : ℤ) := by push_cast; rfl
  rw [c1, c2]
  unfold S81.ind
  by_cases hs : s = 0
  · subst hs; simp only [eq_self_iff_true, if_true] at h ⊢; omega
  · rw [if_neg (Ne.symm hs)] at h; rw [if_neg hs]; omega

/-! ### The equations at a point of `W^c` -/

lemma mid1 (cyc : Bool) (w w' : ZMod 3) :
    ∑ k, (2 * (if k = w then 1 else 0) + 3 * epsN cyc k w) *
      (2 * (if k = w' then 1 else 0) + 3 * epsN cyc k w') =
      if w = w' then 4 + 9 * ∑ k, epsN cyc k w else 6 * (epsN cyc w w' + epsN cyc w' w) := by
  revert w w'; cases cyc <;> decide

lemma mid2 (cyc : Bool) (w w' : ZMod 3) :
    ∑ k, (2 * (if w = k then 1 else 0) + 3 * epsN cyc w k) *
      (2 * (if w' = k then 1 else 0) + 3 * epsN cyc w' k) =
      if w = w' then 4 + 9 * ∑ k, epsN cyc w k else 6 * (epsN cyc w w' + epsN cyc w' w) := by
  revert w w'; cases cyc <;> decide

lemma exists_W (w : ZMod 3) : ∃ ω, ω ∈ E.WW w :=
  card_pos.1 (by rw [E.card_WW]; norm_num)

lemma exists_LL (w : ZMod 3) : ∃ f, f ∈ E.LL w :=
  card_pos.1 (by rw [E.card_LL]; norm_num)

/-- **`∑_j η_j(c - d) = 3 - [d = c] - e(d, c)`**. -/
theorem eq4 (d w : ZMod 3) :
    ∑ j, (E.eta j (w - d) : ℤ) = 3 - S81.ind (d = w) - S81.eps E.cyc d w := by
  obtain ⟨ω, hω⟩ := E.exists_W w
  have hω' := mem_filter.1 hω
  have hωa : ¬ pl.inc ω a := (omega_sub hω'.1).2
  have hnin : ω ∉ E.AA d := fun h => hωa (mem_filter.1 h).2.1
  have h := E.orb_at (E.AA d) 9 (fun k => if k = d then 1 else 0) (fun k => if k = d then 1 else 0)
    (fun _ k => if k = d then 1 else 0) (E.AA_on_a d)
    (fun m hcm => E.AA_inter (E.Y.ne_a hcm) d) (fun m hm => E.AA_inter (lambda_sub hm).1 d)
    (fun j m hm => E.AA_inter (E.regL_ne hm) d) ω
  simp only [if_neg hωa, if_neg hnin, E.PP_through (omega_sub hω'.1).1, E.LL_omega hω'.1,
    E.TT_through_W hω, hω'.2, E.card_AA, zero_mul, zero_add, add_zero, sum_ii, mul_ite,
    mul_one, mul_zero, sum_ite_eq', mem_univ, if_true] at h
  rw [← mul_sum] at h
  rw [← Nat.cast_sum, ← epsN_cast]
  unfold S81.ind
  by_cases hd : d = w
  · subst hd
    simp only [if_true, epsN_self] at h ⊢
    omega
  · simp only [hd, Ne.symm hd, if_false] at h ⊢
    omega

/-- **`∑_{d,j} η_j(c - d)² = 10 - 3 ∑_d e(d, c)`**. -/
theorem eq5 (w : ZMod 3) :
    ∑ d, ∑ j, (E.eta j (w - d) : ℤ) ^ 2 = 10 - 3 * ∑ d, S81.eps E.cyc d w := by
  obtain ⟨ω, hω⟩ := E.exists_W w
  have hω' := mem_filter.1 hω
  have hωa : ¬ pl.inc ω a := (omega_sub hω'.1).2
  have h := E.orb_at (E.WW w) 0 (fun k => if k = w then 1 else 0)
    (fun k => 2 * (if k = w then 1 else 0) + 3 * epsN E.cyc k w) (fun j k => E.eta j (w - k))
    (E.WW_on_a w) (fun m hcm => E.WW_pencil hcm w) (fun m hm => E.WW_lam hm w)
    (fun j m hm => E.eta_inter hm w) ω
  simp only [if_neg hωa, if_pos hω, E.PP_through (omega_sub hω'.1).1, E.LL_omega hω'.1,
    E.TT_through_W hω, hω'.2, E.card_WW, zero_mul, zero_add, sum_ii, mid1, eq_self_iff_true, if_true] at h
  have e1 : ∑ j, ∑ k, 3 * E.eta j (w - k) * E.eta j (w - k) =
      3 * ∑ d, ∑ j, E.eta j (w - d) ^ 2 := by
    rw [sum_comm, mul_sum]
    exact sum_congr rfl fun k _ => by rw [mul_sum]; exact sum_congr rfl fun j _ => by ring
  rw [e1] at h
  have c1 : ∑ d, ∑ j, (E.eta j (w - d) : ℤ) ^ 2 = ((∑ d, ∑ j, E.eta j (w - d) ^ 2 : ℕ) : ℤ) := by
    push_cast; rfl
  have c2 : ∑ d, S81.eps E.cyc d w = ((∑ d, epsN E.cyc d w : ℕ) : ℤ) := by
    push_cast; simp only [epsN_cast]
  rw [c1, c2]
  omega

/-- **`∑_{d,j} η_j(c - d) η_j(c' - d) = 3 - 2(e(c, c') + e(c', c))`** (`c ≠ c'`). -/
theorem eq6 (w w' : ZMod 3) (hw : w ≠ w') :
    ∑ d, ∑ j, (E.eta j (w - d) : ℤ) * E.eta j (w' - d) =
      3 - 2 * (S81.eps E.cyc w w' + S81.eps E.cyc w' w) := by
  obtain ⟨ω, hω⟩ := E.exists_W w
  have hω' := mem_filter.1 hω
  have hωa : ¬ pl.inc ω a := (omega_sub hω'.1).2
  have hnin : ω ∉ E.WW w' := fun h => hw (hω'.2.symm.trans (mem_filter.1 h).2)
  have h := E.orb_at (E.WW w') 0 (fun k => if k = w' then 1 else 0)
    (fun k => 2 * (if k = w' then 1 else 0) + 3 * epsN E.cyc k w') (fun j k => E.eta j (w' - k))
    (E.WW_on_a w') (fun m hcm => E.WW_pencil hcm w') (fun m hm => E.WW_lam hm w')
    (fun j m hm => E.eta_inter hm w') ω
  simp only [if_neg hωa, if_neg hnin, E.PP_through (omega_sub hω'.1).1, E.LL_omega hω'.1,
    E.TT_through_W hω, hω'.2, E.card_WW, zero_mul, zero_add, add_zero, sum_ii, mid1,
    if_neg hw] at h
  have e1 : ∑ j, ∑ k, 3 * E.eta j (w - k) * E.eta j (w' - k) =
      3 * ∑ d, ∑ j, E.eta j (w - d) * E.eta j (w' - d) := by
    rw [sum_comm, mul_sum]
    exact sum_congr rfl fun k _ => by rw [mul_sum]; exact sum_congr rfl fun j _ => by ring
  rw [e1] at h
  have c1 : ∑ d, ∑ j, (E.eta j (w - d) : ℤ) * E.eta j (w' - d) =
      ((∑ d, ∑ j, E.eta j (w - d) * E.eta j (w' - d) : ℕ) : ℤ) := by push_cast; rfl
  rw [c1, ← epsN_cast, ← epsN_cast]
  omega

/-! ### The dual equations on a line of `Λ^c` -/

/-- **`∑_i κ_i(c - t) = 3 - [t = c] - e(c, t)`**. -/
theorem eq1 (t w : ZMod 3) :
    ∑ i, (E.kap i (w - t) : ℤ) = 3 - S81.ind (t = w) - S81.eps E.cyc w t := by
  obtain ⟨f, hf⟩ := E.exists_LL w
  have hf' := mem_filter.1 hf
  have hcf : ¬ pl.inc c f := (lambda_sub hf'.1).2
  have hnin : f ∉ E.PP t := fun h => hcf (mem_filter.1 h).2.1
  have h := E.orb_on (E.PP t) 9 (fun k => if k = t then 1 else 0) (fun k => if k = t then 1 else 0)
    (fun _ k => if k = t then 1 else 0) (E.PP_c t)
    (fun q hqa => E.PP_through (fun e => E.hF.nonInc (e ▸ hqa)) t)
    (fun q hq => E.PP_through (omega_sub hq).1 t) (fun i q hq => E.PP_through (E.reg_ne hq) t) f
  simp only [if_neg hcf, if_neg hnin, E.AA_inter (lambda_sub hf'.1).1, E.WW_lam hf'.1,
    E.RR_lam hf'.1, hf'.2, E.card_PP, zero_mul, zero_add, add_zero, sum_ii, mul_ite,
    mul_one, mul_zero, sum_ite_eq', mem_univ, if_true] at h
  rw [← mul_sum] at h
  rw [← Nat.cast_sum, ← epsN_cast]
  unfold S81.ind
  by_cases ht : t = w
  · subst ht
    simp only [if_true, epsN_self] at h ⊢
    omega
  · simp only [ht, Ne.symm ht, if_false] at h ⊢
    omega

/-- **`∑_{t,i} κ_i(c - t)² = 10 - 3 ∑_d e(c, d)`**. -/
theorem eq2 (w : ZMod 3) :
    ∑ t, ∑ i, (E.kap i (w - t) : ℤ) ^ 2 = 10 - 3 * ∑ d, S81.eps E.cyc w d := by
  obtain ⟨f, hf⟩ := E.exists_LL w
  have hf' := mem_filter.1 hf
  have hcf : ¬ pl.inc c f := (lambda_sub hf'.1).2
  have h := E.orb_on (E.LL w) 0 (fun k => if k = w then 1 else 0)
    (fun k => 2 * (if w = k then 1 else 0) + 3 * epsN E.cyc w k) (fun i s => E.kap i (w - s))
    (E.LL_c w) (fun q hqa => E.LL_onA hqa w) (fun q hq => E.LL_omega hq w)
    (fun i q hq => E.kap_through hq w) f
  simp only [if_neg hcf, if_pos hf, E.AA_inter (lambda_sub hf'.1).1, E.WW_lam hf'.1,
    E.RR_lam hf'.1, hf'.2, E.card_LL, zero_mul, zero_add, sum_ii, mid2, eq_self_iff_true, if_true] at h
  have e1 : ∑ i, ∑ s, 3 * E.kap i (w - s) * E.kap i (w - s) =
      3 * ∑ t, ∑ i, E.kap i (w - t) ^ 2 := by
    rw [sum_comm, mul_sum]
    exact sum_congr rfl fun k _ => by rw [mul_sum]; exact sum_congr rfl fun j _ => by ring
  rw [e1] at h
  have c1 : ∑ t, ∑ i, (E.kap i (w - t) : ℤ) ^ 2 = ((∑ t, ∑ i, E.kap i (w - t) ^ 2 : ℕ) : ℤ) := by
    push_cast; rfl
  have c2 : ∑ d, S81.eps E.cyc w d = ((∑ d, epsN E.cyc w d : ℕ) : ℤ) := by
    push_cast; simp only [epsN_cast]
  rw [c1, c2]
  omega

/-- **`∑_{t,i} κ_i(c - t) κ_i(c' - t) = 3 - 2(e(c, c') + e(c', c))`** (`c ≠ c'`). -/
theorem eq3 (w w' : ZMod 3) (hw : w ≠ w') :
    ∑ t, ∑ i, (E.kap i (w - t) : ℤ) * E.kap i (w' - t) =
      3 - 2 * (S81.eps E.cyc w w' + S81.eps E.cyc w' w) := by
  obtain ⟨f, hf⟩ := E.exists_LL w
  have hf' := mem_filter.1 hf
  have hcf : ¬ pl.inc c f := (lambda_sub hf'.1).2
  have hnin : f ∉ E.LL w' := fun h => hw (hf'.2.symm.trans (mem_filter.1 h).2)
  have h := E.orb_on (E.LL w') 0 (fun k => if k = w' then 1 else 0)
    (fun k => 2 * (if w' = k then 1 else 0) + 3 * epsN E.cyc w' k) (fun i s => E.kap i (w' - s))
    (E.LL_c w') (fun q hqa => E.LL_onA hqa w') (fun q hq => E.LL_omega hq w')
    (fun i q hq => E.kap_through hq w') f
  simp only [if_neg hcf, if_neg hnin, E.AA_inter (lambda_sub hf'.1).1, E.WW_lam hf'.1,
    E.RR_lam hf'.1, hf'.2, E.card_LL, zero_mul, zero_add, add_zero, sum_ii, mid2,
    if_neg hw] at h
  have e1 : ∑ i, ∑ s, 3 * E.kap i (w - s) * E.kap i (w' - s) =
      3 * ∑ t, ∑ i, E.kap i (w - t) * E.kap i (w' - t) := by
    rw [sum_comm, mul_sum]
    exact sum_congr rfl fun k _ => by rw [mul_sum]; exact sum_congr rfl fun j _ => by ring
  rw [e1] at h
  have c1 : ∑ t, ∑ i, (E.kap i (w - t) : ℤ) * E.kap i (w' - t) =
      ((∑ t, ∑ i, E.kap i (w - t) * E.kap i (w' - t) : ℕ) : ℤ) := by push_cast; rfl
  rw [c1, ← epsN_cast, ← epsN_cast]
  omega

end E81

/-- **Lemma 5.2 (2)**: the ten remaining equations hold, so `Reduction81R'''` is a theorem. -/
theorem reduction81R'''_holds : Reduction81R''' pl := by
  intro S hS z c a hF h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 h12 h13 p ℓ hp hl x hx hxc hxw hxA hxa
    Y p0 ℓ0 hp0 hl0 hp0c hl0c hsplit
  let E : E81 S z c a := ⟨Y, p, ℓ, p0, ℓ0, hp, hl, hp0, hl0, hp0c, hl0c, x.cyc, hsplit⟩
  exact ⟨fun t w => E.eq1 t w, fun w => E.eq2 w, fun w w' hw => E.eq3 w w' hw,
    fun d w => E.eq4 d w, fun w => E.eq5 w, fun w w' hw => E.eq6 w w' hw,
    fun i d => E.eq7 i d, fun i => E.eq8 i, fun i w => E.eq9 i w,
    fun i i' s hii => E.eq10 i i' s hii⟩

/-- **Theorem 1.5** from Cigić's results and the two computations only: no hand hypothesis is
left for order `81`. -/
theorem theorem_1_5_81 (hC : Cigic pl) (hc81 : Computation81) (hc75 : Computation75) :
    (∃ a ≤ 3, Nat.card (Collineation pl) = 3 ^ a) ∨
      Nat.card (Collineation pl) = 5 ∨ Nat.card (Collineation pl) = 25 ∨
      Nat.card (Collineation pl) = 13 ∨
      (Nat.card (Collineation pl) = 15 ∧ IsCyclic (Collineation pl)) ∨
      (Nat.card (Collineation pl) = 39 ∧ ¬ ∀ x y : Collineation pl, Commute x y) ∨
      (Nat.card (Collineation pl) = 75 ∧ (¬ ∀ x y : Collineation pl, Commute x y) ∧
        ∀ ρ : Collineation pl, orderOf ρ = 3 → ¬ IsTypeA7 ⊤ ρ) :=
  theorem_1_5_R''' hC reduction81R'''_holds hc81 hc75

end Order26
