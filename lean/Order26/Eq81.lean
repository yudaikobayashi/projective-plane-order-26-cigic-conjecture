import Order26.Split81

/-!
# Lemma 5.2 (1), (2): the incidence numbers between `N`-orbits

With the oriented `σ` (`E.Y`), type-`0` representatives `p0`, `ℓ0` and Lemma 5.2 (1) for `Λ`
(`E.hsplit`), the `N`-orbits are `A^k` (on `L`), `W^k` (in `Ω`), `R_i^s` (regular points),
`Π^k` (lines through `P`), `Λ^k`, `T_j^d` (regular lines); here every `N`-orbit is a class of an
`S`-orbit (`RR`, `TT`, ... are filters by `cP`, `cL`). The numbers `a(O, T)` of Lemma 5.2 (1):

* `kap_through`: a point of `R_i^s` lies on `κ_i(k - s)` lines of `Λ^k`;
* `b_through`, `bN_eq`: a point of `R_i^s` lies on `b_ij(d - s)` lines of `T_j^d`;
* `eta_inter`: a line of `T_j^d` meets `W^k` in `η_j(k - d)` points;
* `inter_RR_LL`, `inter_RR_TT`, `TT_through_W`: the dual numbers (`3κ`, `b`, `3η`);
* lines through `P`, the line `L`, the points of `L`.
-/

open Finset
open scoped Classical

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

namespace Order26

lemma three_classes' {α : Type*} (s : Finset α) (f : α → ZMod 3) (φ : α → α) {n : ℕ}
    (hφ : Function.Injective φ) (hs : ∀ x ∈ s, φ x ∈ s) (hf : ∀ x ∈ s, f (φ x) = f x + 1)
    (hn : s.card = 3 * n) (k : ZMod 3) : (s.filter fun x => f x = k).card = n := by
  have hle : ∀ k, (s.filter fun x => f x = k).card ≤ (s.filter fun x => f x = k + 1).card := by
    intro k
    apply card_le_card_of_injOn φ
    · intro x hx
      simp only [mem_coe, mem_filter] at hx ⊢
      exact ⟨hs x hx.1, by rw [hf x hx.1, hx.2]⟩
    · exact hφ.injOn
  have hsum : s.card = ∑ k, (s.filter fun x => f x = k).card :=
    card_eq_sum_card_fiberwise (fun x _ => mem_univ (f x))
  rw [sum_zmod3] at hsum
  have h0 := hle 0
  have h1 := hle 1
  have h2 := hle 2
  rw [zero_add] at h0
  rw [show (1 : ZMod 3) + 1 = 2 by decide] at h1
  rw [show (2 : ZMod 3) + 1 = 0 by decide] at h2
  rcases zmod3_cases k with rfl | rfl | rfl <;> omega

lemma filter_swap {α : Type*} (s : Finset α) (p q : α → Prop) :
    (s.filter p).filter q = s.filter fun x => q x ∧ p x := by
  rw [filter_filter]
  exact filter_congr fun x _ => and_comm

variable {P L : Type*} [Fintype P] [Fintype L] {pl : ProjectivePlane P L 26}

open Collineation

namespace Sig

variable {S : Subgroup (Collineation pl)} {z : Collineation pl} {c : P} {a : L}
  (X : Sig S z c a)

/-- Moving the point: lines of class `k` through `g q` ↔ lines of class `k - ix g` through `q`. -/
lemma through_move {T : Finset L} (hT : ∀ h ∈ S, ∀ m ∈ T, h.toL m ∈ T) (hTa : ∀ m ∈ T, m ≠ a)
    {g : Collineation pl} (hg : g ∈ S) (q : P) (k : ZMod 3) :
    ((T.filter fun m => X.cL m = k).filter fun m => pl.inc (g.toP q) m).card =
      ((T.filter fun m => X.cL m = k - X.ix g).filter fun m => pl.inc q m).card := by
  symm
  apply card_bij (fun m _ => g.toL m)
  · intro m hm
    simp only [mem_filter] at hm ⊢
    refine ⟨⟨hT g hg m hm.1.1, by rw [X.cL_move hg (hTa m hm.1.1), hm.1.2]; ring⟩,
      inc_map g hm.2⟩
  · intro m1 _ m2 _ h
    exact g.toL.injective h
  · intro m hm
    simp only [mem_filter] at hm
    refine ⟨g⁻¹.toL m, ?_, by simp⟩
    have hm' := hT _ (S.inv_mem hg) m hm.1.1
    simp only [mem_filter]
    refine ⟨⟨hm', ?_⟩, ?_⟩
    · have := X.cL_move (S.inv_mem hg) (hTa m hm.1.1)
      rw [X.ix_inv hg, hm.1.2] at this
      rw [this]
      ring
    · have := inc_map g⁻¹ hm.2
      rwa [inv_apply_toP] at this

/-- Moving the line: points of class `k` on `g m` ↔ points of class `k - ix g` on `m`. -/
lemma inter_move {O : Finset P} (hO : ∀ h ∈ S, ∀ q ∈ O, h.toP q ∈ O) (hOc : ∀ q ∈ O, q ≠ c)
    {g : Collineation pl} (hg : g ∈ S) (m : L) (k : ZMod 3) :
    ((O.filter fun q => X.cP q = k).filter fun q => pl.inc q (g.toL m)).card =
      ((O.filter fun q => X.cP q = k - X.ix g).filter fun q => pl.inc q m).card := by
  symm
  apply card_bij (fun q _ => g.toP q)
  · intro q hq
    simp only [mem_filter] at hq ⊢
    refine ⟨⟨hO g hg q hq.1.1, by rw [X.cP_move hg (hOc q hq.1.1), hq.1.2]; ring⟩,
      inc_map g hq.2⟩
  · intro q1 _ q2 _ h
    exact g.toP.injective h
  · intro q hq
    simp only [mem_filter] at hq
    refine ⟨g⁻¹.toP q, ?_, apply_inv_toP g q⟩
    have hq' := hO _ (S.inv_mem hg) q hq.1.1
    simp only [mem_filter]
    refine ⟨⟨hq', ?_⟩, ?_⟩
    · have := X.cP_move (S.inv_mem hg) (hOc q hq.1.1)
      rw [X.ix_inv hg, hq.1.2] at this
      rw [this]
      ring
    · have := inc_map g⁻¹ hq.2
      have e : g⁻¹.toL (g.toL m) = m := by simp
      rwa [e] at this

/-- A line through `P` and `q ≠ P` has the class of `q`. -/
lemma cL_pencil {m : L} (hcm : pl.inc c m) {q : P} (hq : q ≠ c) (hqm : pl.inc q m) :
    X.cL m = X.cP q := by
  obtain ⟨R, hRm, hRa⟩ := pl.exists_point m a
  rw [X.cP_eq hq hRa hcm hqm hRm, X.cL_eq (X.ne_a hcm) hRa hRm]

lemma mem_Nc_of {g : Collineation pl} (hg : g ∈ S) {k k' : ZMod 3} (h : k' = k + X.ix g)
    (hk : k' = k) : g ∈ X.nd.Nc :=
  X.mem_of_ix hg (by rw [hk] at h; linear_combination -h)

end Sig

/-- The context of Lemma 5.2 (2): the oriented `σ`, the representatives and Lemma 5.2 (1). -/
structure E81 (S : Subgroup (Collineation pl)) (z : Collineation pl) (c : P) (a : L) where
  Y : Sig S z c a
  p : Fin 8 → P
  ℓ : Fin 8 → L
  p0 : Fin 8 → P
  ℓ0 : Fin 8 → L
  hp : Reps81 S c a p
  hl : RepsL81 S c a ℓ
  hp0 : ∀ i, p0 i ∈ orbP S (p i)
  hl0 : ∀ j, ℓ0 j ∈ orbL S (ℓ j)
  hp0c : ∀ i, Y.cP (p0 i) = 0
  hl0c : ∀ j, Y.cL (ℓ0 j) = 0
  cyc : Bool
  hsplit : ∀ f ∈ Lambda pl S c a, ∀ k : ZMod 3,
    (((Omega pl S c a).filter fun q => pl.inc q f ∧ Y.cP q = k).card : ℤ) =
      2 * S81.ind (k = Y.cL f) + 3 * S81.eps cyc (Y.cL f) k

namespace E81

variable {S : Subgroup (Collineation pl)} {z : Collineation pl} {c : P} {a : L}
  (E : E81 S z c a)

/-! ### The `N`-orbits -/

/-- `A^k`: the points of `L` of class `k`. -/
noncomputable def AA (k : ZMod 3) : Finset P := univ.filter fun R => pl.inc R a ∧ E.Y.clsA R = k
/-- `W^k`. -/
noncomputable def WW (k : ZMod 3) : Finset P := (Omega pl S c a).filter fun q => E.Y.cP q = k
/-- `R_i^s`. -/
noncomputable def RR (i : Fin 8) (s : ZMod 3) : Finset P :=
  (orbP S (E.p i)).filter fun q => E.Y.cP q = s
/-- `Π^k`: the lines through `P` of class `k`. -/
noncomputable def PP (k : ZMod 3) : Finset L := univ.filter fun m => pl.inc c m ∧ E.Y.cL m = k
/-- `Λ^k`. -/
noncomputable def LL (k : ZMod 3) : Finset L := (Lambda pl S c a).filter fun m => E.Y.cL m = k
/-- `T_j^d`. -/
noncomputable def TT (j : Fin 8) (d : ZMod 3) : Finset L :=
  (orbL S (E.ℓ j)).filter fun m => E.Y.cL m = d

noncomputable def kap (i : Fin 8) (k : ZMod 3) : ℕ := E.Y.kap E.p0 i k
noncomputable def eta (j : Fin 8) (k : ZMod 3) : ℕ := E.Y.eta E.ℓ0 j k
noncomputable def bb (i j : Fin 8) (d : ZMod 3) : ℕ := E.Y.nd.bN E.Y.σ E.p0 E.ℓ0 i j d

lemma hF (E : E81 S z c a) : S81Frame S z c a := E.Y.hF
lemma hS (E : E81 S z c a) : Nat.card S = 81 := E.Y.hS

lemma reg_ne {q : P} {i : Fin 8} (hq : q ∈ orbP S (E.p i)) : q ≠ c := by
  have := orbP_sub_reg E.hF E.hp i hq
  simp only [Reg81, offPL, mem_filter, mem_univ, true_and] at this
  exact this.1.1

lemma regL_ne {m : L} {j : Fin 8} (hm : m ∈ orbL S (E.ℓ j)) : m ≠ a := by
  obtain ⟨h, hh, rfl⟩ := mem_orbL.1 hm
  have := (NData.regL_mem E.hF E.hl hh j).1
  simp only [offPL', mem_filter, mem_univ, true_and] at this
  exact this.1

lemma orbP0 (i : Fin 8) : orbP S (E.p0 i) = orbP S (E.p i) := orbP_eq_of_mem (E.hp0 i)

lemma orbL0 (j : Fin 8) : orbL S (E.ℓ0 j) = orbL S (E.ℓ j) := by
  rw [orbL_eq_dual, orbL_eq_dual]
  exact orbP_eq_of_mem (by rw [← orbL_eq_dual]; exact E.hl0 j)

/-- A point of `R_i` is `g p0_i` with `ix g = cP q`. -/
lemma rep_point {i : Fin 8} {q : P} (hq : q ∈ orbP S (E.p i)) :
    ∃ g ∈ S, g.toP (E.p0 i) = q ∧ E.Y.ix g = E.Y.cP q := by
  rw [← E.orbP0] at hq
  obtain ⟨g, hg, rfl⟩ := mem_orbP.1 hq
  refine ⟨g, hg, rfl, ?_⟩
  rw [E.Y.cP_move hg (E.reg_ne (E.hp0 i)), E.hp0c, zero_add]

lemma rep_line {j : Fin 8} {m : L} (hm : m ∈ orbL S (E.ℓ j)) :
    ∃ g ∈ S, g.toL (E.ℓ0 j) = m ∧ E.Y.ix g = E.Y.cL m := by
  rw [← E.orbL0] at hm
  obtain ⟨g, hg, rfl⟩ := mem_orbL.1 hm
  refine ⟨g, hg, rfl, ?_⟩
  rw [E.Y.cL_move hg (E.regL_ne (E.hl0 j)), E.hl0c, zero_add]

/-! ### Invariance under `N` and transitivity of `N` on each class -/

lemma RR_inv (i : Fin 8) (s : ZMod 3) : ∀ h ∈ E.Y.nd.Nc, ∀ q ∈ E.RR i s, h.toP q ∈ E.RR i s := by
  intro h hh q hq
  simp only [RR, mem_filter] at hq ⊢
  refine ⟨orbP_mem_of hq.1 (E.Y.nd.Nc_le hh), ?_⟩
  rw [E.Y.cP_move (E.Y.nd.Nc_le hh) (E.reg_ne hq.1), E.Y.ix_N hh, add_zero, hq.2]

lemma WW_inv (k : ZMod 3) : ∀ h ∈ E.Y.nd.Nc, ∀ q ∈ E.WW k, h.toP q ∈ E.WW k := by
  intro h hh q hq
  simp only [WW, mem_filter] at hq ⊢
  refine ⟨omega_mem_of E.hF (E.Y.nd.Nc_le hh) hq.1, ?_⟩
  rw [E.Y.cP_move (E.Y.nd.Nc_le hh) (omega_sub hq.1).1, E.Y.ix_N hh, add_zero, hq.2]

lemma TT_inv (j : Fin 8) (d : ZMod 3) : ∀ h ∈ E.Y.nd.Nc, ∀ m ∈ E.TT j d, h.toL m ∈ E.TT j d := by
  intro h hh m hm
  simp only [TT, mem_filter] at hm ⊢
  refine ⟨orbL_mem_of hm.1 (E.Y.nd.Nc_le hh), ?_⟩
  rw [E.Y.cL_move (E.Y.nd.Nc_le hh) (E.regL_ne hm.1), E.Y.ix_N hh, add_zero, hm.2]

lemma LL_inv (k : ZMod 3) : ∀ h ∈ E.Y.nd.Nc, ∀ m ∈ E.LL k, h.toL m ∈ E.LL k := by
  intro h hh m hm
  simp only [LL, mem_filter] at hm ⊢
  refine ⟨lambda_mem_of E.hF (E.Y.nd.Nc_le hh) hm.1, ?_⟩
  rw [E.Y.cL_move (E.Y.nd.Nc_le hh) (lambda_sub hm.1).1, E.Y.ix_N hh, add_zero, hm.2]

/-! ### Sizes -/

lemma card_RR (i : Fin 8) (s : ZMod 3) : (E.RR i s).card = 27 :=
  three_classes' _ E.Y.cP E.Y.σ.toP E.Y.σ.toP.injective (fun q hq => orbP_mem_of hq E.Y.σS)
    (fun q hq => by rw [E.Y.cP_move E.Y.σS (E.reg_ne hq), E.Y.ix_σ])
    (by rw [card_R E.hF E.hS E.hp i]) s

lemma card_TT (j : Fin 8) (d : ZMod 3) : (E.TT j d).card = 27 :=
  three_classes' _ E.Y.cL E.Y.σ.toL E.Y.σ.toL.injective (fun m hm => orbL_mem_of hm E.Y.σS)
    (fun m hm => by rw [E.Y.cL_move E.Y.σS (E.regL_ne hm), E.Y.ix_σ])
    (by rw [card_T E.hF E.hS E.hl j]) d

lemma card_WW (k : ZMod 3) : (E.WW k).card = 9 := E.Y.card_W k

lemma card_LL (k : ZMod 3) : (E.LL k).card = 9 := E.Y.card_Lam k

lemma card_AA (k : ZMod 3) : (E.AA k).card = 9 := by
  have := three_classes' (univ.filter fun R => pl.inc R a) E.Y.clsA E.Y.σ.toP (n := 9)
    E.Y.σ.toP.injective
    (fun R hR => mem_filter.2 ⟨mem_univ _, E.Y.inc_a E.Y.σS (mem_filter.1 hR).2⟩)
    (fun R hR => E.Y.clsA_σ (mem_filter.1 hR).2) (by rw [pl.card_on_line a]) k
  rw [filter_filter] at this
  exact this

lemma card_PP (k : ZMod 3) : (E.PP k).card = 9 := by
  have := three_classes' (univ.filter fun m => pl.inc c m) E.Y.cL E.Y.σ.toL (n := 9)
    E.Y.σ.toL.injective
    (fun m hm => mem_filter.2 ⟨mem_univ _, by
      have := inc_map E.Y.σ (mem_filter.1 hm).2
      rwa [E.Y.hF.fixc _ E.Y.σS] at this⟩)
    (fun m hm => by rw [E.Y.cL_move E.Y.σS (E.Y.ne_a (mem_filter.1 hm).2), E.Y.ix_σ])
    (by rw [pl.card_through c]) k
  rw [filter_filter] at this
  exact this

/-! ### The numbers `a(O, T)` -/

/-- `bN` counts the lines of `T_j^d` through `p0_i` (`N` acts freely on `T_j^d`). -/
theorem bN_eq (i j : Fin 8) (d : ZMod 3) :
    E.bb i j d = ((E.TT j d).filter fun m => pl.inc (E.p0 i) m).card := by
  unfold bb NData.bN
  have hl' := repsL_of_mem E.hF E.hl E.hl0
  set dv := d.val with hdv
  have hσd : E.Y.σ ^ dv ∈ S := S.pow_mem E.Y.σS dv
  have hdcast : ((dv : ℕ) : ZMod 3) = d := by rw [hdv, ZMod.natCast_zmod_val]
  apply card_bij (fun g _ => g.toL ((E.Y.σ ^ dv).toL (E.ℓ0 j)))
  · intro g hg
    simp only [mem_filter, mem_univ, true_and] at hg
    simp only [TT, mem_filter]
    have hgS := E.Y.nd.Nc_le hg.1
    refine ⟨⟨?_, ?_⟩, hg.2⟩
    · rw [← E.orbL0]
      exact mem_orbL.2 ⟨g * E.Y.σ ^ dv, S.mul_mem hgS hσd, rfl⟩
    · rw [E.Y.cL_move hgS (E.Y.map_ne_a hσd (E.regL_ne (E.hl0 j))), E.Y.cL_pow
        (E.regL_ne (E.hl0 j)), E.hl0c, E.Y.ix_N hg.1, hdcast]
      ring
  · intro g1 hg1 g2 hg2 e
    simp only [mem_filter, mem_univ, true_and] at hg1 hg2
    have := E.Y.nd.hL_free E.Y.hF E.Y.hS E.Y.σS E.Y.σN hl' (j, d) (j, d) ⟨g1, hg1.1⟩ ⟨g2, hg2.1⟩
      (by simp only [NData.ln]; exact e)
    exact congrArg Subtype.val this.2
  · intro m hm
    simp only [TT, mem_filter] at hm
    obtain ⟨h, hh, rfl, hix⟩ := E.rep_line hm.1.1
    refine ⟨h * (E.Y.σ ^ dv)⁻¹, ?_, ?_⟩
    · simp only [mem_filter, mem_univ, true_and]
      have hgS : h * (E.Y.σ ^ dv)⁻¹ ∈ S := S.mul_mem hh (S.inv_mem hσd)
      refine ⟨E.Y.mem_of_ix hgS ?_, ?_⟩
      · rw [E.Y.ix_mul hh (S.inv_mem hσd), E.Y.ix_inv hσd, E.Y.ix_pow, hdcast, hix, hm.1.2]
        ring
      · show pl.inc (E.p0 i) ((h * (E.Y.σ ^ dv)⁻¹ * E.Y.σ ^ dv).toL (E.ℓ0 j))
        rw [inv_mul_cancel_right]
        exact hm.2
    · show (h * (E.Y.σ ^ dv)⁻¹ * E.Y.σ ^ dv).toL (E.ℓ0 j) = h.toL (E.ℓ0 j)
      rw [inv_mul_cancel_right]

lemma orbL_inv (j : Fin 8) : ∀ h ∈ S, ∀ m ∈ orbL S (E.ℓ j), h.toL m ∈ orbL S (E.ℓ j) :=
  fun h hh m hm => orbL_mem_of hm hh

lemma orbP_inv (i : Fin 8) : ∀ h ∈ S, ∀ q ∈ orbP S (E.p i), h.toP q ∈ orbP S (E.p i) :=
  fun h hh q hq => orbP_mem_of hq hh

/-- A point of `R_i^s` lies on `κ_i(k - s)` lines of `Λ^k`. -/
theorem kap_through {i : Fin 8} {q : P} (hq : q ∈ orbP S (E.p i)) (k : ZMod 3) :
    ((E.LL k).filter fun m => pl.inc q m).card = E.kap i (k - E.Y.cP q) := by
  obtain ⟨g, hg, rfl, hix⟩ := E.rep_point hq
  unfold LL kap Sig.kap
  rw [E.Y.through_move (lam_inv E.hF) (fun m hm => (lambda_sub hm).1) hg, hix]
  congr 1
  ext m
  simp only [mem_filter]
  tauto

/-- A point of `R_i^s` lies on `b_ij(d - s)` lines of `T_j^d`. -/
theorem b_through {i : Fin 8} {q : P} (hq : q ∈ orbP S (E.p i)) (j : Fin 8) (d : ZMod 3) :
    ((E.TT j d).filter fun m => pl.inc q m).card = E.bb i j (d - E.Y.cP q) := by
  obtain ⟨g, hg, rfl, hix⟩ := E.rep_point hq
  unfold TT
  rw [E.Y.through_move (E.orbL_inv j) (fun m hm => E.regL_ne hm) hg, hix, E.bN_eq]
  rfl

/-- A line of `T_j^d` meets `W^k` in `η_j(k - d)` points. -/
theorem eta_inter {j : Fin 8} {m : L} (hm : m ∈ orbL S (E.ℓ j)) (k : ZMod 3) :
    ((E.WW k).filter fun q => pl.inc q m).card = E.eta j (k - E.Y.cL m) := by
  obtain ⟨g, hg, rfl, hix⟩ := E.rep_line hm
  unfold WW eta Sig.eta
  rw [E.Y.inter_move (om_inv E.hF) (fun q hq => (omega_sub hq).1) hg, hix]
  congr 1
  ext q
  simp only [mem_filter]
  tauto

/-- A line of `Λ^k` meets `R_i^s` in `3 κ_i(k - s)` points. -/
theorem inter_RR_LL {k : ZMod 3} {f : L} (hf : f ∈ E.LL k) (i : Fin 8) (s : ZMod 3) :
    ((E.RR i s).filter fun q => pl.inc q f).card = 3 * E.kap i (k - s) := by
  have hf' := mem_filter.1 hf
  have := dc_const (T := E.LL k) (O := E.RR i s) (x := ((E.RR i s).filter fun q => pl.inc q f).card)
    (y := E.kap i (k - s))
    (fun m hm => by
      have hm' := mem_filter.1 hm
      obtain ⟨h, hh, rfl⟩ := lambda_orbit E.hF E.hS hf'.1 hm'.1
      have hix : E.Y.ix h = 0 := by
        have := E.Y.cL_move hh (lambda_sub hf'.1).1
        rw [hm'.2, hf'.2] at this
        linear_combination -this
      exact card_inter_map (S := E.Y.nd.Nc) (E.RR_inv i s) (E.Y.mem_of_ix hh hix) f)
    (fun q hq => by
      have hq' := mem_filter.1 hq
      rw [E.kap_through hq'.1, hq'.2])
  rw [E.card_LL, E.card_RR] at this
  omega

/-- A line of `T_j^d` meets `R_i^s` in `b_ij(d - s)` points. -/
theorem inter_RR_TT {j : Fin 8} {d : ZMod 3} {m : L} (hm : m ∈ E.TT j d) (i : Fin 8)
    (s : ZMod 3) : ((E.RR i s).filter fun q => pl.inc q m).card = E.bb i j (d - s) := by
  have hm' := mem_filter.1 hm
  have := dc_const (T := E.TT j d) (O := E.RR i s)
    (x := ((E.RR i s).filter fun q => pl.inc q m).card) (y := E.bb i j (d - s))
    (fun m' hm2 => by
      have hm2' := mem_filter.1 hm2
      obtain ⟨g1, hg1, e1, -⟩ := E.rep_line hm'.1
      obtain ⟨g2, hg2, e2, -⟩ := E.rep_line hm2'.1
      have hh : g2 * g1⁻¹ ∈ S := S.mul_mem hg2 (S.inv_mem hg1)
      have e : (g2 * g1⁻¹).toL m = m' := by
        rw [← e1, ← e2]
        show g2.toL (g1.toL⁻¹ (g1.toL (E.ℓ0 j))) = _
        rw [Equiv.Perm.inv_def, Equiv.symm_apply_apply]
      subst e
      have hix : E.Y.ix (g2 * g1⁻¹) = 0 := by
        have := E.Y.cL_move hh (E.regL_ne hm'.1)
        rw [hm2'.2, hm'.2] at this
        linear_combination -this
      exact card_inter_map (S := E.Y.nd.Nc) (E.RR_inv i s) (E.Y.mem_of_ix hh hix) m)
    (fun q hq => by
      have hq' := mem_filter.1 hq
      rw [E.b_through hq'.1, hq'.2])
  rw [E.card_TT, E.card_RR] at this
  omega

/-- A point of `W^k` lies on `3 η_j(k - d)` lines of `T_j^d`. -/
theorem TT_through_W {k : ZMod 3} {ω : P} (hω : ω ∈ E.WW k) (j : Fin 8) (d : ZMod 3) :
    ((E.TT j d).filter fun m => pl.inc ω m).card = 3 * E.eta j (k - d) := by
  have hω' := mem_filter.1 hω
  have := dc_const (T := E.TT j d) (O := E.WW k) (x := E.eta j (k - d))
    (y := ((E.TT j d).filter fun m => pl.inc ω m).card)
    (fun m hm => by
      have hm' := mem_filter.1 hm
      rw [E.eta_inter hm'.1, hm'.2])
    (fun q hq => by
      have hq' := mem_filter.1 hq
      obtain ⟨h, hh, rfl⟩ := omega_orbit E.hF E.hS hω'.1 hq'.1
      have hix : E.Y.ix h = 0 := by
        have := E.Y.cP_move hh (omega_sub hω'.1).1
        rw [hq'.2, hω'.2] at this
        linear_combination -this
      exact card_through_map (S := E.Y.nd.Nc) (E.TT_inv j d) (E.Y.mem_of_ix hh hix) ω)
  rw [E.card_TT, E.card_WW] at this
  omega

end E81

end Order26
