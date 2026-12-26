import Order26.Class81

/-!
# Lemma 5.2 (1), (3): the counts `κ`, `η`, `e(c, d)` and the split into the types none / cycle

* `card_W`, `card_Lam`: each class `W^k ⊆ Ω`, `Λ^k ⊆ Λ` has `9` elements (`σ` cycles them).
* `cls_mod`: for `f ∈ Λ`, `|f ∩ W^k| ≡ 2 [k = cl f] (mod 3)` (the stabiliser of `f` is a Fano
  subgroup inside `N`; its two fixed points of `Ω` on `f` lie in the class of `f`).
* `MM f d = |f ∩ W^{cl f + d}|` is the same for all `f ∈ Λ`; `n_eq`: a point of `W^k` lies on
  `MM d` lines of `Λ^{k-d}`.
* `M_vals`: the `35`-incidence count at a point of `W^0` gives `MM 0 = 2` and
  `(MM 1, MM 2) ∈ {(0,0), (3,0), (0,3)}`.
* `split`: after replacing `σ` by `σ⁻¹` if necessary,
  `|f ∩ W^k| = 2 [k = cl f] + 3 e(cl f, k)` with `e = S81.eps cyc` and `a₀ = S81.a0 cyc`.
* `kap`, `eta` (`κ_k(i)`, `η_k(j)`) with `∑_k κ_k(i) = c_i`, `∑_k η_k(j) = w_j`.
-/

open Finset
open scoped Classical

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

namespace Order26

lemma zmod3_cases (k : ZMod 3) : k = 0 ∨ k = 1 ∨ k = 2 := by
  revert k; decide

lemma sum_zmod3 {M : Type*} [AddCommMonoid M] (f : ZMod 3 → M) :
    ∑ k, f k = f 0 + f 1 + f 2 := by
  rw [show (univ : Finset (ZMod 3)) = {0, 1, 2} by decide, sum_insert (by decide),
    sum_insert (by decide), sum_singleton, add_assoc]

/-- Three classes cycled by an injection have equal sizes. -/
lemma three_classes {α : Type*} (s : Finset α) (f : α → ZMod 3) (φ : α → α)
    (hφ : Function.Injective φ) (hs : ∀ x ∈ s, φ x ∈ s) (hf : ∀ x ∈ s, f (φ x) = f x + 1)
    (h27 : s.card = 27) (k : ZMod 3) : (s.filter fun x => f x = k).card = 9 := by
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

lemma ind_shift (k c : ZMod 3) : S81.ind (k = c) = S81.ind (k - c = 0) := by
  unfold S81.ind
  simp only [sub_eq_zero]

lemma eps_shift (cyc : Bool) (k c : ZMod 3) : S81.eps cyc c k = S81.eps cyc 0 (k - c) := by
  unfold S81.eps
  simp only [zero_add, sub_eq_iff_eq_add, add_comm]

variable {P L : Type*} [Fintype P] [Fintype L] {pl : ProjectivePlane P L 26}

open Collineation

namespace Sig

variable {S : Subgroup (Collineation pl)} {z : Collineation pl} {c : P} {a : L}
  (X : Sig S z c a)

/-! ### Sizes of the classes -/

theorem card_W (k : ZMod 3) : ((Omega pl S c a).filter fun q => X.cP q = k).card = 9 :=
  three_classes _ X.cP X.σ.toP X.σ.toP.injective (fun q hq => omega_mem_of X.hF X.σS hq)
    (fun q hq => by rw [X.cP_move X.σS (omega_sub hq).1, X.ix_σ]) (card_omega X.hF) k

theorem card_Lam (k : ZMod 3) : ((Lambda pl S c a).filter fun m => X.cL m = k).card = 9 :=
  three_classes _ X.cL X.σ.toL X.σ.toL.injective (fun m hm => lambda_mem_of X.hF X.σS hm)
    (fun m hm => by rw [X.cL_move X.σS (lambda_sub hm).1, X.ix_σ]) (card_lambda X.hF) k

/-! ### A line of `Λ` and the classes of its points of `Ω` -/

lemma lam_stab (X : Sig S z c a) {f : L} (hf : f ∈ Lambda pl S c a) :
    ∃ u ∈ S, u.toL f = f ∧ orderOf u = 3 ∧ u.IsFano := by
  have hf' := hf
  simp only [Lambda, offPL', mem_filter, mem_univ, true_and] at hf'
  obtain ⟨⟨hfa, hcf⟩, u, huS, hu1, huf⟩ := hf'
  have hK := X.hF.stabLine f hfa
  have huK : u ∈ S ⊓ stabL pl f := Subgroup.mem_inf.2 ⟨huS, huf⟩
  have hu3 : orderOf u = 3 := orderOf_eq_three hK.1 huK hu1
  exact ⟨u, huS, huf, hu3, hK.2 u huK hu3⟩

/-- The points of `Ω` on `f ∈ Λ` fixed by the stabiliser of `f` lie in the class of `f`. -/
lemma fixed_cls {f : L} (hf : f ∈ Lambda pl S c a) {u : Collineation pl} (huS : u ∈ S)
    (huF : u.IsFano) (huf : u.toL f = f) {q : P} (hq : q ∈ Omega pl S c a) (hqf : pl.inc q f)
    (huq : u.toP q = q) : X.cP q = X.cL f := by
  obtain ⟨hqc, hqa⟩ := omega_sub hq
  obtain ⟨hfa, hcf⟩ := lambda_sub hf
  obtain ⟨R, m, hR, hcm, hqm, hRm⟩ := X.cP_exists hqc
  obtain ⟨R', hR'f, hR'a⟩ := pl.exists_point f a
  rw [X.cP_eq hqc hR hcm hqm hRm, X.cL_eq hfa hR'a hR'f]
  have hum : u.toL m = m :=
    fixed_line_of_fixed_points u (X.hF.fixc u huS) huq (Ne.symm hqc) hcm hqm
  have huR : u.toP R = R :=
    fixed_point_of_fixed_lines u hum (X.hF.fixa u huS) (X.ne_a hcm) hRm hR
  have huR' : u.toP R' = R' :=
    fixed_point_of_fixed_lines u huf (X.hF.fixa u huS) hfa hR'f hR'a
  exact X.fix_same huS huF hR hR'a huR huR'

/-- **`|f ∩ W^k| ≡ 2 [k = cl f] (mod 3)`** for `f ∈ Λ`. -/
theorem cls_mod {f : L} (hf : f ∈ Lambda pl S c a) (k : ZMod 3) :
    ((Omega pl S c a).filter fun q => pl.inc q f ∧ X.cP q = k).card % 3 =
      if k = X.cL f then 2 else 0 := by
  obtain ⟨u, huS, huf, hu3, huF⟩ := X.lam_stab hf
  obtain ⟨hfa, hcf⟩ := lambda_sub hf
  have huN : u ∈ X.nd.Nc := X.nd.mem_Nc.2 ⟨huS, X.nd.fano u huS huF⟩
  have hg : u.toP ^ 3 = 1 := by
    rw [← pow_toP, ← hu3, pow_orderOf_eq_one, one_toP]
  set Y := (Omega pl S c a).filter fun q => pl.inc q f ∧ X.cP q = k with hY
  have hX : ∀ q ∈ Y, u.toP q ∈ Y := by
    intro q hq
    rw [mem_filter] at hq ⊢
    refine ⟨omega_mem_of X.hF huS hq.1, ?_, ?_⟩
    · have := (u.inc_iff q f).2 hq.2.1
      rwa [huf] at this
    · rw [X.cP_move huS (omega_sub hq.1).1, X.ix_N huN, add_zero]
      exact hq.2.2
  obtain ⟨R, ⟨hRf, hRa⟩, -⟩ := pl.point_on f a hfa
  have hRF : R ∈ u.fixedPts.filter fun y => pl.inc y f :=
    mem_filter.2 ⟨mem_fixedPts.2 (fixed_point_of_fixed_lines u huf (X.hF.fixa u huS) hfa hRf hRa),
      hRf⟩
  have hfix : ((Omega pl S c a).filter fun q => pl.inc q f ∧ u.toP q = q) =
      (u.fixedPts.filter fun y => pl.inc y f).erase R := by
    ext q
    simp only [mem_filter, mem_erase, mem_fixedPts, Omega, offPL, mem_univ, true_and]
    constructor
    · rintro ⟨⟨⟨hqc, hqa⟩, -⟩, hqf, hq⟩
      exact ⟨fun e => hqa (e ▸ hRa), hq, hqf⟩
    · rintro ⟨hqR, hq, hqf⟩
      have hqc : q ≠ c := fun e => hcf (e ▸ hqf)
      have hqa : ¬ pl.inc q a := fun h => hqR (pl.pt_eq_of_inc_inc hfa hqf h hRf hRa)
      have hu1 : u ≠ 1 := fano_ne_one huF
      exact ⟨⟨⟨hqc, hqa⟩, u, huS, hu1, hq⟩, hqf, hq⟩
  have h2 : ((Omega pl S c a).filter fun q => pl.inc q f ∧ u.toP q = q).card = 2 := by
    rw [hfix, card_erase_of_mem hRF, fano_on_line huF huf]
  have hmod := card_modEq_fixed u.toP hg Y hX
  unfold Nat.ModEq at hmod
  split_ifs with hk
  · have e : (Y.filter fun q => u.toP q = q) =
        (Omega pl S c a).filter fun q => pl.inc q f ∧ u.toP q = q := by
      ext q
      simp only [hY, mem_filter]
      constructor
      · rintro ⟨⟨hq, hqf, -⟩, hu⟩
        exact ⟨hq, hqf, hu⟩
      · rintro ⟨hq, hqf, hu⟩
        exact ⟨⟨hq, hqf, by rw [hk]; exact X.fixed_cls hf huS huF huf hq hqf hu⟩, hu⟩
    rw [e, h2] at hmod
    omega
  · have e : (Y.filter fun q => u.toP q = q) = ∅ := by
      ext q
      simp only [hY, mem_filter]
      constructor
      · rintro ⟨⟨hq, hqf, hqk⟩, hu⟩
        exact absurd (by rw [← hqk]; exact X.fixed_cls hf huS huF huf hq hqf hu) hk
      · intro h
        simp at h
    rw [e, card_empty] at hmod
    omega

/-! ### The counts `MM d = |f ∩ W^{cl f + d}|` -/

/-- `|f ∩ W^{cl f + d}|`. -/
noncomputable def MM (f : L) (d : ZMod 3) : ℕ :=
  ((Omega pl S c a).filter fun q => pl.inc q f ∧ X.cP q = X.cL f + d).card

lemma MM_map {g : Collineation pl} (hg : g ∈ S) {f : L} (hf : f ∈ Lambda pl S c a)
    (d : ZMod 3) : X.MM (g.toL f) d = X.MM f d := by
  unfold MM
  have e : ((Omega pl S c a).filter fun q => pl.inc q (g.toL f) ∧
      X.cP q = X.cL (g.toL f) + d) =
      ((Omega pl S c a).filter fun q => pl.inc q f ∧ X.cP q = X.cL f + d).image g.toP := by
    ext q
    simp only [mem_filter, mem_image]
    rw [X.cL_move hg (lambda_sub hf).1]
    constructor
    · rintro ⟨hqO, hqf, hqk⟩
      have hq' : g⁻¹.toP q ∈ Omega pl S c a := omega_mem_of X.hF (S.inv_mem hg) hqO
      refine ⟨g⁻¹.toP q, ⟨hq', ?_, ?_⟩, apply_inv_toP g q⟩
      · rw [← g.inc_iff, apply_inv_toP]
        exact hqf
      · have := X.cP_move hg (omega_sub hq').1
        rw [apply_inv_toP] at this
        rw [this] at hqk
        linear_combination hqk
    · rintro ⟨q0, ⟨h1, h2, h3⟩, rfl⟩
      exact ⟨omega_mem_of X.hF hg h1, (g.inc_iff q0 f).2 h2, by
        rw [X.cP_move hg (omega_sub h1).1, h3]; ring⟩
  rw [e, card_image_of_injective _ g.toP.injective]

lemma MM_const {f f' : L} (hf : f ∈ Lambda pl S c a) (hf' : f' ∈ Lambda pl S c a)
    (d : ZMod 3) : X.MM f' d = X.MM f d := by
  obtain ⟨h, hh, rfl⟩ := lambda_orbit X.hF X.hS hf hf'
  exact X.MM_map hh hf d

lemma MM_mod {f : L} (hf : f ∈ Lambda pl S c a) (d : ZMod 3) :
    X.MM f d % 3 = if d = 0 then 2 else 0 := by
  unfold MM
  rw [X.cls_mod hf]
  by_cases hd : d = 0
  · rw [if_pos (by rw [hd, add_zero]), if_pos hd]
  · rw [if_neg (fun h => hd (by linear_combination h)), if_neg hd]

/-- A point of `W^k` lies on `MM d` lines of `Λ^{k-d}`. -/
theorem n_eq {f : L} (hf : f ∈ Lambda pl S c a) {k d : ZMod 3} {ω : P}
    (hω : ω ∈ Omega pl S c a) (hωk : X.cP ω = k) :
    (((Lambda pl S c a).filter fun m => X.cL m = k - d).filter fun m => pl.inc ω m).card =
      X.MM f d := by
  set T := (Lambda pl S c a).filter fun m => X.cL m = k - d with hT
  set O := (Omega pl S c a).filter fun q => X.cP q = k with hO
  have hTinv : ∀ h ∈ X.nd.Nc, ∀ m ∈ T, h.toL m ∈ T := fun h hh m hm => by
    rw [hT, mem_filter] at hm ⊢
    refine ⟨lambda_mem_of X.hF (X.nd.Nc_le hh) hm.1, ?_⟩
    rw [X.cL_move (X.nd.Nc_le hh) (lambda_sub hm.1).1, X.ix_N hh, add_zero]
    exact hm.2
  have := dc_const (T := T) (O := O) (x := X.MM f d)
    (y := (T.filter fun m => pl.inc ω m).card)
    (fun m hm => by
      rw [hT, mem_filter] at hm
      rw [← X.MM_const hf hm.1 d, hO, filter_filter]
      unfold MM
      congr 1
      refine filter_congr fun q _ => ?_
      rw [hm.2, sub_add_cancel, and_comm])
    (fun q hq => by
      rw [hO, mem_filter] at hq
      obtain ⟨h, hh, rfl⟩ := omega_orbit X.hF X.hS hω hq.1
      have hix : X.ix h = 0 := by
        have := X.cP_move hh (omega_sub hω).1
        rw [hq.2, hωk] at this
        linear_combination -this
      exact card_through_map (S := X.nd.Nc) hTinv (X.mem_of_ix hh hix) ω)
  rw [X.card_Lam, X.card_W] at this
  omega

/-- **The `35`-incidence count** at a point of `W^0`. -/
theorem M_bound {f0 : L} (hf0 : f0 ∈ Lambda pl S c a) :
    X.MM f0 0 ^ 2 + X.MM f0 1 ^ 2 + X.MM f0 2 ^ 2 + 27 ≤
      35 + (X.MM f0 0 + X.MM f0 1 + X.MM f0 2) := by
  obtain ⟨ω, hω⟩ := card_pos.1 (by rw [X.card_W 0]; norm_num)
  have hω' := (mem_filter.1 hω)
  set W := (Omega pl S c a).filter fun q => X.cP q = 0 with hW
  have horb := pl.sum_card_inter ω W
  rw [if_pos hω, X.card_W 0] at horb
  set Lt := univ.filter fun ℓ => pl.inc ω ℓ with hLt
  rw [← sum_filter_add_sum_filter_not Lt (fun ℓ => ℓ ∈ Lambda pl S c a)] at horb
  have h2 : (Lt.filter fun ℓ => ℓ ∉ Lambda pl S c a).card ≤
      ∑ ℓ ∈ Lt.filter (fun ℓ => ℓ ∉ Lambda pl S c a), (W.filter fun q => pl.inc q ℓ).card := by
    rw [card_eq_sum_ones]
    apply sum_le_sum
    intro ℓ hℓ
    exact card_pos.2 ⟨ω, mem_filter.2 ⟨hω, (mem_filter.1 (mem_filter.1 hℓ).1).2⟩⟩
  have hcnt : (Lt.filter fun ℓ => ℓ ∈ Lambda pl S c a).card +
      (Lt.filter fun ℓ => ℓ ∉ Lambda pl S c a).card = 27 := by
    rw [card_filter_add_card_filter_not]
    exact pl.card_through ω
  have hfib : ∀ k' : ZMod 3, ((Lt.filter fun ℓ => ℓ ∈ Lambda pl S c a).filter
      fun ℓ => X.cL ℓ = k') = ((Lambda pl S c a).filter fun m => X.cL m = 0 - -k').filter
        fun m => pl.inc ω m := by
    intro k'
    ext ℓ
    simp only [hLt, mem_filter, mem_univ, true_and, zero_sub, neg_neg]
    tauto
  have hn : ∀ k' : ZMod 3, ((Lt.filter fun ℓ => ℓ ∈ Lambda pl S c a).filter
      fun ℓ => X.cL ℓ = k').card = X.MM f0 (-k') := fun k' => by
    rw [hfib k']
    exact X.n_eq hf0 hω'.1 hω'.2
  have hval : ∀ k' : ZMod 3, ∀ ℓ ∈ (Lt.filter fun ℓ => ℓ ∈ Lambda pl S c a).filter
      (fun ℓ => X.cL ℓ = k'), (W.filter fun q => pl.inc q ℓ).card = X.MM f0 (-k') := by
    intro k' ℓ hℓ
    simp only [mem_filter] at hℓ
    rw [← X.MM_const hf0 hℓ.1.2 (-k')]
    unfold MM
    rw [hW, filter_filter]
    congr 1
    refine filter_congr fun q _ => ?_
    rw [hℓ.2, add_neg_cancel, and_comm]
  have h1 : ∑ ℓ ∈ Lt.filter (fun ℓ => ℓ ∈ Lambda pl S c a), (W.filter fun q => pl.inc q ℓ).card =
      X.MM f0 0 ^ 2 + X.MM f0 1 ^ 2 + X.MM f0 2 ^ 2 := by
    rw [← sum_fiberwise _ X.cL]
    rw [sum_congr rfl fun k' _ => sum_congr rfl (hval k'), sum_zmod3]
    simp only [sum_const, smul_eq_mul, hn]
    rw [show -(0 : ZMod 3) = 0 by decide, show -(1 : ZMod 3) = 2 by decide,
      show -(2 : ZMod 3) = 1 by decide]
    ring
  have h1c : (Lt.filter fun ℓ => ℓ ∈ Lambda pl S c a).card =
      X.MM f0 0 + X.MM f0 1 + X.MM f0 2 := by
    rw [card_eq_sum_card_fiberwise (f := X.cL) (t := univ) (fun _ _ => mem_univ _), sum_zmod3,
      hn, hn, hn, show -(0 : ZMod 3) = 0 by decide, show -(1 : ZMod 3) = 2 by decide,
      show -(2 : ZMod 3) = 1 by decide]
    ring
  omega

theorem M_vals {f0 : L} (hf0 : f0 ∈ Lambda pl S c a) :
    X.MM f0 0 = 2 ∧ ((X.MM f0 1 = 0 ∧ X.MM f0 2 = 0) ∨ (X.MM f0 1 = 3 ∧ X.MM f0 2 = 0) ∨
      (X.MM f0 1 = 0 ∧ X.MM f0 2 = 3)) := by
  have hb := X.M_bound hf0
  have m0 := X.MM_mod hf0 0
  have m1 := X.MM_mod hf0 1
  have m2 := X.MM_mod hf0 2
  rw [if_pos rfl] at m0
  rw [if_neg (by decide)] at m1 m2
  set A := X.MM f0 0
  set B := X.MM f0 1
  set C := X.MM f0 2
  have sq : ∀ n : ℕ, n ≤ n ^ 2 := fun n => Nat.le_self_pow (by norm_num) n
  have sA := sq A
  have sB := sq B
  have sC := sq C
  have hA : A ≤ 4 := by nlinarith
  have hB : B ≤ 4 := by nlinarith
  have hC : C ≤ 4 := by nlinarith
  interval_cases A <;> interval_cases B <;> interval_cases C <;> omega

/-- `a₀ = |f ∩ Ω| = ∑_d MM d`. -/
lemma a0_sum {f : L} (hf : f ∈ Lambda pl S c a) :
    a081 pl S c a f = X.MM f 0 + X.MM f 1 + X.MM f 2 := by
  unfold a081
  rw [card_eq_sum_card_fiberwise (f := X.cP) (t := univ) (fun _ _ => mem_univ _)]
  simp only [filter_filter]
  rw [← Equiv.sum_comp (Equiv.addLeft (X.cL f)), sum_zmod3]
  rfl

/-! ### `σ⁻¹` negates the classes -/

lemma ix_pow_gen {g : Collineation pl} (hg : g ∈ S) (k : ℕ) : X.ix (g ^ k) = k * X.ix g := by
  induction k with
  | zero => rw [pow_zero, Nat.cast_zero, zero_mul]; exact X.ix_N X.nd.Nc.one_mem
  | succ k ih => rw [pow_succ, X.ix_mul (S.pow_mem hg k) hg, ih, Nat.cast_succ]; ring

lemma inv_ix {g : Collineation pl} (hg : g ∈ S) : X.inv.ix g = - X.ix g := by
  have hs := X.ix_spec hg
  set v := (X.ix g).val with hv
  have hσv : X.σ ^ v ∈ S := S.pow_mem X.σS v
  have hnS : g * (X.σ ^ v)⁻¹ ∈ S := S.mul_mem hg (S.inv_mem hσv)
  have e : (⟨g * (X.σ ^ v)⁻¹, hnS⟩ : S) = ⟨g, hg⟩ * (X.σs ^ v)⁻¹ := Subtype.ext (by simp [σs])
  have hn : g * (X.σ ^ v)⁻¹ ∈ X.nd.Nc := X.nd.mem_Nc.2 ⟨hnS, by rw [e]; exact hs⟩
  have h1 : X.inv.ix X.σ⁻¹ = 1 := X.inv.ix_σ
  have h2 : X.inv.ix X.σ = -1 := by
    have := X.inv.ix_inv (S.inv_mem X.σS)
    rw [inv_inv, h1] at this
    exact this
  have hsplit : (g * (X.σ ^ v)⁻¹) * X.σ ^ v = g := by group
  have := X.inv.ix_mul hnS hσv
  rw [hsplit, X.inv.ix_N hn, X.inv.ix_pow_gen X.σS, h2, hv, ZMod.natCast_zmod_val] at this
  rw [this]
  ring

lemma inv_clsA {R : P} (hR : pl.inc R a) : X.inv.clsA R = - X.clsA R := by
  obtain ⟨h, hh, rfl⟩ := X.hF.trans X.R0 R X.R0_inc hR
  have e1 : X.inv.clsA (h.toP X.R0) = X.inv.ix h := X.inv.clsA_eq hh rfl
  rw [e1, X.clsA_eq hh rfl, X.inv_ix hh]

lemma inv_cP {q : P} (hq : q ≠ c) : X.inv.cP q = - X.cP q := by
  obtain ⟨R, m, hR, hcm, hqm, hRm⟩ := X.cP_exists hq
  rw [X.inv.cP_eq hq hR hcm hqm hRm, X.cP_eq hq hR hcm hqm hRm, X.inv_clsA hR]

lemma inv_cL {m : L} (hm : m ≠ a) : X.inv.cL m = - X.cL m := by
  obtain ⟨R, hRm, hRa⟩ := pl.exists_point m a
  rw [X.inv.cL_eq hm hRa hRm, X.cL_eq hm hRa hRm, X.inv_clsA hRa]

lemma inv_MM {f : L} (hf : f ∈ Lambda pl S c a) (d : ZMod 3) : X.inv.MM f d = X.MM f (-d) := by
  unfold MM
  congr 1
  refine filter_congr fun q hq => and_congr_right fun _ => ?_
  rw [X.inv_cP (omega_sub hq).1, X.inv_cL (lambda_sub hf).1]
  constructor <;> intro h <;> linear_combination -h

lemma count_eq (f : L) (k : ZMod 3) :
    ((Omega pl S c a).filter fun q => pl.inc q f ∧ X.cP q = k).card = X.MM f (k - X.cL f) := by
  unfold MM
  congr 1
  refine filter_congr fun q _ => and_congr_right fun _ => ?_
  rw [add_sub_cancel]

/-- **Lemma 5.2 (1)**: after replacing `σ` by `σ⁻¹` if necessary, a line `f ∈ Λ` meets the class
`W^k` in `2 [k = cl f] + 3 e(cl f, k)` points, with `e = S81.eps cyc` for the type `cyc` given by
`a₀ = S81.a0 cyc`. -/
theorem split {cyc : Bool} (hxa : ∀ f ∈ Lambda pl S c a, (a081 pl S c a f : ℤ) = S81.a0 cyc) :
    ∃ Y : Sig S z c a, (Y = X ∨ Y = X.inv) ∧ ∀ f ∈ Lambda pl S c a, ∀ k : ZMod 3,
      (((Omega pl S c a).filter fun q => pl.inc q f ∧ Y.cP q = k).card : ℤ) =
        2 * S81.ind (k = Y.cL f) + 3 * S81.eps cyc (Y.cL f) k := by
  obtain ⟨f0, hf0⟩ := card_pos.1 (by rw [card_lambda X.hF]; norm_num)
  have hv := X.M_vals hf0
  have ha := hxa f0 hf0
  rw [X.a0_sum hf0] at ha
  unfold S81.a0 at ha
  -- the per-`d` values for `Y`, from which everything follows
  have key : ∀ Y : Sig S z c a, (∀ d : ZMod 3, (Y.MM f0 d : ℤ) =
      2 * S81.ind (d = 0) + 3 * S81.eps cyc 0 d) →
      ∀ f ∈ Lambda pl S c a, ∀ k : ZMod 3,
      (((Omega pl S c a).filter fun q => pl.inc q f ∧ Y.cP q = k).card : ℤ) =
        2 * S81.ind (k = Y.cL f) + 3 * S81.eps cyc (Y.cL f) k := by
    intro Y hY f hf k
    rw [Y.count_eq, Y.MM_const hf0 hf, hY, ind_shift k (Y.cL f), eps_shift cyc k (Y.cL f)]
  obtain ⟨h0, h12⟩ := hv
  rcases h12 with ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩
  · have hc : cyc = false := by
      cases cyc
      · rfl
      · rw [h0, h1, h2] at ha; norm_num at ha
    refine ⟨X, Or.inl rfl, key X fun d => ?_⟩
    subst hc
    rcases zmod3_cases d with rfl | rfl | rfl <;>
      simp [S81.ind, S81.eps, h0, h1, h2] <;> decide
  · have hc : cyc = true := by
      cases cyc
      · rw [h0, h1, h2] at ha; norm_num at ha
      · rfl
    refine ⟨X, Or.inl rfl, key X fun d => ?_⟩
    subst hc
    rcases zmod3_cases d with rfl | rfl | rfl <;>
      simp [S81.ind, S81.eps, h0, h1, h2] <;> decide
  · have hc : cyc = true := by
      cases cyc
      · rw [h0, h1, h2] at ha; norm_num at ha
      · rfl
    refine ⟨X.inv, Or.inr rfl, key X.inv fun d => ?_⟩
    subst hc
    rw [X.inv_MM hf0]
    rcases zmod3_cases d with rfl | rfl | rfl
    · rw [show -(0 : ZMod 3) = 0 by decide]; simp [S81.ind, S81.eps, h0] <;> decide
    · rw [show -(1 : ZMod 3) = 2 by decide]; simp [S81.ind, S81.eps, h2] <;> decide
    · rw [show -(2 : ZMod 3) = 1 by decide]; simp [S81.ind, S81.eps, h1] <;> decide

/-! ### `κ` and `η` -/

/-- `κ_k(i)`: the lines of `Λ^k` through `p0 i`. -/
noncomputable def kap (p0 : Fin 8 → P) (i : Fin 8) (k : ZMod 3) : ℕ :=
  ((Lambda pl S c a).filter fun m => pl.inc (p0 i) m ∧ X.cL m = k).card

/-- `η_k(j)`: the points of `W^k` on `ℓ0 j`. -/
noncomputable def eta (ℓ0 : Fin 8 → L) (j : Fin 8) (k : ZMod 3) : ℕ :=
  ((Omega pl S c a).filter fun q => pl.inc q (ℓ0 j) ∧ X.cP q = k).card

/-- **Lemma 5.2 (3)**: `∑_k κ_k(i) = c_i`. -/
theorem sum_kap {p p0 : Fin 8 → P} (hp0 : ∀ i, p0 i ∈ orbP S (p i)) (i : Fin 8) :
    ∑ k, X.kap p0 i k = cc81 pl S c a p i := by
  unfold kap
  rw [← lam_through_R X.hF (hp0 i),
    card_eq_sum_card_fiberwise (f := X.cL) (t := univ) (fun _ _ => mem_univ _)]
  simp only [filter_filter]

/-- **Lemma 5.2 (3)**: `∑_k η_k(j) = w_j`. -/
theorem sum_eta {ℓ ℓ0 : Fin 8 → L} (hl0 : ∀ j, ℓ0 j ∈ orbL S (ℓ j)) (j : Fin 8) :
    ∑ k, X.eta ℓ0 j k = ww81 pl S c a ℓ j := by
  unfold eta ww81
  rw [← inter_T (om_inv X.hF) (hl0 j),
    card_eq_sum_card_fiberwise (f := X.cP) (t := univ) (fun _ _ => mem_univ _)]
  simp only [filter_filter]

end Sig


/-! ## The hypothesis with `σ` oriented, the classes counted, and `κ`, `η` defined -/

/-- `NEqsRest` without the two splittings `∑_c κ = c`, `∑_c η = w` (`sum_kap`, `sum_eta`). -/
def NEqs10 (x : S81.Data) : Prop :=
  (∀ t c, ∑ i, (x.κ i (c - t) : ℤ) = 3 - S81.ind (t = c) - S81.eps x.cyc c t) ∧
  (∀ c, ∑ t, ∑ i, (x.κ i (c - t) : ℤ) ^ 2 = 10 - 3 * ∑ d, S81.eps x.cyc c d) ∧
  (∀ c c', c ≠ c' → ∑ t, ∑ i, (x.κ i (c - t) : ℤ) * x.κ i (c' - t) =
      3 - 2 * (S81.eps x.cyc c c' + S81.eps x.cyc c' c)) ∧
  (∀ d c, ∑ j, (x.η j (c - d) : ℤ) = 3 - S81.ind (d = c) - S81.eps x.cyc d c) ∧
  (∀ c, ∑ d, ∑ j, (x.η j (c - d) : ℤ) ^ 2 = 10 - 3 * ∑ d, S81.eps x.cyc d c) ∧
  (∀ c c', c ≠ c' → ∑ d, ∑ j, (x.η j (c - d) : ℤ) * x.η j (c' - d) =
      3 - 2 * (S81.eps x.cyc c c' + S81.eps x.cyc c' c)) ∧
  (∀ i d, ∑ j, (x.b i j d : ℤ) = 9 - S81.ind (0 = d) - x.κ i d) ∧
  (∀ i, ∑ j, ∑ d, (x.b i j d : ℤ) ^ 2 = 50 - 3 * ∑ c, (x.κ i c : ℤ) ^ 2) ∧
  (∀ i c, ∑ j, ∑ d, (x.b i j d : ℤ) * x.η j (c - d) =
      9 - S81.ind (0 = c) - 2 * x.κ i c - 3 * ∑ c', S81.eps x.cyc c' c * x.κ i c') ∧
  (∀ i i' s, i ≠ i' → ∑ j, ∑ d, (x.b i j d : ℤ) * x.b i' j (d - s) =
      27 - 3 * S81.ind (s = 0) - 3 * ∑ c, (x.κ i c : ℤ) * x.κ i' (c - s))
/-- The data of Lemma 5.2 for `Y`: `κ = kap`, `η = eta`, `b = bN` (the rest from `x`). -/
noncomputable def Sig.data {S : Subgroup (Collineation pl)} {z : Collineation pl} {c : P} {a : L}
    (Y : Sig S z c a) (x : S81.Data) (p0 : Fin 8 → P) (ℓ0 : Fin 8 → L) : S81.Data :=
  { x with κ := Y.kap p0, η := Y.eta ℓ0, b := Y.nd.bN Y.σ p0 ℓ0 }

/-- `Reduction81R''` where the hand argument receives the oriented `σ` (`Y`), type-`0`
representatives, and Lemma 5.2 (1) for `Λ`: `|f ∩ W^k| = 2 [k = cl f] + 3 e(cl f, k)`; it must
prove the remaining ten equations of Lemma 5.2 (2) for `κ = kap`, `η = eta`, `b = bN`. -/
def Reduction81R''' (pl : ProjectivePlane P L 26) : Prop :=
  ∀ S : Subgroup (Collineation pl), Nat.card S = 81 → ∀ z c a, S81Frame S z c a →
    (∀ g ∈ S, (∀ h ∈ S, Commute g h) → g ∈ Subgroup.zpowers z) →
    (univ.filter fun v => v ∈ S ∧ v.IsFano).card = 18 →
    (Omega pl S c a).card = 27 →
    (∀ q ∈ Omega pl S c a, ∀ q' ∈ Omega pl S c a, ∃ h ∈ S, h.toP q = q') →
    (∀ q ∈ offPL pl c a, q ∉ Omega pl S c a → S ⊓ stab pl q = ⊥) →
    Nat.card (commutator S) = 9 →
    (∀ v (hvS : v ∈ S), v.IsFano → (⟨v, hvS⟩ : S) ∉ commutator S) →
    (∀ x (hxS : x ∈ S), orderOf x = 3 → x.IsFano → ∀ v (hvS : v ∈ S), v.IsFano →
      (⟨v, hvS⟩ : S) * (⟨x, hxS⟩ : S)⁻¹ ∈ commutator S ∨
        (⟨v, hvS⟩ : S) * (⟨x, hxS⟩ : S) ∈ commutator S) →
    (∀ m, pl.inc c m → m ≠ a → ((Omega pl S c a).filter fun q => pl.inc q m).card = 1) →
    (Lambda pl S c a).card = 27 →
    (∀ m ∈ Lambda pl S c a, ∀ m' ∈ Lambda pl S c a, ∃ h ∈ S, h.toL m = m') →
    (∀ m ∈ offPL' pl c a, m ∉ Lambda pl S c a → S ⊓ stabL pl m = ⊥) →
    (∀ R, pl.inc R a → ((Lambda pl S c a).filter fun m => pl.inc R m).card = 1) →
    ∀ p ℓ, Reps81 S c a p → RepsL81 S c a ℓ →
    ∀ x : S81.Data, S81.OrbitEqs x → x.c = cc81 pl S c a p → x.w = ww81 pl S c a ℓ →
    x.A = AA81 pl S p ℓ → (∀ f ∈ Lambda pl S c a, (a081 pl S c a f : ℤ) = S81.a0 x.cyc) →
    ∀ Y : Sig S z c a, ∀ (p0 : Fin 8 → P) (ℓ0 : Fin 8 → L), (∀ i, p0 i ∈ orbP S (p i)) →
    (∀ j, ℓ0 j ∈ orbL S (ℓ j)) → (∀ i, Y.cP (p0 i) = 0) → (∀ j, Y.cL (ℓ0 j) = 0) →
    (∀ f ∈ Lambda pl S c a, ∀ k : ZMod 3,
      (((Omega pl S c a).filter fun q => pl.inc q f ∧ Y.cP q = k).card : ℤ) =
        2 * S81.ind (k = Y.cL f) + 3 * S81.eps x.cyc (Y.cL f) k) →
    NEqs10 (Y.data x p0 ℓ0)

theorem reductionR''_of_R''' (h : Reduction81R''' pl) : Reduction81R'' pl := by
  intro S hS z c a hF h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 h12 h13 p ℓ hp hl x hx hxc hxw hxA hxa X
    p0 ℓ0 hp0 hl0 hp0c hl0c
  obtain ⟨Y, hY, hsplit⟩ := X.split hxa
  have hp' := reps_of_mem hF hp hp0
  have hl' := repsL_of_mem hF hl hl0
  have hpc : ∀ i, p0 i ≠ c := fun i => by
    have := hp'.mem i
    simp only [Reg81, offPL, mem_filter, mem_univ, true_and] at this
    exact this.1.1
  have hla : ∀ j, ℓ0 j ≠ a := fun j => by
    have := (hl'.mem j).1
    simp only [offPL', mem_filter, mem_univ, true_and] at this
    exact this.1
  have hY0 : (∀ i, Y.cP (p0 i) = 0) ∧ ∀ j, Y.cL (ℓ0 j) = 0 := by
    rcases hY with rfl | rfl
    · exact ⟨hp0c, hl0c⟩
    · exact ⟨fun i => by rw [X.inv_cP (hpc i), hp0c, neg_zero],
        fun j => by rw [X.inv_cL (hla j), hl0c, neg_zero]⟩
  have h10' := h S hS z c a hF h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 h12 h13 p ℓ hp hl x hx hxc hxw
    hxA hxa Y p0 ℓ0 hp0 hl0 hY0.1 hY0.2 hsplit
  refine ⟨Y, hY, Y.data x p0 ℓ0, rfl, rfl, rfl, rfl, rfl, ?_⟩
  unfold NEqsRest
  exact ⟨fun i => by
      show ∑ k, Y.kap p0 i k = x.c i
      rw [Y.sum_kap hp0 i, hxc],
    fun j => by
      show ∑ k, Y.eta ℓ0 j k = x.w j
      rw [Y.sum_eta hl0 j, hxw], h10'⟩

/-- **Theorem 1.5** from Cigić's results, the two computations and `Reduction81R'''`. -/
theorem theorem_1_5_R''' (hC : Cigic pl) (hR81 : Reduction81R''' pl) (hc81 : Computation81)
    (hc75 : Computation75) :
    (∃ a ≤ 3, Nat.card (Collineation pl) = 3 ^ a) ∨
      Nat.card (Collineation pl) = 5 ∨ Nat.card (Collineation pl) = 25 ∨
      Nat.card (Collineation pl) = 13 ∨
      (Nat.card (Collineation pl) = 15 ∧ IsCyclic (Collineation pl)) ∨
      (Nat.card (Collineation pl) = 39 ∧ ¬ ∀ x y : Collineation pl, Commute x y) ∨
      (Nat.card (Collineation pl) = 75 ∧ (¬ ∀ x y : Collineation pl, Commute x y) ∧
        ∀ ρ : Collineation pl, orderOf ρ = 3 → ¬ IsTypeA7 ⊤ ρ) :=
  theorem_1_5_R'' hC (reductionR''_of_R''' hR81) hc81 hc75

end Order26
