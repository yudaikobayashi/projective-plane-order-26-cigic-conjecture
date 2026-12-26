import Order26.Struct81

/-!
# Lemma 5.2: the `N`-classes, the types, and type-`0` representatives

* `z_mem_comm`: `Z(S) = ⟨z⟩ ≤ Φ` (Lemma 5.1 (3)), so `z ∈ N`.
* `Sig`: a choice of `σ ∈ S ∖ N`; `ix g ∈ ℤ/3` with `g ∈ N σ^{ix g}` is a homomorphism on `S`.
* `clsA`: the class of a point of `L` (its `N`-orbit, numbered by `σ`): `clsA (g R) = clsA R + ix g`,
  so `N` keeps the class and `σ` raises it by `1`; `clsA R = clsA R'` iff `R, R'` are in one
  `N`-orbit (`clsA_iff`).
* Fano subgroups (`clsF`): the `3` fixed points on `L` of a Fano element have one class
  (`fix_same`, uses `z ∈ N`); `clsF (g v g⁻¹) = clsF v + ix g`, and `clsF v = clsF v'` iff
  `⟨v⟩, ⟨v'⟩` are conjugate under `N` (`clsF_iff`): the `9` Fano subgroups form `3` `N`-classes,
  cycled by `σ`.
* `cP q` (class of `Pq ∩ L`, the type of a regular point) and `cL m` (class of `m ∩ L`), with the
  same shift rule; type-`0` representatives of the regular `S`-orbits (`exists_type0`).
-/

open Finset
open scoped Classical

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

namespace Order26

/-! ## The index modulo a normal subgroup of index `3` -/

section group

variable {G : Type*} [Group G] [Finite G] {K : Subgroup G} {y : G}

lemma eidx_eq3 (hy3 : y ^ 3 ∈ K) (hy : y ∉ K) {g : G} {k : ZMod 3}
    (h : g * (y ^ k.val)⁻¹ ∈ K) : eidx K y g = k := by
  have hex : ∃ k : ZMod 3, g * (y ^ k.val)⁻¹ ∈ K := ⟨k, h⟩
  unfold eidx
  rw [dif_pos hex]
  have h0 := Classical.choose_spec hex
  have h1 : y ^ (Classical.choose hex).val * (y ^ k.val)⁻¹ ∈ K := by
    have := K.mul_mem (K.inv_mem h0) h
    convert this using 1
    group
  exact ZMod.val_injective 3 (pow_sub_mem hy3 hy (ZMod.val_lt _) (ZMod.val_lt _) h1)

lemma eidx_spec3 (hy3 : y ^ 3 ∈ K) (hy : y ∉ K) {g : G}
    (hc : ∃ d : ℕ, d < 3 ∧ g * (y ^ d)⁻¹ ∈ K) : g * (y ^ (eidx K y g).val)⁻¹ ∈ K := by
  obtain ⟨d, hd, hk⟩ := hc
  have hv : ((d : ZMod 3)).val = d := by rw [ZMod.val_natCast, Nat.mod_eq_of_lt hd]
  rw [eidx_eq3 hy3 hy (k := (d : ZMod 3)) (by rwa [hv]), hv]
  exact hk

lemma eidx_mul3 [K.Normal] (hy3 : y ^ 3 ∈ K) (hy : y ∉ K) {g h : G}
    (hg : g * (y ^ (eidx K y g).val)⁻¹ ∈ K) (hh : h * (y ^ (eidx K y h).val)⁻¹ ∈ K) :
    eidx K y (g * h) = eidx K y g + eidx K y h := by
  apply eidx_eq3 hy3 hy
  have h3 : ((y : G ⧸ K)) ^ 3 = 1 := by
    rw [← QuotientGroup.mk_pow, QuotientGroup.eq_one_iff]; exact hy3
  rw [← QuotientGroup.eq_one_iff] at hg hh ⊢
  rw [QuotientGroup.mk_mul, QuotientGroup.mk_inv, QuotientGroup.mk_pow, mul_inv_eq_one] at hg hh
  rw [QuotientGroup.mk_mul, QuotientGroup.mk_mul, QuotientGroup.mk_inv, QuotientGroup.mk_pow, hg,
    hh, ZMod.val_add, pow_mod_eq_of_pow_eq_one h3, pow_add, mul_inv_cancel]

end group

variable {P L : Type*} [Fintype P] [Fintype L] {pl : ProjectivePlane P L 26}

open Collineation

section frame

variable {S : Subgroup (Collineation pl)} {z : Collineation pl} {c : P} {a : L}

/-- **Lemma 5.1 (3)**: `Z(S) = ⟨z⟩ ≤ Φ = [S, S]`. A non-trivial normal subgroup of the `3`-group
`S` meets the centre. -/
theorem z_mem_comm (hF : S81Frame S z c a) (hS : Nat.card S = 81) :
    (⟨z, hF.mem⟩ : S) ∈ commutator S := by
  have : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩
  have hp : IsPGroup 3 S := IsPGroup.of_card (n := 4) (by rw [hS]; norm_num)
  haveI := hp.isNilpotent
  have hne : commutator S ≠ ⊥ := by
    intro h
    have := card_commutator hF hS
    rw [h, Subgroup.card_bot] at this
    norm_num at this
  obtain ⟨g, hg1⟩ := Subgroup.ne_bot_iff_exists_ne_one.1
    (Group.IsNilpotent.inf_center_ne_bot_of_normal hne)
  have hgC : (g : S) ∈ commutator S := (Subgroup.mem_inf.1 g.2).1
  have hgZ : (g : S) ∈ Subgroup.center S := (Subgroup.mem_inf.1 g.2).2
  set g' : S := (g : S) with hg'
  have hg'1 : (g' : Collineation pl) ≠ 1 := by
    intro e
    apply hg1
    apply Subtype.ext
    exact Subtype.ext e
  have hcomm : ∀ h ∈ S, Commute (g' : Collineation pl) h := fun h hh => by
    have := Subgroup.mem_center_iff.1 hgZ ⟨h, hh⟩
    exact congrArg Subtype.val this.symm
  have hz := center_eq hF hS g'.2 hcomm
  have hcard : Nat.card (Subgroup.zpowers z) = 3 := by rw [Nat.card_zpowers, hF.order]
  have hg3 : orderOf (g' : Collineation pl) = 3 := orderOf_eq_three (Or.inr hcard) hz hg'1
  have heq : Subgroup.zpowers (g' : Collineation pl) = Subgroup.zpowers z :=
    Subgroup.eq_of_le_of_card_ge ((Subgroup.zpowers_le).2 hz)
      (by rw [hcard, Nat.card_zpowers, hg3])
  have hzg : z ∈ Subgroup.zpowers (g' : Collineation pl) := heq ▸ Subgroup.mem_zpowers z
  obtain ⟨k, hk⟩ := Subgroup.mem_zpowers_iff.1 hzg
  have e : (⟨z, hF.mem⟩ : S) = g' ^ k := Subtype.ext (by rw [Subgroup.coe_zpow, hk])
  rw [e]
  exact (commutator S).zpow_mem hgC k

lemma exists_on (a : L) : ∃ R, pl.inc R a := by
  obtain ⟨R, hR⟩ := Finset.card_pos.1 (by rw [pl.card_on_line a]; norm_num)
  exact ⟨R, (mem_filter.1 hR).2⟩

lemma inc_map (h : Collineation pl) {q : P} {m : L} (hqm : pl.inc q m) :
    pl.inc (h.toP q) (h.toL m) := (h.inc_iff q m).2 hqm

end frame

/-- A choice of `σ ∈ S ∖ N` (with the frame and the `N`-data). -/
structure Sig (S : Subgroup (Collineation pl)) (z : Collineation pl) (c : P) (a : L) where
  hF : S81Frame S z c a
  hS : Nat.card S = 81
  nd : NData S
  σ : Collineation pl
  σS : σ ∈ S
  σN : (⟨σ, σS⟩ : S) ∉ nd.N

section frame2

variable {S : Subgroup (Collineation pl)} {z : Collineation pl} {c : P} {a : L}

lemma exists_sig (hF : S81Frame S z c a) (hS : Nat.card S = 81) (nd : NData S) :
    ∃ X : Sig S z c a, X.nd = nd := by
  obtain ⟨s, hs⟩ : ∃ s : S, s ∉ nd.N := by
    by_contra h
    push Not at h
    have : nd.N = ⊤ := eq_top_iff.2 fun g _ => h g
    have h27 := nd.card
    rw [this, Subgroup.card_top, hS] at h27
    norm_num at h27
  exact ⟨⟨hF, hS, nd, s, s.2, hs⟩, rfl⟩

end frame2

namespace Sig

variable {S : Subgroup (Collineation pl)} {z : Collineation pl} {c : P} {a : L}
  (X : Sig S z c a)

/-- `σ` as an element of `S`. -/
def σs : S := ⟨X.σ, X.σS⟩

lemma σ3 : X.σs ^ 3 ∈ X.nd.N := X.nd.DN (cube_mem X.hF X.hS _)

lemma cover (s : S) : ∃ d : ℕ, d < 3 ∧ s * (X.σs ^ d)⁻¹ ∈ X.nd.N :=
  haveI := X.nd.normal
  exists_coset X.hS X.nd.card X.σN s

/-- `ix g ∈ ℤ/3` with `g ∈ N σ^{ix g}` (`0` off `S`). -/
noncomputable def ix (g : Collineation pl) : ZMod 3 :=
  if h : g ∈ S then eidx X.nd.N X.σs ⟨g, h⟩ else 0

lemma ix_of {g : Collineation pl} (h : g ∈ S) : X.ix g = eidx X.nd.N X.σs ⟨g, h⟩ := by
  unfold ix; rw [dif_pos h]

lemma ix_spec {g : Collineation pl} (h : g ∈ S) :
    (⟨g, h⟩ : S) * (X.σs ^ (X.ix g).val)⁻¹ ∈ X.nd.N := by
  rw [X.ix_of h]; exact eidx_spec3 X.σ3 X.σN (X.cover _)

lemma ix_eq {g : Collineation pl} (h : g ∈ S) {k : ZMod 3}
    (hk : (⟨g, h⟩ : S) * (X.σs ^ k.val)⁻¹ ∈ X.nd.N) : X.ix g = k := by
  rw [X.ix_of h]; exact eidx_eq3 X.σ3 X.σN hk

theorem ix_mul {g h : Collineation pl} (hg : g ∈ S) (hh : h ∈ S) :
    X.ix (g * h) = X.ix g + X.ix h := by
  haveI := X.nd.normal
  rw [X.ix_of (S.mul_mem hg hh), X.ix_of hg, X.ix_of hh]
  exact eidx_mul3 (g := (⟨g, hg⟩ : S)) (h := (⟨h, hh⟩ : S)) X.σ3 X.σN
    (eidx_spec3 X.σ3 X.σN (X.cover _)) (eidx_spec3 X.σ3 X.σN (X.cover _))

lemma ix_N {g : Collineation pl} (hg : g ∈ X.nd.Nc) : X.ix g = 0 := by
  obtain ⟨h, hN⟩ := X.nd.mem_Nc.1 hg
  exact X.ix_eq h (by simpa using hN)

lemma mem_of_ix {g : Collineation pl} (hg : g ∈ S) (h0 : X.ix g = 0) : g ∈ X.nd.Nc := by
  have := X.ix_spec hg
  rw [h0] at this
  exact X.nd.mem_Nc.2 ⟨hg, by simpa using this⟩

lemma ix_σ : X.ix X.σ = 1 :=
  X.ix_eq X.σS (by
    rw [show (1 : ZMod 3).val = 1 from rfl, pow_one]
    show X.σs * X.σs⁻¹ ∈ X.nd.N
    rw [mul_inv_cancel]; exact X.nd.N.one_mem)

lemma ix_pow (k : ℕ) : X.ix (X.σ ^ k) = k := by
  induction k with
  | zero => rw [pow_zero, Nat.cast_zero]; exact X.ix_N X.nd.Nc.one_mem
  | succ k ih =>
    rw [pow_succ, X.ix_mul (S.pow_mem X.σS k) X.σS, ih, X.ix_σ, Nat.cast_succ]

lemma ix_inv {g : Collineation pl} (hg : g ∈ S) : X.ix g⁻¹ = - X.ix g := by
  have := X.ix_mul (S.inv_mem hg) hg
  rw [inv_mul_cancel, X.ix_N X.nd.Nc.one_mem] at this
  linear_combination -this

lemma z_Nc : z ∈ X.nd.Nc := X.nd.D_Nc X.hF.mem (z_mem_comm X.hF X.hS)

lemma ix_z : X.ix z = 0 := X.ix_N X.z_Nc

/-- The stabiliser in `S` of a point of `L` lies in `N`. -/
lemma stab_Nc {R : P} (hR : pl.inc R a) {v : Collineation pl} (hvS : v ∈ S)
    (hvR : v.toP R = R) : v ∈ X.nd.Nc := by
  by_cases hv1 : v = 1
  · subst hv1; exact X.nd.Nc.one_mem
  have hm : v ∈ S ⊓ stab pl R := Subgroup.mem_inf.2 ⟨hvS, hvR⟩
  have h3 := orderOf_eq_three (Or.inr (X.hF.stab3 R hR)) hm hv1
  exact X.nd.mem_Nc.2 ⟨hvS, X.nd.fano v hvS (X.hF.stabFano R hR v hm h3)⟩

/-! ### The classes of the points of `L` -/

/-- A base point of `L`. -/
noncomputable def R0 (X : Sig S z c a) : P := Classical.choose (exists_on (pl := pl) a)

lemma R0_inc (X : Sig S z c a) : pl.inc X.R0 a := Classical.choose_spec (exists_on (pl := pl) a)

/-- The class of a point `R` of `L`: `ix h` for any `h ∈ S` with `h R₀ = R`. -/
noncomputable def clsA (R : P) : ZMod 3 :=
  if h : ∃ g ∈ S, g.toP X.R0 = R then X.ix (Classical.choose h) else 0

lemma clsA_eq {g : Collineation pl} (hg : g ∈ S) {R : P} (hR : g.toP X.R0 = R) :
    X.clsA R = X.ix g := by
  have hex : ∃ g ∈ S, g.toP X.R0 = R := ⟨g, hg, hR⟩
  unfold clsA
  rw [dif_pos hex]
  have hc := Classical.choose_spec hex
  generalize Classical.choose hex = h1 at hc ⊢
  obtain ⟨h1S, h1R⟩ := hc
  have hmem : h1⁻¹ * g ∈ S := S.mul_mem (S.inv_mem h1S) hg
  have hv : h1⁻¹ * g ∈ X.nd.Nc := X.stab_Nc X.R0_inc hmem (by
    show h1.toP⁻¹ (g.toP X.R0) = X.R0
    rw [hR, ← h1R, Equiv.Perm.inv_def, Equiv.symm_apply_apply])
  have := X.ix_mul h1S hmem
  rw [mul_inv_cancel_left, X.ix_N hv, add_zero] at this
  exact this.symm

/-- **`σ` cycles the classes**: `clsA (g R) = clsA R + ix g` for `g ∈ S`. -/
theorem clsA_move {g : Collineation pl} (hg : g ∈ S) {R : P} (hR : pl.inc R a) :
    X.clsA (g.toP R) = X.clsA R + X.ix g := by
  obtain ⟨h, hh, rfl⟩ := X.hF.trans X.R0 R X.R0_inc hR
  rw [X.clsA_eq hh rfl, X.clsA_eq (S.mul_mem hg hh) (R := g.toP (h.toP X.R0)) rfl, X.ix_mul hg hh, add_comm]

lemma clsA_N {g : Collineation pl} (hg : g ∈ X.nd.Nc) {R : P} (hR : pl.inc R a) :
    X.clsA (g.toP R) = X.clsA R := by
  rw [X.clsA_move (X.nd.Nc_le hg) hR, X.ix_N hg, add_zero]

lemma clsA_σ {R : P} (hR : pl.inc R a) : X.clsA (X.σ.toP R) = X.clsA R + 1 := by
  rw [X.clsA_move X.σS hR, X.ix_σ]

/-- The classes are the `N`-orbits on `L`. -/
theorem clsA_iff {R R' : P} (hR : pl.inc R a) (hR' : pl.inc R' a) :
    X.clsA R = X.clsA R' ↔ ∃ g ∈ X.nd.Nc, g.toP R = R' := by
  constructor
  · intro H
    obtain ⟨h, hh, rfl⟩ := X.hF.trans R R' hR hR'
    rw [X.clsA_move hh hR] at H
    exact ⟨h, X.mem_of_ix hh (by linear_combination -H), rfl⟩
  · rintro ⟨g, hg, rfl⟩
    exact (X.clsA_N hg hR).symm

lemma inc_a (X : Sig S z c a) {g : Collineation pl} (hg : g ∈ S) {R : P} (hR : pl.inc R a) : pl.inc (g.toP R) a := by
  have := inc_map g hR
  rwa [X.hF.fixa g hg] at this

/-! ### Fano subgroups -/

/-- The `3` fixed points on `L` of a Fano element of `S` have one class (they are `R, zR, z²R`,
and `z ∈ N`). -/
theorem fix_same {v : Collineation pl} (hvS : v ∈ S) (hvF : v.IsFano) {R R' : P}
    (hR : pl.inc R a) (hR' : pl.inc R' a) (hvR : v.toP R = R) (hvR' : v.toP R' = R') :
    X.clsA R = X.clsA R' := by
  have hz3 : z ^ 3 = 1 := by rw [← X.hF.order]; exact pow_orderOf_eq_one z
  have hnf : ∀ y, pl.inc y a → z.toP y ≠ y := fun y hy e => by
    have : y ∈ z.fixedPts := mem_fixedPts.2 e
    rw [X.hF.fixP, mem_singleton] at this
    exact X.hF.nonInc (this ▸ hy)
  have hfix : ∀ y, v.toP y = y → v.toP (z.toP y) = z.toP y := fun y hy => by
    have := congrArg (fun g : Collineation pl => g.toP y) (X.hF.central v hvS).eq
    simp only [mul_toP, Equiv.Perm.mul_apply, hy] at this
    exact this
  have hzR := X.inc_a X.hF.mem hR
  have hzzR := X.inc_a X.hF.mem hzR
  have h1 : R ≠ z.toP R := fun e => hnf R hR e.symm
  have h2 : z.toP R ≠ z.toP (z.toP R) := fun e => h1 (z.toP.injective e)
  have h3 : R ≠ z.toP (z.toP R) := by
    intro e
    have : (z ^ 3).toP R = R := by rw [hz3]; rfl
    have e3 : (z ^ 3).toP R = z.toP (z.toP (z.toP R)) := by
      rw [pow_three]; rfl
    rw [e3, ← e] at this
    exact hnf R hR this
  have hT : ({R, z.toP R, z.toP (z.toP R)} : Finset P) ⊆
      v.fixedPts.filter fun y => pl.inc y a := by
    intro y hy
    simp only [mem_insert, mem_singleton] at hy
    simp only [mem_filter, mem_fixedPts]
    rcases hy with rfl | rfl | rfl
    · exact ⟨hvR, hR⟩
    · exact ⟨hfix _ hvR, hzR⟩
    · exact ⟨hfix _ (hfix _ hvR), hzzR⟩
  have hTc : ({R, z.toP R, z.toP (z.toP R)} : Finset P).card = 3 :=
    Finset.card_eq_three.2 ⟨_, _, _, h1, h3, h2, rfl⟩
  have heq := eq_of_subset_of_card_le hT (by rw [fano_on_line hvF (X.hF.fixa v hvS), hTc])
  have hR'T : R' ∈ ({R, z.toP R, z.toP (z.toP R)} : Finset P) := by
    rw [heq]; exact mem_filter.2 ⟨mem_fixedPts.2 hvR', hR'⟩
  simp only [mem_insert, mem_singleton] at hR'T
  rcases hR'T with rfl | rfl | rfl
  · rfl
  · rw [X.clsA_N X.z_Nc hR]
  · rw [X.clsA_N X.z_Nc hzR, X.clsA_N X.z_Nc hR]

/-- The class of a Fano element (of the subgroup it generates): the class of its fixed points
on `L`. -/
noncomputable def clsF (v : Collineation pl) : ZMod 3 :=
  if h : ∃ R, pl.inc R a ∧ v.toP R = R then X.clsA (Classical.choose h) else 0

lemma clsF_eq {v : Collineation pl} (hvS : v ∈ S) (hvF : v.IsFano) {R : P} (hR : pl.inc R a)
    (hvR : v.toP R = R) : X.clsF v = X.clsA R := by
  have hex : ∃ R, pl.inc R a ∧ v.toP R = R := ⟨R, hR, hvR⟩
  unfold clsF
  rw [dif_pos hex]
  obtain ⟨h1, h2⟩ := Classical.choose_spec hex
  exact X.fix_same hvS hvF h1 hR h2 hvR

lemma fano_fix (X : Sig S z c a) {v : Collineation pl} (hvS : v ∈ S) (hvF : v.IsFano) :
    ∃ R, pl.inc R a ∧ v.toP R = R := by
  obtain ⟨R, hR⟩ := Finset.card_pos.1 (by rw [fano_on_line hvF (X.hF.fixa v hvS)]; norm_num)
  rw [mem_filter, mem_fixedPts] at hR
  exact ⟨R, hR.2, hR.1⟩

lemma conj_fix (X : Sig S z c a) {g v : Collineation pl} {R : P} (hvR : v.toP R = R) :
    (g * v * g⁻¹).toP (g.toP R) = g.toP R := by
  show g.toP (v.toP (g.toP⁻¹ (g.toP R))) = g.toP R
  rw [Equiv.Perm.inv_def, Equiv.symm_apply_apply, hvR]

/-- **Conjugation by `g ∈ S` raises the class of a Fano subgroup by `ix g`**: `N` preserves the
classes and `σ` cycles them. -/
theorem clsF_conj {g v : Collineation pl} (hg : g ∈ S) (hvS : v ∈ S) (hvF : v.IsFano)
    (hgvF : (g * v * g⁻¹).IsFano) : X.clsF (g * v * g⁻¹) = X.clsF v + X.ix g := by
  obtain ⟨R, hR, hvR⟩ := X.fano_fix hvS hvF
  rw [X.clsF_eq hvS hvF hR hvR,
    X.clsF_eq (S.mul_mem (S.mul_mem hg hvS) (S.inv_mem hg)) hgvF (X.inc_a hg hR)
      (X.conj_fix hvR), X.clsA_move hg hR]

/-- **The `3` `N`-classes of Fano subgroups**: two Fano elements have the same class iff the
subgroups they generate are conjugate under `N`. -/
theorem clsF_iff {v v' : Collineation pl} (hvS : v ∈ S) (hvF : v.IsFano) (hv'S : v' ∈ S)
    (hv'F : v'.IsFano) : X.clsF v = X.clsF v' ↔
      ∃ g ∈ X.nd.Nc, Subgroup.zpowers (g * v * g⁻¹) = Subgroup.zpowers v' := by
  obtain ⟨R, hR, hvR⟩ := X.fano_fix hvS hvF
  obtain ⟨R', hR', hvR'⟩ := X.fano_fix hv'S hv'F
  rw [X.clsF_eq hvS hvF hR hvR, X.clsF_eq hv'S hv'F hR' hvR']
  constructor
  · intro H
    obtain ⟨g, hg, rfl⟩ := (X.clsA_iff hR hR').1 H
    have hgS := X.nd.Nc_le hg
    have hm : g * v * g⁻¹ ∈ S ⊓ stab pl (g.toP R) :=
      Subgroup.mem_inf.2 ⟨S.mul_mem (S.mul_mem hgS hvS) (S.inv_mem hgS), X.conj_fix hvR⟩
    have h1 : g * v * g⁻¹ ≠ 1 := fun e => fano_ne_one hvF (by
      have : v = g⁻¹ * (g * v * g⁻¹) * g := by group
      rw [this, e]; group)
    have h3 := orderOf_eq_three (Or.inr (X.hF.stab3 _ hR')) hm h1
    have hv'3 : orderOf v' = 3 := by
      have hm' : v' ∈ S ⊓ stab pl (g.toP R) := Subgroup.mem_inf.2 ⟨hv'S, hvR'⟩
      exact orderOf_eq_three (Or.inr (X.hF.stab3 _ hR')) hm' (fano_ne_one hv'F)
    refine ⟨g, hg, ?_⟩
    rw [← stab_eq_zpowers X.hF (Subgroup.mem_inf.1 hm).1 h3 hR' (X.conj_fix hvR),
      ← stab_eq_zpowers X.hF hv'S hv'3 hR' hvR']
  · rintro ⟨g, hg, he⟩
    have hgS := X.nd.Nc_le hg
    have hfix : (g * v * g⁻¹).toP R' = R' := by
      have hm : g * v * g⁻¹ ∈ Subgroup.zpowers v' := he ▸ Subgroup.mem_zpowers _
      obtain ⟨k, hk⟩ := Subgroup.mem_zpowers_iff.1 hm
      have hst : v' ∈ stab pl R' := hvR'
      have := (stab pl R').zpow_mem hst k
      rw [hk] at this
      exact this
    have hR'' : v.toP (g⁻¹.toP R') = g⁻¹.toP R' := by
      have := X.conj_fix (g := g⁻¹) hfix
      rw [show g⁻¹ * (g * v * g⁻¹) * g⁻¹⁻¹ = v by group] at this
      exact this
    rw [X.fix_same hvS hvF hR (X.inc_a (S.inv_mem hgS) hR') hvR hR'',
      X.clsA_N (X.nd.Nc.inv_mem hg) hR']

/-! ### Classes of points `≠ P` (via `Pq ∩ L`) and of lines `≠ L` (via `m ∩ L`) -/

/-- The class of `Pq ∩ L` (for `q ≠ P`); for a regular point this is the type of its `N`-orbit. -/
noncomputable def cP (q : P) : ZMod 3 :=
  if h : ∃ R m, pl.inc R a ∧ pl.inc c m ∧ pl.inc q m ∧ pl.inc R m then
    X.clsA (Classical.choose h) else 0

lemma ne_a (X : Sig S z c a) {m : L} (hcm : pl.inc c m) : m ≠ a := fun e => X.hF.nonInc (e ▸ hcm)

theorem cP_eq {q : P} (hq : q ≠ c) {R : P} {m : L} (hR : pl.inc R a) (hcm : pl.inc c m)
    (hqm : pl.inc q m) (hRm : pl.inc R m) : X.cP q = X.clsA R := by
  have hex : ∃ R m, pl.inc R a ∧ pl.inc c m ∧ pl.inc q m ∧ pl.inc R m := ⟨R, m, hR, hcm, hqm, hRm⟩
  unfold cP
  rw [dif_pos hex]
  obtain ⟨m1, h1, h2, h3, h4⟩ := Classical.choose_spec hex
  have hm : m1 = m := (pl.line_through c q (Ne.symm hq)).unique ⟨h2, h3⟩ ⟨hcm, hqm⟩
  subst hm
  rw [pl.pt_eq_of_inc_inc (X.ne_a hcm) h4 h1 hRm hR]

lemma cP_exists (X : Sig S z c a) {q : P} (hq : q ≠ c) :
    ∃ R m, pl.inc R a ∧ pl.inc c m ∧ pl.inc q m ∧ pl.inc R m := by
  obtain ⟨m, ⟨hcm, hqm⟩, -⟩ := pl.line_through c q (Ne.symm hq)
  obtain ⟨R, hRm, hRa⟩ := pl.exists_point m a
  exact ⟨R, m, hRa, hcm, hqm, hRm⟩

lemma cP_on {R : P} (hR : pl.inc R a) : X.cP R = X.clsA R := by
  have hRc : R ≠ c := fun e => X.hF.nonInc (e ▸ hR)
  obtain ⟨m, ⟨hcm, hRm⟩, -⟩ := pl.line_through c R (Ne.symm hRc)
  exact X.cP_eq hRc hR hcm hRm hRm

lemma map_ne_c (X : Sig S z c a) {g : Collineation pl} (hg : g ∈ S) {q : P} (hq : q ≠ c) : g.toP q ≠ c :=
  fun e => hq (g.toP.injective (e.trans (X.hF.fixc g hg).symm))

theorem cP_move {g : Collineation pl} (hg : g ∈ S) {q : P} (hq : q ≠ c) :
    X.cP (g.toP q) = X.cP q + X.ix g := by
  obtain ⟨R, m, hR, hcm, hqm, hRm⟩ := X.cP_exists hq
  have hcm' := inc_map g hcm
  rw [X.hF.fixc g hg] at hcm'
  rw [X.cP_eq hq hR hcm hqm hRm, X.cP_eq (X.map_ne_c hg hq) (X.inc_a hg hR) hcm' (inc_map g hqm)
    (inc_map g hRm), X.clsA_move hg hR]

/-- The class of `m ∩ L` (for `m ≠ L`); for a regular line this is the type of its `N`-orbit. -/
noncomputable def cL (m : L) : ZMod 3 :=
  if h : ∃ R, pl.inc R a ∧ pl.inc R m then X.clsA (Classical.choose h) else 0

theorem cL_eq {m : L} (hm : m ≠ a) {R : P} (hR : pl.inc R a) (hRm : pl.inc R m) :
    X.cL m = X.clsA R := by
  have hex : ∃ R, pl.inc R a ∧ pl.inc R m := ⟨R, hR, hRm⟩
  unfold cL
  rw [dif_pos hex]
  obtain ⟨h1, h2⟩ := Classical.choose_spec hex
  rw [pl.pt_eq_of_inc_inc hm h2 h1 hRm hR]

lemma map_ne_a (X : Sig S z c a) {g : Collineation pl} (hg : g ∈ S) {m : L} (hm : m ≠ a) : g.toL m ≠ a :=
  fun e => hm (g.toL.injective (e.trans (X.hF.fixa g hg).symm))

theorem cL_move {g : Collineation pl} (hg : g ∈ S) {m : L} (hm : m ≠ a) :
    X.cL (g.toL m) = X.cL m + X.ix g := by
  obtain ⟨R, hRm, hRa⟩ := pl.exists_point m a
  rw [X.cL_eq hm hRa hRm, X.cL_eq (X.map_ne_a hg hm) (X.inc_a hg hRa) (inc_map g hRm),
    X.clsA_move hg hRa]

lemma cP_pow {q : P} (hq : q ≠ c) (k : ℕ) : X.cP ((X.σ ^ k).toP q) = X.cP q + k := by
  rw [X.cP_move (S.pow_mem X.σS k) hq, X.ix_pow]

lemma cL_pow {m : L} (hm : m ≠ a) (k : ℕ) : X.cL ((X.σ ^ k).toL m) = X.cL m + k := by
  rw [X.cL_move (S.pow_mem X.σS k) hm, X.ix_pow]

/-! ### Type-`0` representatives -/

lemma val_neg_cast (t : ZMod 3) : t + (((-t).val : ℕ) : ZMod 3) = 0 := by
  rw [ZMod.natCast_zmod_val, add_neg_cancel]

/-- Every `S`-orbit of points `≠ P` contains a point of type (class) `0`. -/
theorem exists_type0 {q : P} (hq : q ≠ c) : ∃ q' ∈ orbP S q, X.cP q' = 0 :=
  ⟨(X.σ ^ (-(X.cP q)).val).toP q, mem_orbP.2 ⟨_, S.pow_mem X.σS _, rfl⟩, by
    rw [X.cP_pow hq, val_neg_cast]⟩

theorem exists_type0L {m : L} (hm : m ≠ a) : ∃ m' ∈ orbL S m, X.cL m' = 0 :=
  ⟨(X.σ ^ (-(X.cL m)).val).toL m, mem_orbL.2 ⟨_, S.pow_mem X.σS _, rfl⟩, by
    rw [X.cL_pow hm, val_neg_cast]⟩

/-- Type-`0` representatives of the eight regular point orbits and line orbits. -/
theorem exists_reps0 {p : Fin 8 → P} (hp : Reps81 S c a p) {ℓ : Fin 8 → L}
    (hl : RepsL81 S c a ℓ) :
    ∃ (p0 : Fin 8 → P) (ℓ0 : Fin 8 → L), (∀ i, p0 i ∈ orbP S (p i)) ∧ (∀ j, ℓ0 j ∈ orbL S (ℓ j)) ∧
      (∀ i, X.cP (p0 i) = 0) ∧ (∀ j, X.cL (ℓ0 j) = 0) := by
  have hpc : ∀ i, p i ≠ c := fun i => by
    have := hp.mem i
    simp only [Reg81, offPL, mem_filter, mem_univ, true_and] at this
    exact this.1.1
  have hla : ∀ j, ℓ j ≠ a := fun j => by
    have := (hl.mem j).1
    simp only [offPL', mem_filter, mem_univ, true_and] at this
    exact this.1
  choose p0 hp0 hp0c using fun i => X.exists_type0 (hpc i)
  choose ℓ0 hl0 hl0c using fun j => X.exists_type0L (hla j)
  exact ⟨p0, ℓ0, hp0, hl0, hp0c, hl0c⟩

/-- With `σ⁻¹` in place of `σ` the classes are negated (`ix` changes sign), so type `0` stays
type `0`. -/
def inv : Sig S z c a where
  hF := X.hF
  hS := X.hS
  nd := X.nd
  σ := X.σ⁻¹
  σS := S.inv_mem X.σS
  σN := fun h => X.σN (by
    have := X.nd.N.inv_mem h
    have e : (⟨X.σ⁻¹, S.inv_mem X.σS⟩ : S)⁻¹ = ⟨X.σ, X.σS⟩ := Subtype.ext (inv_inv X.σ)
    rwa [e] at this)

end Sig


/-! ## The hypothesis with the classes, `σ` and type-`0` representatives given -/

/-- `Reduction81R'` where the hand argument also receives `σ ∈ S ∖ N` (`X : Sig`) and type-`0`
representatives `p0`, `ℓ0` (`cP = 0`, `cL = 0`); it may replace `σ` by `σ⁻¹` (`X.inv`, under
which type `0` stays type `0`). -/
def Reduction81R'' (pl : ProjectivePlane P L 26) : Prop :=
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
    ∀ X : Sig S z c a, ∀ (p0 : Fin 8 → P) (ℓ0 : Fin 8 → L), (∀ i, p0 i ∈ orbP S (p i)) →
    (∀ j, ℓ0 j ∈ orbL S (ℓ j)) → (∀ i, X.cP (p0 i) = 0) → (∀ j, X.cL (ℓ0 j) = 0) →
    ∃ Y : Sig S z c a, (Y = X ∨ Y = X.inv) ∧
      ∃ y : S81.Data, y.cyc = x.cyc ∧ y.c = x.c ∧ y.w = x.w ∧ y.A = x.A ∧
        y.b = Y.nd.bN Y.σ p0 ℓ0 ∧ NEqsRest y

theorem reductionR'_of_R'' (h : Reduction81R'' pl) : Reduction81R' pl := by
  intro S hS z c a hF h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 h12 h13 p ℓ hp hl x hx hxc hxw hxA hxa nd
  obtain ⟨X, rfl⟩ := exists_sig hF hS nd
  obtain ⟨p0, ℓ0, hp0, hl0, hp0c, hl0c⟩ := X.exists_reps0 hp hl
  obtain ⟨Y, hY, y, hy1, hy2, hy3, hy4, hy5, hy6⟩ := h S hS z c a hF h1 h2 h3 h4 h5 h6 h7 h8 h9 h10
    h11 h12 h13 p ℓ hp hl x hx hxc hxw hxA hxa X p0 ℓ0 hp0 hl0 hp0c hl0c
  rcases hY with rfl | rfl
  · exact ⟨Y.σ, Y.σS, Y.σN, p0, ℓ0, hp0, hl0, y, hy1, hy2, hy3, hy4, hy5, hy6⟩
  · exact ⟨X.inv.σ, X.inv.σS, X.inv.σN, p0, ℓ0, hp0, hl0, y, hy1, hy2, hy3, hy4, hy5, hy6⟩

/-- **Theorem 1.5** from Cigić's results, the two computations and `Reduction81R''`. -/
theorem theorem_1_5_R'' (hC : Cigic pl) (hR81 : Reduction81R'' pl) (hc81 : Computation81)
    (hc75 : Computation75) :
    (∃ a ≤ 3, Nat.card (Collineation pl) = 3 ^ a) ∨
      Nat.card (Collineation pl) = 5 ∨ Nat.card (Collineation pl) = 25 ∨
      Nat.card (Collineation pl) = 13 ∨
      (Nat.card (Collineation pl) = 15 ∧ IsCyclic (Collineation pl)) ∨
      (Nat.card (Collineation pl) = 39 ∧ ¬ ∀ x y : Collineation pl, Commute x y) ∨
      (Nat.card (Collineation pl) = 75 ∧ (¬ ∀ x y : Collineation pl, Commute x y) ∧
        ∀ ρ : Collineation pl, orderOf ρ = 3 → ¬ IsTypeA7 ⊤ ρ) :=
  theorem_1_5_R' hC (reductionR'_of_R'' hR81) hc81 hc75

end Order26
