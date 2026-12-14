import Order26.Cigic

/-!
# The types of elements of prime order; Theorem 3.1

* Semi-homologies (`IsSemiHomology`): the fixed points on a line `≠ a` are at most two; for
  `k ≥ 3` a collineation preserving the fixed points fixes the centre and the axis
  (`IsSemiHomology.fixes`).
* Fano subplanes: if a collineation `g` maps the points `F` of a subplane of order `2` to
  themselves and fixes a point of `F`, then it fixes an odd number of points of `F`
  (`fano_odd`).
* **Theorem 3.1** (`theorem_3_1_1_five`, `theorem_3_1_1_thirteen`, `theorem_3_1_2`,
  `theorem_3_1_3`, `theorem_3_1_4`): which elements of prime order can commute.
* `three_card`: a collineation of order `3ᵃ > 1` fixes `1` or `7` points.
-/

open Finset
open scoped Classical

namespace Order26

/-- A fixed-point-free involution on a finset: its size is even. -/
lemma even_card_of_invol {α : Type*} {s : Finset α} (g : ∀ a ∈ s, α) (hne : ∀ a ha, g a ha ≠ a)
    (hmem : ∀ a ha, g a ha ∈ s) (hinv : ∀ a ha, g (g a ha) (hmem a ha) = a) : Even s.card := by
  have h := Finset.sum_involution (s := s) (f := fun _ => (1 : ZMod 2)) g
    (fun _ _ => by decide) (fun a ha _ => hne a ha) hmem hinv
  simp only [sum_const, nsmul_eq_mul, mul_one] at h
  exact ZMod.natCast_eq_zero_iff_even.mp h

variable {P L : Type*} [Fintype P] [Fintype L] {n : ℕ} {pl : ProjectivePlane P L n}

open Collineation

/-! ## Semi-homologies -/

namespace Collineation

variable {τ : Collineation pl} {c : P} {a : L} {k : ℕ}

lemma IsSemiHomology.c_mem (h : τ.IsSemiHomology c a k) : c ∈ τ.fixedPts := by
  rw [h.2.2.1]; exact mem_insert_self _ _

lemma IsSemiHomology.eq_c (h : τ.IsSemiHomology c a k) {x : P} (hx : x ∈ τ.fixedPts)
    (hxa : ¬ pl.inc x a) : x = c := by
  rw [h.2.2.1, mem_insert, mem_filter] at hx
  rcases hx with hx | hx
  · exact hx
  · exact absurd hx.2 hxa

lemma IsSemiHomology.card (h : τ.IsSemiHomology c a k) : τ.fixedPts.card = k + 1 := by
  have e := h.2.2.1
  rw [e, card_insert_of_notMem (show c ∉ τ.fixedPts.filter fun x => pl.inc x a from
    fun hc => h.1 (mem_filter.1 hc).2), h.2.2.2]

/-- A line other than the axis carries at most two fixed points. -/
lemma IsSemiHomology.card_line_le (h : τ.IsSemiHomology c a k) {ℓ : L} (hℓ : ℓ ≠ a) :
    (τ.fixedPts.filter fun x => pl.inc x ℓ).card ≤ 2 := by
  have hsub : (τ.fixedPts.filter fun x => pl.inc x ℓ) ⊆
      insert c (univ.filter fun x => pl.inc x ℓ ∧ pl.inc x a) := by
    intro x hx
    rw [mem_filter] at hx
    by_cases hxa : pl.inc x a
    · exact mem_insert_of_mem (by simp [hx.2, hxa])
    · rw [h.eq_c hx.1 hxa]; exact mem_insert_self _ _
  calc _ ≤ _ := card_le_card hsub
    _ ≤ (univ.filter fun x => pl.inc x ℓ ∧ pl.inc x a).card + 1 := card_insert_le _ _
    _ = 2 := by rw [pl.card_points_on ℓ a, if_neg hℓ]

/-- **Lemma.** For `k ≥ 3`, a collineation preserving the fixed points of `τ` fixes the axis and
the centre (the axis is the only line with three fixed points, the centre the only fixed point off
the axis). -/
lemma IsSemiHomology.fixes (h : τ.IsSemiHomology c a k) (hk : 3 ≤ k) (g : Collineation pl)
    (hg : ∀ x ∈ τ.fixedPts, g.toP x ∈ τ.fixedPts) : g.toL a = a ∧ g.toP c = c := by
  have hA : ((τ.fixedPts.filter fun x => pl.inc x a).image g.toP) ⊆
      τ.fixedPts.filter fun x => pl.inc x (g.toL a) := by
    intro y hy
    obtain ⟨x, hx, rfl⟩ := mem_image.1 hy
    rw [mem_filter] at hx ⊢
    exact ⟨hg x hx.1, (g.inc_iff x a).mpr hx.2⟩
  have hcard := card_le_card hA
  rw [card_image_of_injective _ g.toP.injective, h.2.2.2] at hcard
  have hga : g.toL a = a := by
    by_contra hne
    have := h.card_line_le hne
    omega
  refine ⟨hga, h.eq_c (hg c h.c_mem) ?_⟩
  intro hinc
  apply h.1
  rw [← hga] at hinc
  exact (g.inc_iff c a).mp hinc

end Collineation

/-! ## Fano subplanes -/

section fano

variable {F : Finset P} {T : Finset L}

lemma fano_card (hF : IsSubplane pl F T 2) : F.card = 7 := by
  have := hF.card_S; omega

lemma fano_third_unique (hF : IsSubplane pl F T 2) {x y t t' : P} {ℓ : L} (hx : x ∈ F)
    (hy : y ∈ F) (hxy : x ≠ y) (hxℓ : pl.inc x ℓ) (hyℓ : pl.inc y ℓ) (ht : t ∈ F)
    (htℓ : pl.inc t ℓ) (htx : t ≠ x) (hty : t ≠ y) (ht' : t' ∈ F) (ht'ℓ : pl.inc t' ℓ)
    (ht'x : t' ≠ x) (ht'y : t' ≠ y) : t = t' := by
  by_contra hne
  have hsub : ({x, y, t, t'} : Finset P) ⊆ F.filter fun z => pl.inc z ℓ := by
    intro z hz
    simp only [mem_insert, mem_singleton] at hz
    rcases hz with rfl | rfl | rfl | rfl <;> simp [*]
  have h4 : ({x, y, t, t'} : Finset P).card = 4 := by
    rw [card_insert_of_notMem, card_insert_of_notMem, card_pair hne]
    · simp only [mem_insert, mem_singleton, not_or]; exact ⟨fun h => hty h.symm, fun h => ht'y h.symm⟩
    · simp only [mem_insert, mem_singleton, not_or]
      exact ⟨hxy, fun h => htx h.symm, fun h => ht'x h.symm⟩
  have := card_le_card hsub
  rw [h4, hF.card_on (hF.mem_T hx hy hxy hxℓ hyℓ)] at this
  omega

lemma fano_exists_third (hF : IsSubplane pl F T 2) {x y : P} {ℓ : L} (hx : x ∈ F) (hy : y ∈ F)
    (hxy : x ≠ y) (hxℓ : pl.inc x ℓ) (hyℓ : pl.inc y ℓ) :
    ∃ t ∈ F, pl.inc t ℓ ∧ t ≠ x ∧ t ≠ y := by
  have hc := hF.card_on (hF.mem_T hx hy hxy hxℓ hyℓ)
  have hxm : x ∈ F.filter fun z => pl.inc z ℓ := mem_filter.2 ⟨hx, hxℓ⟩
  have hym : y ∈ (F.filter fun z => pl.inc z ℓ).erase x := mem_erase.2 ⟨Ne.symm hxy, mem_filter.2 ⟨hy, hyℓ⟩⟩
  have h1 : (((F.filter fun z => pl.inc z ℓ).erase x).erase y).card = 1 := by
    rw [card_erase_of_mem hym, card_erase_of_mem hxm, hc]
  obtain ⟨t, ht⟩ := card_pos.1 (by omega : 0 < (((F.filter fun z => pl.inc z ℓ).erase x).erase y).card)
  simp only [mem_erase, mem_filter] at ht
  exact ⟨t, ht.2.2.1, ht.2.2.2, ht.2.1, ht.1⟩

/-- A collineation mapping a Fano subplane `F` to itself and fixing a point of `F` fixes an odd
number of points of `F` (the other fixed points come in pairs, on the lines through the first). -/
lemma fano_odd (hF : IsSubplane pl F T 2) (g : Collineation pl)
    (hg : ∀ x ∈ F, g.toP x ∈ F) {x0 : P} (hx0 : x0 ∈ F) (hgx0 : g.toP x0 = x0) :
    Odd (F.filter fun x => g.toP x = x).card := by
  set X := F.filter fun x => g.toP x = x with hXdef
  have hx0X : x0 ∈ X := mem_filter.2 ⟨hx0, hgx0⟩
  suffices h : Even (X.erase x0).card by
    rw [← card_erase_add_one hx0X]; exact h.add_one
  have key : ∀ y ∈ X.erase x0, ∃ t, t ∈ X.erase x0 ∧ t ≠ y ∧
      ∃ ℓ, pl.inc x0 ℓ ∧ pl.inc y ℓ ∧ pl.inc t ℓ := by
    intro y hy
    simp only [hXdef, mem_erase, mem_filter] at hy
    obtain ⟨hyx, hyF, hgy⟩ := hy
    obtain ⟨ℓ, ⟨hxℓ, hyℓ⟩, -⟩ := pl.line_through x0 y (Ne.symm hyx)
    obtain ⟨t, htF, htℓ, htx, hty⟩ := fano_exists_third hF hx0 hyF (Ne.symm hyx) hxℓ hyℓ
    have hgℓ : g.toL ℓ = ℓ := g.fixed_line_of_fixed_points hgx0 hgy (Ne.symm hyx) hxℓ hyℓ
    have hgt : g.toP t = t := by
      refine (fano_third_unique hF hx0 hyF (Ne.symm hyx) hxℓ hyℓ htF htℓ htx hty (hg t htF) ?_ ?_ ?_).symm
      · have := (g.inc_iff t ℓ).mpr htℓ; rwa [hgℓ] at this
      · intro h; rw [← hgx0] at h; exact htx (g.toP.injective h)
      · intro h; rw [← hgy] at h; exact hty (g.toP.injective h)
    exact ⟨t, mem_erase.2 ⟨htx, mem_filter.2 ⟨htF, hgt⟩⟩, hty, ℓ, hxℓ, hyℓ, htℓ⟩
  choose third hthird using key
  refine even_card_of_invol third (fun y hy => (hthird y hy).2.1) (fun y hy => (hthird y hy).1)
    (fun y hy => ?_)
  obtain ⟨ht, hty, ℓ, hxℓ, hyℓ, htℓ⟩ := hthird y hy
  obtain ⟨ht', ht't, ℓ', hxℓ', htℓ', ht'ℓ'⟩ := hthird (third y hy) ht
  simp only [hXdef, mem_erase, mem_filter] at hy ht ht'
  have hℓ : ℓ' = ℓ := pl.eq_of_inc_inc (Ne.symm ht.1) hxℓ' htℓ' hxℓ htℓ
  rw [hℓ] at ht'ℓ'
  exact fano_third_unique hF hx0 ht.2.1 (Ne.symm ht.1) hxℓ htℓ ht'.2.1 ht'ℓ' ht'.1 ht't
    hy.2.1 hyℓ hy.1 (Ne.symm hty)

end fano

/-! ## Theorem 3.1 -/

variable {pl : ProjectivePlane P L 26}

lemma pow_of_orderOf {G : Type*} [Monoid G] {g : G} {p : ℕ} (h : orderOf g = p) : g ^ p = 1 :=
  h ▸ pow_orderOf_eq_one g

/-- The number of fixed points of a collineation of `p`-power order is `≡ 703 (mod p)`. -/
lemma card_fixedPts_modEq (σ : Collineation pl) (p a : ℕ) [Fact p.Prime] (h : σ ^ (p ^ a) = 1) :
    703 ≡ σ.fixedPts.card [MOD p] := by
  have := perm_modEq_on σ.toP p a (toP_pow_eq_one h) univ (fun _ _ => mem_univ _)
  rwa [card_univ, pl.card_points] at this

/-- **Theorem 3.1 (1)**, order `5`: a Fano element commutes with no element of order `5`. -/
theorem theorem_3_1_1_five (hC : Cigic pl) {ρ τ : Collineation pl} (hρ : ρ.IsFano)
    (hτ : orderOf τ = 5) (hc : Commute τ ρ) : False := by
  obtain ⟨T, hF⟩ := hρ
  obtain ⟨c, a, k, -, hτh⟩ := hC.order5 τ hτ
  have hg : ∀ x ∈ ρ.fixedPts, τ.toP x ∈ ρ.fixedPts := fun x hx => maps_fixedPts hc hx
  have : Fact (Nat.Prime 5) := ⟨by norm_num⟩
  have hmod := perm_modEq_on τ.toP 5 1 (toP_pow_eq_one (by rw [pow_one]; exact pow_of_orderOf hτ))
    ρ.fixedPts hg
  rw [fano_card hF] at hmod
  have hXle : (ρ.fixedPts.filter fun x => τ.toP x = x).card ≤ 7 :=
    (card_filter_le _ _).trans (fano_card hF).le
  unfold Nat.ModEq at hmod
  have hX7 : (ρ.fixedPts.filter fun x => τ.toP x = x).card = 7 := by
    obtain ⟨x0, hx0⟩ : (ρ.fixedPts.filter fun x => τ.toP x = x).Nonempty := by
      rw [← card_pos]; omega
    obtain ⟨j, hj⟩ := fano_odd hF τ hg (mem_filter.1 hx0).1 (mem_filter.1 hx0).2
    omega
  have hFX : (ρ.fixedPts.filter fun x => τ.toP x = x) = ρ.fixedPts :=
    eq_of_subset_of_card_le (filter_subset _ _) (by rw [hX7, fano_card hF])
  have hFsub : ρ.fixedPts ⊆ insert c (ρ.fixedPts.filter fun x => pl.inc x a) := by
    intro x hx
    have hxτ : x ∈ τ.fixedPts := by
      rw [← hFX] at hx; exact mem_fixedPts.2 (mem_filter.1 hx).2
    by_cases hxa : pl.inc x a
    · exact mem_insert_of_mem (mem_filter.2 ⟨hx, hxa⟩)
    · rw [hτh.eq_c hxτ hxa]; exact mem_insert_self _ _
  have h1 := (card_le_card hFsub).trans (card_insert_le _ _)
  have h2 := hF.card_on_le a
  rw [fano_card hF] at h1
  omega

/-- **Theorem 3.1 (1)**, order `13`: a Fano element commutes with no element of order `13`. -/
theorem theorem_3_1_1_thirteen (hC : Cigic pl) {ρ σ : Collineation pl} (hρ : ρ.IsFano)
    (hσ : orderOf σ = 13) (hc : Commute σ ρ) : False := by
  obtain ⟨T, hF⟩ := hρ
  obtain ⟨c, a, -, hfP, -⟩ := semiElationCondition hC σ (pow_of_orderOf hσ)
    (by rintro rfl; rw [orderOf_one] at hσ; norm_num at hσ)
  have hg : ∀ x ∈ ρ.fixedPts, σ.toP x ∈ ρ.fixedPts := fun x hx => maps_fixedPts hc hx
  have : Fact (Nat.Prime 13) := ⟨by norm_num⟩
  have hmod := perm_modEq_on σ.toP 13 1 (toP_pow_eq_one (by rw [pow_one]; exact pow_of_orderOf hσ))
    ρ.fixedPts hg
  rw [fano_card hF] at hmod
  have hle : (ρ.fixedPts.filter fun x => σ.toP x = x).card ≤ 1 := by
    have : (ρ.fixedPts.filter fun x => σ.toP x = x) ⊆ σ.fixedPts := fun x hx =>
      mem_fixedPts.2 (mem_filter.1 hx).2
    have := card_le_card this
    rwa [hfP, card_singleton] at this
  unfold Nat.ModEq at hmod
  omega

/-- **Theorem 3.1 (2).** An antiflag element commutes with no element of order `13`. -/
theorem theorem_3_1_2 (hC : Cigic pl) {ρ σ : Collineation pl} (hρ : ρ.IsAntiflag)
    (hσ : orderOf σ = 13) (hc : Commute ρ σ) : False := by
  obtain ⟨c, a, hca, hfP, hfL⟩ := hρ
  obtain ⟨c', a', hca', hfP', hfL'⟩ := semiElationCondition hC σ (pow_of_orderOf hσ)
    (by rintro rfl; rw [orderOf_one] at hσ; norm_num at hσ)
  have h1 := (fixed_iff hfP c').mp (comm_fix_pt hfP' hc)
  have h2 := (fixedL_iff hfL a').mp (comm_fix_line hfL' hc)
  rw [h1, h2] at hca'
  exact hca hca'

/-- **Theorem 3.1 (3).** No element of order `5` commutes with an element of order `13`. -/
theorem theorem_3_1_3 (hC : Cigic pl) {τ σ : Collineation pl} (hτ : orderOf τ = 5)
    (hσ : orderOf σ = 13) (hc : Commute σ τ) : False := by
  obtain ⟨c, a, k, hk, hτh⟩ := hC.order5 τ hτ
  obtain ⟨c', a', hca', hfP', hfL'⟩ := semiElationCondition hC σ (pow_of_orderOf hσ)
    (by rintro rfl; rw [orderOf_one] at hσ; norm_num at hσ)
  have hg : ∀ x ∈ τ.fixedPts, σ.toP x ∈ τ.fixedPts := fun x hx => maps_fixedPts hc hx
  have : Fact (Nat.Prime 13) := ⟨by norm_num⟩
  have hmod := perm_modEq_on σ.toP 13 1 (toP_pow_eq_one (by rw [pow_one]; exact pow_of_orderOf hσ))
    τ.fixedPts hg
  rw [hτh.card] at hmod
  have hle : (τ.fixedPts.filter fun x => σ.toP x = x).card ≤ 1 := by
    have : (τ.fixedPts.filter fun x => σ.toP x = x) ⊆ σ.fixedPts := fun x hx =>
      mem_fixedPts.2 (mem_filter.1 hx).2
    have := card_le_card this
    rwa [hfP', card_singleton] at this
  unfold Nat.ModEq at hmod
  have hk12 : k = 12 := by omega
  obtain ⟨hσa, hσc⟩ := hτh.fixes (by omega) σ hg
  have h1 : c = c' := (fixed_iff hfP' c).mp hσc
  have h2 : a = a' := (fixedL_iff hfL' a).mp hσa
  rw [← h1, ← h2] at hca'
  exact hτh.1 hca'

/-- **Theorem 3.1 (4).** If an antiflag element `ρ` (of order `3`) commutes with a semi-homology
`τ`, then `k = 12` and `ρ`, `τ` have the same centre and axis. -/
theorem theorem_3_1_4 {ρ τ : Collineation pl} {c c' : P} {a a' : L} {k : ℕ} (hρ3 : ρ ^ 3 = 1)
    (hfP : ρ.fixedPts = {c}) (hfL : ρ.fixedLines = {a}) (hk : k = 2 ∨ k = 12 ∨ k = 22)
    (hτh : τ.IsSemiHomology c' a' k) (hc : Commute ρ τ) : k = 12 ∧ c' = c ∧ a' = a := by
  have hτc : τ.toP c = c := comm_fix_pt hfP hc.symm
  have hg : ∀ x ∈ τ.fixedPts, ρ.toP x ∈ τ.fixedPts := fun x hx => maps_fixedPts hc hx
  have : Fact (Nat.Prime 3) := ⟨by norm_num⟩
  have hmod := perm_modEq_on ρ.toP 3 1 (toP_pow_eq_one (by rw [pow_one]; exact hρ3))
    τ.fixedPts hg
  have hY : (τ.fixedPts.filter fun x => ρ.toP x = x) = {c} := by
    ext x
    simp only [mem_filter, mem_singleton, mem_fixedPts]
    constructor
    · exact fun h => (fixed_iff hfP x).mp h.2
    · intro hx; rw [hx]; exact ⟨hτc, (fixed_iff hfP c).mpr rfl⟩
  rw [hY, card_singleton, hτh.card] at hmod
  unfold Nat.ModEq at hmod
  have hk12 : k = 12 := by omega
  obtain ⟨hρa, hρc⟩ := hτh.fixes (by omega) ρ hg
  exact ⟨hk12, (fixed_iff hfP c').mp hρc, (fixedL_iff hfL a').mp hρa⟩

/-- A collineation `g ≠ 1` with `g ^ (3 ^ a) = 1` fixes `1` or `7` points. -/
theorem three_card (hC : Cigic pl) {g : Collineation pl} {a : ℕ} (hg : g ^ (3 ^ a) = 1)
    (hg1 : g ≠ 1) : g.fixedPts.card = 1 ∨ g.fixedPts.card = 7 := by
  have : Fact (Nat.Prime 3) := ⟨by norm_num⟩
  have hρ := orderOf_pow_div_prime Nat.prime_three hg hg1
  set ρ := g ^ (orderOf g / 3)
  have hsub : g.fixedPts ⊆ ρ.fixedPts := fixedPts_subset_pow g _
  have hmod := card_fixedPts_modEq g 3 a hg
  unfold Nat.ModEq at hmod
  rcases hC.order3 ρ hρ with ⟨c, b, -, hfP, -⟩ | ⟨T, hF⟩
  · have := card_le_card hsub
    rw [hfP, card_singleton] at this
    omega
  · have hgF : ∀ x ∈ ρ.fixedPts, g.toP x ∈ ρ.fixedPts := fun x hx =>
      maps_fixedPts (Commute.self_pow g _) hx
    have hX : (ρ.fixedPts.filter fun x => g.toP x = x) = g.fixedPts := by
      ext x
      simp only [mem_filter, mem_fixedPts]
      exact ⟨fun h => h.2, fun h => ⟨mem_fixedPts.1 (hsub (mem_fixedPts.2 h)), h⟩⟩
    have hle : g.fixedPts.card ≤ 7 := (card_le_card hsub).trans (fano_card hF).le
    obtain ⟨x0, hx0⟩ : g.fixedPts.Nonempty := by rw [← card_pos]; omega
    have hodd := fano_odd hF g hgF (hsub hx0) (mem_fixedPts.1 hx0)
    rw [hX] at hodd
    obtain ⟨j, hj⟩ := hodd
    omega

end Order26
