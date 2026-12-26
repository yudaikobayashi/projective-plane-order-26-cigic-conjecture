import Order26.Lemma51

/-!
# Lemma 5.1 (3): `Φ = [S, S]` of order `9` and the subgroup `N` of order `27`

Inside the group `↥S` (`|S| = 81`, frame `S81Frame S z c a`), with a Fano element `x ∈ S`:

* `comm_le_nine`: a non-cyclic group of order `81` has commutator subgroup of order `≤ 9` (it lies
  in the intersection of two distinct subgroups of index `3`, which are normal).
* `card_commutator`: `|[S, S]| = 9` (`≥ 9`: the `9` commutators `[g, x]` are distinct).
* `fano_coset`: every Fano element of `S` lies in `[S,S] x ∪ [S,S] x⁻¹`; `x ∉ [S,S]`, so
  `[S, S]` contains no Fano element (`commutator_no_fano`).
* `exists_N`: a normal subgroup `N = [S,S] ⟨x⟩` of order `27` containing all Fano elements.

Here `Φ := [S, S]`; that `Φ` is also the Frattini subgroup is not needed and not proved.
-/

open Finset
open scoped Classical

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

namespace Order26

/-- A non-cyclic group of order `81` has commutator subgroup of order at most `9`. -/
theorem comm_le_nine {G : Type*} [Group G] [Finite G] (h81 : Nat.card G = 81)
    (hnc : ¬ IsCyclic G) : Nat.card (commutator G) ≤ 9 := by
  have : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩
  have key : ∀ M : Subgroup G, Nat.card M = 3 ^ 3 → commutator G ≤ M := by
    intro M hM
    have hidx : M.index = 3 := by
      have := M.card_mul_index
      rw [hM, h81] at this
      omega
    have hq : Nat.card (G ⧸ M) = 3 := hidx
    haveI : M.Normal := Subgroup.normal_of_index_eq_minFac_card (by rw [hidx, h81]; norm_num)
    haveI : IsCyclic (G ⧸ M) := isCyclic_of_prime_card hq
    rw [commutator, Subgroup.commutator_le]
    intro g _ h _
    rw [← QuotientGroup.eq_one_iff]
    obtain ⟨gen, hgen⟩ := IsCyclic.exists_generator (α := G ⧸ M)
    obtain ⟨i, hi⟩ := Subgroup.mem_zpowers_iff.1 (hgen (g : G ⧸ M))
    obtain ⟨j, hj⟩ := Subgroup.mem_zpowers_iff.1 (hgen (h : G ⧸ M))
    rw [commutatorElement_def, QuotientGroup.mk_mul, QuotientGroup.mk_mul, QuotientGroup.mk_mul,
      QuotientGroup.mk_inv, QuotientGroup.mk_inv, ← hi, ← hj]
    group
  obtain ⟨M1, hM1⟩ := Sylow.exists_subgroup_card_pow_prime 3 (n := 3) (G := G)
    (by rw [h81]; norm_num)
  obtain ⟨g, hg⟩ : ∃ g, g ∉ M1 := by
    by_contra h
    push Not at h
    have : M1 = ⊤ := eq_top_iff.2 fun g _ => h g
    rw [this, Subgroup.card_top, h81] at hM1
    norm_num at hM1
  have hog : orderOf g ∣ 3 ^ 3 := by
    have hd : orderOf g ∣ 3 ^ 4 := by rw [show (3 : ℕ) ^ 4 = 81 by norm_num, ← h81]
                                      exact orderOf_dvd_natCard g
    obtain ⟨k, hk, hkd⟩ := (Nat.dvd_prime_pow Nat.prime_three).1 hd
    have hk4 : k ≠ 4 := by
      rintro rfl
      exact hnc (isCyclic_of_orderOf_eq_card g (by rw [hkd, h81]; norm_num))
    rw [hkd]
    exact pow_dvd_pow 3 (by omega)
  obtain ⟨M2, hM2, hgM2, -⟩ := Sylow.exists_subgroup_card_pow_prime_le_le Nat.prime_three
    (n := 3) (H := Subgroup.zpowers g) (L := ⊤) (by rw [Nat.card_zpowers]; exact hog)
    (by rw [Subgroup.card_top, h81]; norm_num) le_top
  have hne : M1 ≠ M2 := fun h => hg (h ▸ hgM2 (Subgroup.mem_zpowers g))
  have hle : commutator G ≤ M1 ⊓ M2 := le_inf (key M1 hM1) (key M2 hM2)
  have hI : Nat.card (M1 ⊓ M2 : Subgroup G) ≤ 9 := by
    have hd : Nat.card (M1 ⊓ M2 : Subgroup G) ∣ 3 ^ 3 := by
      rw [← hM1]; exact Subgroup.card_dvd_of_le inf_le_left
    obtain ⟨k, hk, hkd⟩ := (Nat.dvd_prime_pow Nat.prime_three).1 hd
    have hk3 : k ≠ 3 := by
      rintro rfl
      have e1 : M1 ⊓ M2 = M1 := Subgroup.eq_of_le_of_card_ge inf_le_left (by rw [hkd, hM1])
      have h12 : M1 ≤ M2 := e1 ▸ inf_le_right
      exact hne (Subgroup.eq_of_le_of_card_ge h12 (by rw [hM1, hM2]))
    rw [hkd]
    calc 3 ^ k ≤ 3 ^ 2 := Nat.pow_le_pow_right (by norm_num) (by omega)
      _ = 9 := by norm_num
  exact (Subgroup.card_le_of_le hle).trans hI

variable {P L : Type*} [Fintype P] [Fintype L] {pl : ProjectivePlane P L 26}

open Collineation

section frame

variable {S : Subgroup (Collineation pl)} {z : Collineation pl} {c : P} {a : L}

/-- `S` is not cyclic. -/
lemma not_cyclic (hF : S81Frame S z c a) (hS : Nat.card S = 81) : ¬ IsCyclic S := by
  intro hcyc
  obtain ⟨x, hxS, hx3, hxF, R, hR, hxR⟩ := exists_fano hF
  obtain ⟨gen, hgen⟩ := IsCyclic.exists_generator (α := S)
  have hcomm : ∀ g h : S, g * h = h * g := by
    intro g h
    obtain ⟨i, rfl⟩ := Subgroup.mem_zpowers_iff.1 (hgen g)
    obtain ⟨j, rfl⟩ := Subgroup.mem_zpowers_iff.1 (hgen h)
    rw [← zpow_add, ← zpow_add, add_comm]
  have hxz : x ∈ Subgroup.zpowers z := center_eq hF hS hxS fun h hh =>
    congrArg Subtype.val (hcomm ⟨x, hxS⟩ ⟨h, hh⟩)
  have heq : Subgroup.zpowers x = Subgroup.zpowers z :=
    Subgroup.eq_of_le_of_card_ge ((Subgroup.zpowers_le).2 hxz)
      (by rw [Nat.card_zpowers, Nat.card_zpowers, hx3, hF.order])
  exact z_not_mem hF hxS hx3 hR hxR (heq ▸ Subgroup.mem_zpowers z)

/-- **Lemma 5.1 (3).** `|[S, S]| = 9`. -/
theorem card_commutator (hF : S81Frame S z c a) (hS : Nat.card S = 81) :
    Nat.card (commutator S) = 9 := by
  obtain ⟨x, hxS, hx3, hxF, -⟩ := exists_fano hF
  set xs : S := ⟨x, hxS⟩
  have hle := comm_le_nine hS (not_cyclic hF hS)
  -- the `9` commutators `g x g⁻¹ x⁻¹`
  have hconj : (univ.image fun g : S => g * xs * g⁻¹).card = 9 := by
    have e : (univ.image fun g : S => ((g * xs * g⁻¹ : S) : Collineation pl)) =
        univ.filter fun y => ∃ g ∈ S, g * x * g⁻¹ = y := by
      ext y
      simp only [mem_image, mem_univ, true_and, mem_filter]
      constructor
      · rintro ⟨g, rfl⟩; exact ⟨g, g.2, rfl⟩
      · rintro ⟨g, hg, rfl⟩; exact ⟨⟨g, hg⟩, rfl⟩
    rw [← card_conj hF hS hxS hx3 hxF, ← e,
      show (univ.image fun g : S => ((g * xs * g⁻¹ : S) : Collineation pl)) =
        (univ.image fun g : S => g * xs * g⁻¹).image Subtype.val from Finset.image_image.symm,
      card_image_of_injective _ Subtype.val_injective]
  have hsub : (univ.image fun g : S => g * xs * g⁻¹).image (fun y => y * xs⁻¹) ⊆
      univ.filter fun d => d ∈ commutator S := by
    intro d hd
    obtain ⟨y, hy, rfl⟩ := mem_image.1 hd
    obtain ⟨g, -, rfl⟩ := mem_image.1 hy
    rw [mem_filter]
    refine ⟨mem_univ _, ?_⟩
    have := Subgroup.commutator_mem_commutator (Subgroup.mem_top g) (Subgroup.mem_top xs)
    rwa [commutatorElement_def] at this
  have h9 : 9 ≤ Nat.card (commutator S) := by
    have := card_le_card hsub
    rw [card_image_of_injective _ (mul_left_injective _), hconj] at this
    rw [Nat.card_eq_fintype_card, Fintype.card_subtype]
    exact this
  omega

/-- **Lemma 5.1 (3).** Every Fano element `v` of `S` lies in `[S,S] x ∪ [S,S] x⁻¹`. -/
theorem fano_coset (hF : S81Frame S z c a) {x : Collineation pl} (hxS : x ∈ S)
    (hx3 : orderOf x = 3) (hxF : x.IsFano) {v : Collineation pl} (hvS : v ∈ S)
    (hvF : v.IsFano) :
    (⟨v, hvS⟩ : S) * (⟨x, hxS⟩ : S)⁻¹ ∈ commutator S ∨
      (⟨v, hvS⟩ : S) * (⟨x, hxS⟩ : S) ∈ commutator S := by
  -- fixed points `R` of `x` and `R'` of `v` on `L`
  obtain ⟨R, hR⟩ := Finset.card_pos.1 (by rw [fano_on_line hxF (hF.fixa x hxS)]; norm_num :
    0 < (x.fixedPts.filter fun y => pl.inc y a).card)
  obtain ⟨R', hR'⟩ := Finset.card_pos.1 (by rw [fano_on_line hvF (hF.fixa v hvS)]; norm_num :
    0 < (v.fixedPts.filter fun y => pl.inc y a).card)
  rw [mem_filter, mem_fixedPts] at hR hR'
  have hv3 : orderOf v = 3 :=
    orderOf_eq_three (Or.inr (hF.stab3 R' hR'.2)) (Subgroup.mem_inf.2 ⟨hvS, hR'.1⟩)
      (fano_ne_one hvF)
  obtain ⟨h, hhS, hhR⟩ := hF.trans R R' hR.2 hR'.2
  -- `h x h⁻¹` fixes `R'`, so it is `v` or `v²`
  have hm : h * x * h⁻¹ ∈ S ⊓ stab pl R' := by
    refine Subgroup.mem_inf.2 ⟨S.mul_mem (S.mul_mem hhS hxS) (S.inv_mem hhS), ?_⟩
    show (h * x * h⁻¹).toP R' = R'
    rw [← hhR]
    simp [hR.1]
  rw [stab_eq_zpowers hF hvS hv3 hR'.2 hR'.1, ← mem_powers_iff_mem_zpowers,
    Submonoid.mem_powers_iff] at hm
  obtain ⟨k, hk⟩ := hm
  rw [← pow_mod_orderOf, hv3] at hk
  have hlt : k % 3 < 3 := Nat.mod_lt _ (by norm_num)
  set hs : S := ⟨h, hhS⟩
  set xs : S := ⟨x, hxS⟩
  set vs : S := ⟨v, hvS⟩
  have hk' : vs ^ (k % 3) = hs * xs * hs⁻¹ := Subtype.ext (by simpa using hk)
  have hv1 : vs ^ 3 = 1 := Subtype.ext (by simpa using pow_of_orderOf hv3)
  have hx1 : xs ^ 3 = 1 := Subtype.ext (by simpa using pow_of_orderOf hx3)
  interval_cases hkk : k % 3
  · exfalso
    rw [pow_zero] at hk'
    have : xs = 1 := by
      have := congrArg (fun t => hs⁻¹ * t * hs) hk'
      simpa [mul_assoc] using this.symm
    have : x = 1 := congrArg Subtype.val this
    rw [this, orderOf_one] at hx3
    norm_num at hx3
  · left
    rw [pow_one] at hk'
    rw [hk']
    have := Subgroup.commutator_mem_commutator (Subgroup.mem_top hs) (Subgroup.mem_top xs)
    rwa [commutatorElement_def] at this
  · right
    -- `v = v⁴ = (h x h⁻¹)² ` so `v = h x² h⁻¹ = h x⁻¹ h⁻¹`
    have hvv : vs = hs * xs⁻¹ * hs⁻¹ := by
      have e1 : vs = (vs ^ 2) ^ 2 := by
        rw [← pow_mul, show 2 * 2 = 3 + 1 by norm_num, pow_add, hv1, one_mul, pow_one]
      have e2 : xs⁻¹ = xs ^ 2 := by
        rw [inv_eq_iff_mul_eq_one, ← pow_succ', hx1]
      rw [e1, hk', e2, sq, sq]
      group
    rw [hvv]
    have := Subgroup.commutator_mem_commutator (Subgroup.mem_top hs) (Subgroup.mem_top xs⁻¹)
    rw [commutatorElement_def, inv_inv] at this
    exact this

/-- **Lemma 5.1 (3).** `x ∉ [S, S]`; hence `[S, S]` contains no Fano element. -/
theorem fano_not_mem_commutator (hF : S81Frame S z c a) (hS : Nat.card S = 81)
    {x : Collineation pl} (hxS : x ∈ S) (hx3 : orderOf x = 3) (hxF : x.IsFano)
    {v : Collineation pl} (hvS : v ∈ S) (hvF : v.IsFano) :
    (⟨v, hvS⟩ : S) ∉ commutator S := by
  -- first `x ∉ [S,S]`: otherwise all `18` Fano elements would lie in `[S,S]` (`9` elements)
  have hx : (⟨x, hxS⟩ : S) ∉ commutator S := by
    intro hxD
    have hsub : (univ.filter fun w => w ∈ S ∧ w.IsFano) ⊆
        (univ.filter fun d : S => d ∈ commutator S).image Subtype.val := by
      intro w hw
      obtain ⟨hwS, hwF⟩ := (mem_filter.1 hw).2
      rw [mem_image]
      refine ⟨⟨w, hwS⟩, mem_filter.2 ⟨mem_univ _, ?_⟩, rfl⟩
      rcases fano_coset hF hxS hx3 hxF hwS hwF with h | h
      · have := (commutator S).mul_mem h hxD
        rwa [inv_mul_cancel_right] at this
      · have := (commutator S).mul_mem h ((commutator S).inv_mem hxD)
        rwa [mul_inv_cancel_right] at this
    have := (card_le_card hsub).trans card_image_le
    rw [card_fano hF, ← Fintype.card_subtype, ← Nat.card_eq_fintype_card,
      card_commutator hF hS] at this
    norm_num at this
  intro hvD
  rcases fano_coset hF hxS hx3 hxF hvS hvF with h | h
  · apply hx
    have := (commutator S).mul_mem ((commutator S).inv_mem h) hvD
    rwa [mul_inv_rev, inv_inv, mul_assoc, inv_mul_cancel, mul_one] at this
  · apply hx
    have := (commutator S).mul_mem ((commutator S).inv_mem hvD) h
    rwa [inv_mul_cancel_left] at this

/-- **Lemma 5.1 (3).** `N = [S, S] ⟨x⟩` is a normal subgroup of `S` of order `27` containing all
Fano elements of `S`. -/
theorem exists_N' (hF : S81Frame S z c a) (hS : Nat.card S = 81) {x : Collineation pl}
    (hxS : x ∈ S) (hx3 : orderOf x = 3) (hxF : x.IsFano) :
    ∃ N : Subgroup S, N.Normal ∧ Nat.card N = 27 ∧ commutator S ≤ N ∧
      (∀ (v : Collineation pl) (hvS : v ∈ S), v.IsFano → (⟨v, hvS⟩ : S) ∈ N) ∧
      ∀ g, g ∈ N ↔ ∃ k : ℕ, g * ((⟨x, hxS⟩ : S) ^ k)⁻¹ ∈ commutator S := by
  set D := commutator S
  set xs : S := ⟨x, hxS⟩
  have hx1 : xs ^ 3 = 1 := Subtype.ext (by simpa using pow_of_orderOf hx3)
  have hDn : D.Normal := inferInstance
  let N : Subgroup S :=
    { carrier := {g | ∃ k : ℕ, g * (xs ^ k)⁻¹ ∈ D}
      one_mem' := ⟨0, by simp [D.one_mem]⟩
      mul_mem' := by
        rintro g h ⟨i, hi⟩ ⟨j, hj⟩
        refine ⟨i + j, ?_⟩
        have := D.mul_mem hi (hDn.conj_mem _ hj (xs ^ i))
        convert this using 1
        group
      inv_mem' := by
        rintro g ⟨i, hi⟩
        refine ⟨2 * i, ?_⟩
        have h1 := hDn.conj_mem _ (D.inv_mem hi) ((xs ^ i)⁻¹)
        have e : (xs ^ (2 * i))⁻¹ = xs ^ i := by
          rw [inv_eq_iff_mul_eq_one, ← pow_add, show 2 * i + i = 3 * i by ring, pow_mul, hx1,
            one_pow]
        rw [e]
        convert h1 using 1
        group }
  have hmemN : ∀ g, g ∈ N ↔ ∃ k : ℕ, g * (xs ^ k)⁻¹ ∈ D := fun g => Iff.rfl
  have hDN : D ≤ N := fun d hd => (hmemN d).2 ⟨0, by simpa using hd⟩
  have hxN : xs ∈ N := (hmemN xs).2 ⟨1, by simp [D.one_mem]⟩
  have hxD : xs ∉ D := fano_not_mem_commutator hF hS hxS hx3 hxF hxS hxF
  have hD9 := card_commutator hF hS
  -- `|N| ≤ 27`
  have hle : Nat.card N ≤ 27 := by
    have hsub : (univ.filter fun g => g ∈ N) ⊆
        ((univ.filter fun d => d ∈ D) ×ˢ range 3).image fun p => p.1 * xs ^ p.2 := by
      intro g hg
      obtain ⟨k, hk⟩ := (hmemN g).1 (mem_filter.1 hg).2
      rw [mem_image]
      refine ⟨(g * (xs ^ (k % 3))⁻¹, k % 3), ?_, by simp⟩
      rw [mem_product, mem_filter, mem_range]
      refine ⟨⟨mem_univ _, ?_⟩, Nat.mod_lt _ (by norm_num)⟩
      rwa [pow_mod_eq_of_pow_eq_one hx1]
    have := (card_le_card hsub).trans card_image_le
    have cN : (univ.filter fun g => g ∈ N).card = Nat.card N := by
      rw [Nat.card_eq_fintype_card, Fintype.card_subtype]
    have cD : (univ.filter fun d => d ∈ D).card = 9 := by
      rw [← hD9, Nat.card_eq_fintype_card, Fintype.card_subtype]
    rw [card_product, card_range, cD, cN] at this
    exact this
  have h27 : Nat.card N = 27 := by
    have hd : Nat.card N ∣ 3 ^ 4 := by
      rw [show (3 : ℕ) ^ 4 = 81 by norm_num, ← hS]
      exact Subgroup.card_subgroup_dvd_card N
    obtain ⟨k, hk, hkd⟩ := (Nat.dvd_prime_pow Nat.prime_three).1 hd
    have h9 : 9 ∣ Nat.card N := by rw [← hD9]; exact Subgroup.card_dvd_of_le hDN
    have hne : Nat.card N ≠ 9 := by
      intro h
      have := Subgroup.eq_of_le_of_card_ge hDN (by rw [h, hD9])
      exact hxD (this ▸ hxN)
    rw [hkd] at h9 hne hle ⊢
    interval_cases k <;> revert h9 hne hle <;> norm_num
  refine ⟨N, Subgroup.normal_of_index_eq_minFac_card ?_, h27, hDN, fun v hvS hvF => ?_, hmemN⟩
  · have := N.card_mul_index
    rw [h27, hS] at this
    rw [hS, show Nat.minFac 81 = 3 by norm_num]
    omega
  · rcases fano_coset hF hxS hx3 hxF hvS hvF with h | h
    · exact (hmemN _).2 ⟨1, by simpa using h⟩
    · refine (hmemN _).2 ⟨2, ?_⟩
      have e : (xs ^ 2)⁻¹ = xs := by
        rw [inv_eq_iff_mul_eq_one, ← pow_succ, hx1]
      rw [e]
      exact h

theorem exists_N (hF : S81Frame S z c a) (hS : Nat.card S = 81) {x : Collineation pl}
    (hxS : x ∈ S) (hx3 : orderOf x = 3) (hxF : x.IsFano) :
    ∃ N : Subgroup S, N.Normal ∧ Nat.card N = 27 ∧ commutator S ≤ N ∧
      ∀ (v : Collineation pl) (hvS : v ∈ S), v.IsFano → (⟨v, hvS⟩ : S) ∈ N := by
  obtain ⟨N, h1, h2, h3, h4, -⟩ := exists_N' hF hS hxS hx3 hxF
  exact ⟨N, h1, h2, h3, h4⟩

/-- **Lemma 5.1 (4).** Every line through `P` other than `L` contains exactly one point of
`Ω`. -/
theorem omega_on_pencil (hF : S81Frame S z c a) {m : L} (hcm : pl.inc c m) (hma : m ≠ a) :
    ((Omega pl S c a).filter fun q => pl.inc q m).card = 1 := by
  obtain ⟨R, ⟨hRm, hRa⟩, -⟩ := pl.point_on m a hma
  have hcR : c ≠ R := fun h => hF.nonInc (h ▸ hRa)
  have : Fact (Nat.Prime 3) := ⟨by norm_num⟩
  obtain ⟨v, hv⟩ := exists_prime_orderOf_dvd_card' (G := (S ⊓ stab pl R : Subgroup _)) 3
    (dvd_of_eq (hF.stab3 R hRa).symm)
  have hv3 : orderOf (v : Collineation pl) = 3 := (Subgroup.orderOf_coe v).trans hv
  have hvm := v.2
  rw [Subgroup.mem_inf, mem_stab] at hvm
  have hvF := hF.stabFano R hRa v v.2 hv3
  have hvc : (v : Collineation pl).toP c = c := hF.fixc v hvm.1
  have hvmm : (v : Collineation pl).toL m = m :=
    fixed_line_of_fixed_points _ hvc hvm.2 hcR hcm hRm
  set F := ((v : Collineation pl).fixedPts.filter fun y => pl.inc y m)
  have hF3 : F.card = 3 := fano_on_line hvF hvmm
  have hcF : c ∈ F := mem_filter.2 ⟨mem_fixedPts.2 hvc, hcm⟩
  have hRF : R ∈ (F.erase c) := mem_erase.2 ⟨hcR.symm, mem_filter.2 ⟨mem_fixedPts.2 hvm.2, hRm⟩⟩
  have h1 : ((F.erase c).erase R).card = 1 := by
    rw [card_erase_of_mem hRF, card_erase_of_mem hcF, hF3]
  obtain ⟨ω, hω⟩ := card_eq_one.1 h1
  have hωmem : ω ∈ (F.erase c).erase R := by rw [hω]; exact mem_singleton_self _
  simp only [F, mem_erase, mem_filter, mem_fixedPts] at hωmem
  obtain ⟨hωR, hωc, hωfix, hωm⟩ := hωmem
  have hωa : ¬ pl.inc ω a := fun h => hωR (pl.pt_eq_of_inc_inc hma hωm h hRm hRa)
  rw [card_eq_one]
  refine ⟨ω, ?_⟩
  ext q
  simp only [mem_filter, mem_singleton, Omega, offPL, mem_univ, true_and]
  constructor
  · rintro ⟨⟨⟨hqc, hqa⟩, w, hwS, hw1, hwq⟩, hqm⟩
    have hwc : w.toP c = c := hF.fixc w hwS
    have hwm : w.toL m = m := fixed_line_of_fixed_points _ hwc hwq (Ne.symm hqc) hcm hqm
    have hwR : w.toP R = R :=
      fixed_point_of_fixed_lines _ hwm (hF.fixa w hwS) hma hRm hRa
    have hw3 : orderOf w = 3 :=
      orderOf_eq_three (Or.inr (hF.stab3 R hRa)) (Subgroup.mem_inf.2 ⟨hwS, hwR⟩) hw1
    have hvw : (v : Collineation pl) ∈ Subgroup.zpowers w := by
      rw [← stab_eq_zpowers hF hwS hw3 hRa hwR]; exact v.2
    rw [← mem_powers_iff_mem_zpowers, Submonoid.mem_powers_iff] at hvw
    obtain ⟨k, hk⟩ := hvw
    have hvq : (v : Collineation pl).toP q = q := by
      rw [← hk, pow_toP]; exact Equiv.Perm.pow_apply_eq_self_of_apply_eq_self hwq k
    have hqR : q ≠ R := fun h => hqa (h ▸ hRa)
    have : q ∈ (F.erase c).erase R := by
      simp only [F, mem_erase, mem_filter, mem_fixedPts]
      exact ⟨hqR, hqc, hvq, hqm⟩
    rw [hω] at this
    exact mem_singleton.1 this
  · rintro rfl
    exact ⟨⟨⟨hωc, hωa⟩, v, hvm.1, fun h => by rw [h, orderOf_one] at hv3; norm_num at hv3,
      hωfix⟩, hωm⟩

end frame

end Order26
