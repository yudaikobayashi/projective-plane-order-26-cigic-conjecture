import Order26.Five

/-!
# Elements of order `3`; Theorem 3.4

* `not_nine_dvd_of_fano`: a subgroup all of whose elements of order `3` are Fano elements has
  order not divisible by `9` (Theorem 3.4 (1), first part, and (2) with `t = 4`: an element of
  order `9` with Fano cube, or a subgroup `ℤ₃²` of Fano elements, is impossible);
* `theorem_3_4_3`: `3⁵ ∤ |G|`, i.e. a Sylow `3`-subgroup has order at most `81`.
-/

open Finset
open scoped Classical

namespace Order26

open Collineation

variable {P L : Type*} [Fintype P] [Fintype L] {pl : ProjectivePlane P L 26}

/-- **Theorem 3.4 (1), (2).** If all elements of order `3` of a subgroup `V` are Fano elements,
then `9 ∤ |V|`: a subgroup of order `9` of `V` would be cyclic with Fano cube (then `9 ∣ 696`)
or elementary abelian with all `8` non-trivial elements Fano (then `9 ∣ 703 + 8 · 7`). -/
theorem not_nine_dvd_of_fano (V : Subgroup (Collineation pl))
    (hV : ∀ v ∈ V, orderOf v = 3 → v.IsFano) : ¬ 9 ∣ Nat.card V := by
  intro h9
  have : Fact (Nat.Prime 3) := ⟨by norm_num⟩
  obtain ⟨W', hW'⟩ := Sylow.exists_subgroup_card_pow_prime (G := V) 3 (n := 2)
    (by rw [show (3 : ℕ) ^ 2 = 9 by norm_num]; exact h9)
  set W := W'.map V.subtype with hWdef
  have hW : Nat.card W = 9 := by
    rw [hWdef, Subgroup.card_map_of_injective V.subtype_injective, hW']
    norm_num
  have hWV : W ≤ V := Subgroup.map_subtype_le W'
  by_cases hcyc : ∃ g ∈ W, orderOf g = 9
  · obtain ⟨g, hgW, hg⟩ := hcyc
    have hg3 : orderOf (g ^ 3) = 3 := by
      rw [orderOf_pow' g (by norm_num), hg]; norm_num
    obtain ⟨T, hF⟩ := hV _ (V.pow_mem (hWV hgW) 3) hg3
    have hd := sq_dvd_card_moved g Nat.prime_three (by rw [hg]; norm_num)
    have hsplit := Finset.card_filter_add_card_filter_not (s := (univ : Finset P))
      (p := fun x => (g ^ 3).toP x = x)
    have hfp : (univ.filter fun x => (g ^ 3).toP x = x) = (g ^ 3).fixedPts := rfl
    rw [hfp, fano_card hF, card_univ, pl.card_points] at hsplit
    have e2 : (univ.filter fun x => (g ^ 3).toP x ≠ x) =
        univ.filter fun x => ¬ (g ^ 3).toP x = x := rfl
    rw [e2] at hd
    norm_num at hsplit
    omega
  · push_neg at hcyc
    have hW3 : ∀ w ∈ W, w ≠ 1 → orderOf w = 3 := by
      intro w hw hw1
      have hd := orderOf_dvd_of_mem W hw
      rw [hW, show (9 : ℕ) = 3 ^ 2 by norm_num] at hd
      obtain ⟨j, hj, hjd⟩ := (Nat.dvd_prime_pow Nat.prime_three).mp hd
      interval_cases j
      · rw [pow_zero, orderOf_eq_one_iff] at hjd; exact absurd hjd hw1
      · rw [hjd]; norm_num
      · exact absurd hjd (by norm_num; exact hcyc w hw)
    have hB := burnside_sub W univ (fun _ _ _ _ => mem_univ _)
    have hsum : ∑ w ∈ (kset W).erase 1, (univ.filter fun x => w.toP x = x).card = 8 * 7 := by
      rw [sum_congr rfl (g := fun _ => 7)]
      · rw [sum_const, card_erase_of_mem (mem_kset.2 W.one_mem), card_kset, hW, smul_eq_mul]
      · intro w hw
        obtain ⟨T, hF⟩ := hV w (hWV (mem_kset.1 (mem_of_mem_erase hw)))
          (hW3 w (mem_kset.1 (mem_of_mem_erase hw)) (ne_of_mem_erase hw))
        exact fano_card hF
    rw [hsum, hW, card_univ, pl.card_points] at hB
    norm_num at hB

/-- **Theorem 3.4 (3).** A Sylow `3`-subgroup of `G` has order at most `81`: `3⁵ ∤ |G|`. -/
theorem theorem_3_4_3 (hC : Cigic pl) : ¬ 3 ^ 5 ∣ Nat.card (Collineation pl) := by
  intro hdvd
  have : Fact (Nat.Prime 3) := ⟨by norm_num⟩
  obtain ⟨H, hH⟩ := Sylow.exists_subgroup_card_pow_prime 3 hdvd
  obtain ⟨z, hzH, hz, hzc⟩ := exists_central H 3 5 (by norm_num) hH
  rcases hC.order3 z hz with ⟨c, a, hca, hfP, hfL⟩ | ⟨T, hF⟩
  · -- `z` is an antiflag element: `H` fixes `c` and `a`
    have hHa : ∀ h ∈ H, h.toL a = a := fun h hh => comm_fix_line hfL (hzc h hh)
    have hHc : ∀ h ∈ H, h.toP c = c := fun h hh => comm_fix_pt hfP (hzc h hh)
    obtain ⟨R, hR⟩ : (univ.filter fun x => pl.inc x a).Nonempty := by
      rw [← card_pos, pl.card_on_line a]; norm_num
    rw [mem_filter] at hR
    have hK : ∀ v ∈ H ⊓ stab pl R, orderOf v = 3 → v.IsFano := by
      intro v hv hv3
      rw [Subgroup.mem_inf, mem_stab] at hv
      rcases hC.order3 v hv3 with ⟨c', a', -, hfP', -⟩ | hF'
      · exfalso
        have h1 := (fixed_iff hfP' c).mp (hHc v hv.1)
        have h2 := (fixed_iff hfP' R).mp hv.2
        have hRc : R = c := h2.trans h1.symm
        rw [hRc] at hR
        exact hca hR.2
      · exact hF'
    have h9 := not_nine_dvd_of_fano _ hK
    have hK3 : Nat.card (H ⊓ stab pl R : Subgroup (Collineation pl)) ≤ 3 := by
      have hd : Nat.card (H ⊓ stab pl R : Subgroup (Collineation pl)) ∣ 3 ^ 5 :=
        hH ▸ Subgroup.card_dvd_of_le inf_le_left
      obtain ⟨j, hj, hjd⟩ := (Nat.dvd_prime_pow Nat.prime_three).mp hd
      rw [hjd] at h9 ⊢
      have hj1 : j ≤ 1 := by
        by_contra hj2
        exact h9 ((show 9 ∣ 3 ^ 2 by norm_num).trans (pow_dvd_pow 3 (by omega)))
      interval_cases j <;> norm_num
    have hle := card_le_mul_card_image (kset H) 3 (f := fun h => h.toP R) (by
      intro y hy
      obtain ⟨h0, hh0, rfl⟩ := mem_image.1 hy
      calc ((kset H).filter fun h => h.toP R = h0.toP R).card
          ≤ (kset (H ⊓ stab pl R)).card := by
            refine card_le_card_of_injOn (fun h => h0⁻¹ * h) ?_ ?_
            · intro h hh
              rw [mem_coe, mem_filter] at hh
              rw [mem_coe, mem_kset, Subgroup.mem_inf, mem_stab]
              refine ⟨H.mul_mem (H.inv_mem (mem_kset.1 hh0)) (mem_kset.1 hh.1), ?_⟩
              simp only [mul_toP, inv_toP, Equiv.Perm.mul_apply, hh.2]
              exact Equiv.Perm.inv_eq_iff_eq.2 rfl
            · intro h _ h' _ hhh
              exact mul_left_cancel hhh
        _ ≤ 3 := by rw [card_kset]; exact hK3)
    have himg : ((kset H).image fun h => h.toP R).card ≤ 27 := by
      have : ((kset H).image fun h => h.toP R) ⊆ univ.filter fun x => pl.inc x a := by
        intro y hy
        obtain ⟨h, hh, rfl⟩ := mem_image.1 hy
        rw [mem_filter]
        exact ⟨mem_univ _, (inc_fixed_line (hHa h (mem_kset.1 hh)) R).2 hR.2⟩
      have := card_le_card this
      rwa [pl.card_on_line a] at this
    rw [card_kset, hH] at hle
    omega
  · -- `z` is a Fano element: `H` acts on its subplane
    have hHF : ∀ (h : H) x, x ∈ z.fixedPts → actP H h x ∈ z.fixedPts :=
      fun h x hx => maps_fixedPts (hzc h h.2) hx
    letI := actOn (actP H) z.fixedPts hHF
    set φ := MulAction.toPermHom H {x // x ∈ z.fixedPts} with hφ
    have hcard := Subgroup.card_ker_mul_card_range φ
    rw [hH] at hcard
    have hr : Nat.card φ.range ∣ 5040 := by
      have := Subgroup.card_subgroup_dvd_card φ.range
      rwa [Nat.card_perm, Nat.card_eq_finsetCard, fano_card hF] at this
    set Kg := φ.ker.map H.subtype with hKg
    have hKgF : ∀ v ∈ Kg, orderOf v = 3 → v.IsFano := by
      intro v hv hv3
      obtain ⟨h, hker, rfl⟩ := Subgroup.mem_map.1 hv
      have hfix : ∀ x ∈ z.fixedPts, (h : Collineation pl).toP x = x := by
        intro x hx
        have := congrArg (fun π : Equiv.Perm {x // x ∈ z.fixedPts} => (π ⟨x, hx⟩ : P))
          (MonoidHom.mem_ker.1 hker)
        exact this
      rcases hC.order3 _ hv3 with ⟨c', a', -, hfP', -⟩ | hF'
      · exfalso
        have hsub : z.fixedPts ⊆ (h : Collineation pl).fixedPts :=
          fun x hx => mem_fixedPts.2 (hfix x hx)
        have := card_le_card hsub
        have hfP'' : (h : Collineation pl).fixedPts = {c'} := hfP'
        rw [fano_card hF, hfP'', card_singleton] at this
        omega
      · exact hF'
    have h9 := not_nine_dvd_of_fano _ hKgF
    rw [hKg, Subgroup.card_map_of_injective H.subtype_injective] at h9
    have hd : Nat.card φ.ker ∣ 3 ^ 5 := ⟨_, hcard.symm⟩
    obtain ⟨j, hj, hjd⟩ := (Nat.dvd_prime_pow Nat.prime_three).mp hd
    rw [hjd] at h9 hcard
    have hj1 : j ≤ 1 := by
      by_contra hj2
      exact h9 ((show 9 ∣ 3 ^ 2 by norm_num).trans (pow_dvd_pow 3 (by omega)))
    interval_cases j
    · rw [pow_zero, one_mul] at hcard
      rw [hcard] at hr
      norm_num at hr
    · have h81 : Nat.card φ.range = 81 := by
        have : 3 ^ 1 * 81 = 3 ^ 5 := by norm_num
        rw [← this] at hcard
        exact Nat.eq_of_mul_eq_mul_left (by norm_num) hcard
      rw [h81] at hr
      norm_num at hr

end Order26
