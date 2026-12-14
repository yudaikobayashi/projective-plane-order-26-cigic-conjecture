import Order26.Count

/-!
# Elements of order `5` and `25`; Theorem 3.3

* `sq_dvd_card_moved`: if `g` has order `p²`, the points moved by `g ^ p` lie in orbits of
  length `p²` (used here for `p = 5` and, in `Order26.Three`, for `p = 3`);
* `theorem_3_3_2`: if `g` has order `25`, then `g ^ 5` has `k = 2`;
* `theorem_3_3_1`: in a subgroup `E ≅ ℤ₅²` all elements `≠ 1` have the same three fixed points
  (so `k = 2`);
* `theorem_3_3_3`: `5³ ∤ |G|`.
-/

open Finset
open scoped Classical

namespace Order26

open Collineation

variable {P L : Type*} [Fintype P] [Fintype L] {n : ℕ} {pl : ProjectivePlane P L n}

/-- If `g` has order `p²`, then `p²` divides the number of points moved by `g ^ p`. -/
theorem sq_dvd_card_moved (g : Collineation pl) {p : ℕ} (hp : p.Prime) (hg : orderOf g = p ^ 2) :
    p ^ 2 ∣ (univ.filter fun x => (g ^ p).toP x ≠ x).card := by
  set H := Subgroup.zpowers g
  set S := univ.filter fun x => (g ^ p).toP x ≠ x
  have hcomm : ∀ h : H, Commute (h : Collineation pl) (g ^ p) := by
    rintro ⟨h, hh⟩
    obtain ⟨k, rfl⟩ := Subgroup.mem_zpowers_iff.mp hh
    exact (Commute.self_pow g p).zpow_left k
  have hS : ∀ (h : H) x, x ∈ S → actP H h x ∈ S := by
    intro h x hx
    simp only [S, mem_filter, mem_univ, true_and, actP_apply] at hx ⊢
    intro hfix
    apply hx
    have e := congrArg (fun f : Equiv.Perm P => f x) (congrArg Collineation.toP (hcomm h).eq)
    simp only [mul_toP, Equiv.Perm.mul_apply] at e
    rw [← e] at hfix
    exact (h : Collineation pl).toP.injective hfix
  have hN0 : 0 < p ^ 2 := pow_pos hp.pos 2
  have hgN : g ^ (p ^ 2) = 1 := hg ▸ pow_orderOf_eq_one g
  have hfree : ∀ h : H, h ≠ 1 → ∀ x ∈ S, actP H h x ≠ x := by
    rintro ⟨h, hh⟩ h1 x hx hfix
    simp only [S, mem_filter, mem_univ, true_and] at hx
    obtain ⟨i, hi, rfl⟩ := mem_image.mp (mem_zpowers_iff_mem_range_orderOf.mp hh)
    rw [mem_range, hg] at hi
    have hx' : x ∈ (g ^ i).fixedPts := mem_fixedPts.2 hfix
    rw [fixedPts_pow_gcd g hN0 hgN i] at hx'
    obtain ⟨j, hj, hgcd⟩ := (Nat.dvd_prime_pow hp).mp (Nat.gcd_dvd_right i (p ^ 2))
    have hj2 : j ≠ 2 := by
      rintro rfl
      have hdvd : p ^ 2 ∣ i := hgcd ▸ Nat.gcd_dvd_left i (p ^ 2)
      have hi0 : i = 0 := Nat.eq_zero_of_dvd_of_lt hdvd hi
      apply h1
      ext1
      simp [hi0]
    have hsub : (g ^ Nat.gcd i (p ^ 2)).fixedPts ⊆ (g ^ p).fixedPts := by
      have e : g ^ p = (g ^ Nat.gcd i (p ^ 2)) ^ (p / Nat.gcd i (p ^ 2)) := by
        rw [← pow_mul, Nat.mul_div_cancel']
        rw [hgcd]
        simpa using pow_dvd_pow p (show j ≤ 1 by omega)
      rw [e]
      exact fixedPts_subset_pow _ _
    exact hx (mem_fixedPts.1 (hsub hx'))
  have := card_dvd_of_free (actP H) S hS hfree
  rwa [← Nat.card_eq_fintype_card, Nat.card_zpowers, hg] at this

variable {pl : ProjectivePlane P L 26}

lemma orderOf_eq_of_mem {g : Collineation pl} (hg : g ^ 5 = 1) (hg1 : g ≠ 1) : orderOf g = 5 := by
  have : Fact (Nat.Prime 5) := ⟨by norm_num⟩
  exact orderOf_eq_prime hg hg1

/-- **Theorem 3.3 (2).** If `g` has order `25`, then `g ^ 5` has `k = 2`. -/
theorem theorem_3_3_2 {g : Collineation pl} (hg : orderOf g = 25) {c : P} {a : L} {k : ℕ}
    (hk : k = 2 ∨ k = 12 ∨ k = 22) (h : (g ^ 5).IsSemiHomology c a k) : k = 2 := by
  have hd := sq_dvd_card_moved g Nat.prime_five (by rw [hg]; norm_num)
  have hsplit := Finset.card_filter_add_card_filter_not (s := (univ : Finset P))
    (p := fun x => (g ^ 5).toP x = x)
  have hfp : (univ.filter fun x => (g ^ 5).toP x = x) = (g ^ 5).fixedPts := rfl
  rw [hfp, h.card, card_univ, pl.card_points] at hsplit
  obtain ⟨t, ht⟩ := hd
  have e2 : (univ.filter fun x => (g ^ 5).toP x ≠ x) = univ.filter fun x => ¬ (g ^ 5).toP x = x :=
    rfl
  rw [e2] at ht
  norm_num at hsplit
  rcases hk with rfl | rfl | rfl <;> omega

/-- `g ^ 5` fixes exactly three points if `g` has order `25`. -/
theorem card_fixedPts_pow_five (hC : Cigic pl) {g : Collineation pl} (hg : orderOf g = 25) :
    (g ^ 5).fixedPts.card = 3 := by
  have h5 : orderOf (g ^ 5) = 5 := by
    rw [orderOf_pow' g (by norm_num), hg]; norm_num
  obtain ⟨c, a, k, hk, h⟩ := hC.order5 _ h5
  rw [h.card, theorem_3_3_2 hg hk h]

lemma comm_of_card_25 {E : Subgroup (Collineation pl)} (hE : Nat.card E = 25) :
    ∀ f ∈ E, ∀ g ∈ E, Commute f g := by
  have : Fact (Nat.Prime 5) := ⟨by norm_num⟩
  have hE' : Nat.card E = 5 ^ 2 := by rw [hE]; norm_num
  intro f hf g hg
  have h := (IsPGroup.isMulCommutative_of_card_eq_prime_sq hE').is_comm.comm
    (⟨f, hf⟩ : E) ⟨g, hg⟩
  exact congrArg Subtype.val h

/-- **Theorem 3.3 (1).** In a subgroup `E` of order `25` and exponent `5`, every element `e ≠ 1`
fixes exactly the common fixed points of `E`, and these are three points (so `k = 2`). -/
theorem theorem_3_3_1 (hC : Cigic pl) (E : Subgroup (Collineation pl)) (hE : Nat.card E = 25)
    (hE5 : ∀ e ∈ E, e ^ 5 = 1) {e : Collineation pl} (he : e ∈ E) (he1 : e ≠ 1) :
    e.fixedPts = fixAll E ∧ e.fixedPts.card = 3 := by
  have : Fact (Nat.Prime 5) := ⟨by norm_num⟩
  have hE' : Nat.card E = 5 ^ 2 := by rw [hE]; norm_num
  have hEp : IsPGroup 5 E := IsPGroup.of_card hE'
  have hcomm := comm_of_card_25 hE
  have he5 : orderOf e = 5 := orderOf_eq_of_mem (hE5 e he) he1
  obtain ⟨c, a, k, hk, h⟩ := hC.order5 e he5
  have hmaps : ∀ f ∈ E, ∀ x ∈ e.fixedPts, f.toP x ∈ e.fixedPts :=
    fun f hf x hx => maps_fixedPts (hcomm f hf e he) hx
  have hsub : fixAll E ⊆ e.fixedPts := fun x hx => mem_fixedPts.2 (mem_fixAll.1 hx e he)
  by_cases hk2 : k = 2
  · have hmod := pgroup_modEq (actP E) e.fixedPts hEp (fun f x hx => hmaps f f.2 x hx)
    rw [h.card, hk2] at hmod
    have hle : (e.fixedPts.filter fun x => ∀ f : E, actP E f x = x).card ≤ 3 :=
      (card_filter_le _ _).trans (by rw [h.card, hk2])
    have hF3 : (e.fixedPts.filter fun x => ∀ f : E, actP E f x = x).card = 3 := by
      unfold Nat.ModEq at hmod; omega
    have hFeq : (e.fixedPts.filter fun x => ∀ f : E, actP E f x = x) = e.fixedPts :=
      eq_of_subset_of_card_le (filter_subset _ _) (by rw [hF3, h.card, hk2])
    refine ⟨Subset.antisymm ?_ hsub, by rw [h.card, hk2]⟩
    intro x hx
    rw [← hFeq] at hx
    rw [mem_fixAll]
    intro g hg
    exact (mem_filter.1 hx).2 ⟨g, hg⟩
  exfalso
  have hk3 : 3 ≤ k := by omega
  have hfix : ∀ f ∈ E, f.toL a = a ∧ f.toP c = c := fun f hf => h.fixes hk3 f (hmaps f hf)
  set Fa := (fixAll E).filter fun x => pl.inc x a with hFa
  set Y := univ.filter fun x => pl.inc x a ∧ x ∉ fixAll E with hY
  set m := Fa.card with hm
  have hYcard : Y.card + m = 27 := by
    have h1 := Finset.card_filter_add_card_filter_not (s := univ.filter fun x => pl.inc x a)
      (p := fun x => x ∈ fixAll E)
    rw [pl.card_on_line a] at h1
    have e1 : ((univ.filter fun x => pl.inc x a).filter fun x => x ∈ fixAll E) = Fa := by
      ext x; simp [hFa, and_comm]
    have e2 : ((univ.filter fun x => pl.inc x a).filter fun x => ¬ x ∈ fixAll E) = Y := by
      ext x; simp [hY]
    rw [e1, e2] at h1
    omega
  -- `E` acts on `Y`
  have hYinv : ∀ f ∈ E, ∀ x ∈ Y, f.toP x ∈ Y := by
    intro f hf x hx
    rw [hY, mem_filter] at hx ⊢
    refine ⟨mem_univ _, (inc_fixed_line (hfix f hf).1 x).2 hx.2.1, fun hfx => hx.2.2 ?_⟩
    rw [mem_fixAll] at hfx ⊢
    intro g hg
    have h1 := hfx g hg
    have h2 := congrArg (fun φ : Equiv.Perm P => φ x) (congrArg Collineation.toP (hcomm g hg f hf).eq)
    simp only [mul_toP, Equiv.Perm.mul_apply] at h2
    rw [h2] at h1
    exact f.toP.injective h1
  set E1 := (kset E).erase 1 with hE1
  have hE1card : E1.card = 24 := by
    rw [hE1, card_erase_of_mem (mem_kset.2 E.one_mem), card_kset, hE]
  have hE1mem : ∀ g ∈ E1, g ∈ E ∧ g ≠ 1 := fun g hg =>
    ⟨mem_kset.1 (mem_of_mem_erase hg), ne_of_mem_erase hg⟩
  have hE1ord : ∀ g ∈ E1, orderOf g = 5 := fun g hg =>
    orderOf_eq_of_mem (hE5 g (hE1mem g hg).1) (hE1mem g hg).2
  -- fixed points of `g ∈ E` on `a`
  have hsplit : ∀ g ∈ E, (g.fixedPts.filter fun x => pl.inc x a).card =
      (Y.filter fun x => g.toP x = x).card + m := by
    intro g hg
    have e1 : (g.fixedPts.filter fun x => pl.inc x a) = (Y.filter fun x => g.toP x = x) ∪ Fa := by
      ext x
      simp only [mem_filter, mem_union, mem_fixedPts, hY, hFa, mem_univ, true_and]
      constructor
      · rintro ⟨hgx, hxa⟩
        by_cases hx : x ∈ fixAll E
        · exact Or.inr ⟨hx, hxa⟩
        · exact Or.inl ⟨⟨hxa, hx⟩, hgx⟩
      · rintro (⟨⟨hxa, -⟩, hgx⟩ | ⟨hx, hxa⟩)
        · exact ⟨hgx, hxa⟩
        · exact ⟨mem_fixAll.1 hx g hg, hxa⟩
    rw [e1, card_union_of_disjoint]
    rw [disjoint_left]
    intro x hx hx'
    simp only [hY, hFa, mem_filter, mem_univ, true_and] at hx hx'
    exact hx.1.2 hx'.1
  have hkey : ∀ g ∈ E1, (Y.filter fun x => g.toP x = x).card + m ≤ 2 ∨
      (Y.filter fun x => g.toP x = x).card + m = 12 ∨
      (Y.filter fun x => g.toP x = x).card + m = 22 := by
    intro g hg
    obtain ⟨c', a', k', hk', h'⟩ := hC.order5 g (hE1ord g hg)
    rw [← hsplit g (hE1mem g hg).1]
    by_cases haa : a = a'
    · subst haa
      rw [h'.2.2.2]
      omega
    · exact Or.inl (h'.card_line_le haa)
  have he_cnt : (Y.filter fun x => e.toP x = x).card + m = k := by
    rw [← hsplit e he, h.2.2.2]
  -- `m ≡ k (mod 5)`
  have hmk : k % 5 = m % 5 := by
    have hinv : ∀ (f : E) x, x ∈ (e.fixedPts.filter fun x => pl.inc x a) →
        actP E f x ∈ (e.fixedPts.filter fun x => pl.inc x a) := by
      intro f x hx
      rw [mem_filter] at hx ⊢
      exact ⟨hmaps f f.2 x hx.1, (inc_fixed_line (hfix f f.2).1 x).2 hx.2⟩
    have hmod := pgroup_modEq (actP E) _ hEp hinv
    rw [h.2.2.2] at hmod
    have e1 : ((e.fixedPts.filter fun x => pl.inc x a).filter fun x => ∀ f : E, actP E f x = x) =
        Fa := by
      ext x
      simp only [mem_filter, hFa, mem_fixAll, actP_apply, Subtype.forall]
      constructor
      · rintro ⟨⟨-, hxa⟩, hall⟩
        exact ⟨hall, hxa⟩
      · rintro ⟨hall, hxa⟩
        exact ⟨⟨mem_fixedPts.2 (hall e he), hxa⟩, hall⟩
    rw [e1] at hmod
    exact hmod
  -- Burnside on `Y`
  have hB := burnside_sub E Y hYinv
  rw [hE, ← hE1] at hB
  -- double counting
  have hdc : ∑ g ∈ E1, (Y.filter fun x => g.toP x = x).card ≤ 4 * Y.card := by
    have e1 := sum_card_bipartiteAbove_eq_sum_card_bipartiteBelow (s := E1) (t := Y)
      (r := fun g x => g.toP x = x)
    simp only [bipartiteAbove, bipartiteBelow] at e1
    rw [e1, mul_comm, ← smul_eq_mul, ← sum_const]
    apply sum_le_sum
    intro y hy
    have hyf : y ∉ fixAll E := by
      rw [hY, mem_filter] at hy
      exact hy.2.2
    have hle := card_inf_stab_le E Nat.prime_five hE' hyf
    have hsub : (E1.filter fun g => g.toP y = y) ⊆ (kset (E ⊓ stab pl y)).erase 1 := by
      intro g hg
      rw [mem_filter] at hg
      exact mem_erase.2 ⟨(hE1mem g hg.1).2,
        mem_kset.2 (Subgroup.mem_inf.2 ⟨(hE1mem g hg.1).1, hg.2⟩)⟩
    have := card_le_card hsub
    rw [card_erase_of_mem (mem_kset.2 (Subgroup.one_mem _)), card_kset] at this
    omega
  have hle_e : (Y.filter fun x => e.toP x = x).card ≤
      ∑ g ∈ E1, (Y.filter fun x => g.toP x = x).card :=
    single_le_sum (f := fun g => (Y.filter fun x => g.toP x = x).card) (fun _ _ => Nat.zero_le _)
      (mem_erase.2 ⟨he1, mem_kset.2 he⟩)
  have hk' : k = 12 ∨ k = 22 := by omega
  -- the cases `m = 7, 17`
  have h120 : m = 7 ∨ m = 17 → 120 ≤ ∑ g ∈ E1, (Y.filter fun x => g.toP x = x).card := by
    intro hm7
    have := card_nsmul_le_sum E1 (fun g => (Y.filter fun x => g.toP x = x).card) 5
      (fun g hg => by have := hkey g hg; omega)
    rw [hE1card, smul_eq_mul] at this
    omega
  -- the cases `m = 2, 12, 22`
  have h40 : m = 2 ∨ m = 12 ∨ m = 22 →
      40 ∣ ∑ g ∈ E1, (Y.filter fun x => g.toP x = x).card := by
    intro hm2
    refine four_dvd_sum (fun g => (Y.filter fun x => g.toP x = x).card) 10 _ E1 rfl hE1ord
      ?_ ?_ (fun g hg => by have := hkey g hg; omega)
    · intro g hg
      have ⟨hgE, hg1⟩ := hE1mem g hg
      refine mem_erase.2 ⟨fun h2 => ?_, mem_kset.2 (E.pow_mem hgE 2)⟩
      have := orderOf_dvd_of_pow_eq_one h2
      rw [hE1ord g hg] at this
      norm_num at this
    · intro g hg
      have hfp := fixedPts_pow_coprime g (N := 5) (by norm_num)
        (pow_of_orderOf (hE1ord g hg)) (i := 2) (by norm_num)
      congr 1
      apply filter_congr
      intro x _
      rw [← mem_fixedPts, ← mem_fixedPts, hfp]
  have hm5 : m ≤ 22 := by omega
  rcases hk' with hk' | hk' <;>
  · have : m = 2 ∨ m = 7 ∨ m = 12 ∨ m = 17 ∨ m = 22 := by omega
    rcases this with hmv | hmv | hmv | hmv | hmv
    · have := h40 (Or.inl hmv); omega
    · have := h120 (Or.inl hmv); omega
    · have := h40 (Or.inr (Or.inl hmv)); omega
    · have := h120 (Or.inr hmv); omega
    · have := h40 (Or.inr (Or.inr hmv)); omega

/-- An element of order `5` in a subgroup of order `25` fixes exactly three points. -/
lemma card_fixedPts_of_mem_25 (hC : Cigic pl) {K : Subgroup (Collineation pl)}
    (hK : Nat.card K = 25) {z : Collineation pl} (hzK : z ∈ K) (hz : orderOf z = 5) :
    z.fixedPts.card = 3 := by
  by_cases hcyc : ∃ g ∈ K, orderOf g = 25
  · obtain ⟨g, hgK, hg⟩ := hcyc
    have hle : Subgroup.zpowers g ≤ K := Subgroup.zpowers_le.2 hgK
    have heq := Subgroup.eq_of_le_of_card_ge hle (by rw [Nat.card_zpowers, hg, hK])
    have hz' : z ∈ Subgroup.zpowers g := by rw [heq]; exact hzK
    obtain ⟨i, hi, rfl⟩ := mem_image.1 (mem_zpowers_iff_mem_range_orderOf.mp hz')
    have hi0 : i ≠ 0 := by
      rintro rfl
      rw [pow_zero, orderOf_one] at hz
      norm_num at hz
    rw [orderOf_pow' g hi0, hg] at hz
    have hd : Nat.gcd 25 i ∣ 5 ^ 2 := Nat.gcd_dvd_left 25 i
    obtain ⟨j, hj, hjd⟩ := (Nat.dvd_prime_pow Nat.prime_five).mp hd
    have hgcd : Nat.gcd 25 i = 5 := by
      interval_cases j <;> rw [hjd] at hz ⊢
      · norm_num at hz
      · norm_num
      · norm_num at hz
    rw [fixedPts_pow_gcd g (N := 25) (by norm_num) (pow_of_orderOf hg) i, Nat.gcd_comm, hgcd]
    exact card_fixedPts_pow_five hC hg
  · push_neg at hcyc
    have hK5 : ∀ g ∈ K, g ^ 5 = 1 := by
      intro g hg
      have hd := orderOf_dvd_of_mem K hg
      rw [hK, show (25 : ℕ) = 5 ^ 2 by norm_num] at hd
      obtain ⟨j, hj, hjd⟩ := (Nat.dvd_prime_pow Nat.prime_five).mp hd
      apply orderOf_dvd_iff_pow_eq_one.mp
      interval_cases j
      · rw [hjd]; norm_num
      · rw [hjd]; norm_num
      · exact absurd hjd (by norm_num; exact hcyc g hg)
    exact (theorem_3_3_1 hC K hK hK5 hzK (by rintro rfl; rw [orderOf_one] at hz; norm_num at hz)).2

/-- **Theorem 3.3 (3).** `5³ ∤ |G|`. -/
theorem theorem_3_3_3 (hC : Cigic pl) : ¬ 5 ^ 3 ∣ Nat.card (Collineation pl) := by
  intro hdvd
  have : Fact (Nat.Prime 5) := ⟨by norm_num⟩
  obtain ⟨Q, hQ⟩ := Sylow.exists_subgroup_card_pow_prime 5 hdvd
  obtain ⟨z, hzQ, hz, hzc⟩ := exists_central Q 5 3 (by norm_num) hQ
  have hz5 : Nat.card (Subgroup.zpowers z) = 5 ^ 1 := by rw [Nat.card_zpowers, hz, pow_one]
  obtain ⟨K, hK, hzK⟩ := Sylow.exists_subgroup_card_pow_succ
    (dvd_trans (pow_dvd_pow 5 (by norm_num : 1 + 1 ≤ 3)) hdvd) hz5
  have hT : z.fixedPts.card = 3 :=
    card_fixedPts_of_mem_25 hC (by rw [hK]; norm_num) (hzK (Subgroup.mem_zpowers z)) hz
  obtain ⟨c, a, k, hk, h⟩ := hC.order5 z hz
  have hk2 : k = 2 := by have := h.card; omega
  have hQp : IsPGroup 5 Q := IsPGroup.of_card hQ
  have hmaps : ∀ q ∈ Q, ∀ x ∈ z.fixedPts, q.toP x ∈ z.fixedPts :=
    fun q hq x hx => maps_fixedPts (hzc q hq) hx
  have hQT : ∀ q ∈ Q, ∀ x ∈ z.fixedPts, q.toP x = x := by
    have hmod := pgroup_modEq (actP Q) z.fixedPts hQp (fun q x hx => hmaps q q.2 x hx)
    rw [hT] at hmod
    have hle : (z.fixedPts.filter fun x => ∀ q : Q, actP Q q x = x).card ≤ 3 :=
      (card_filter_le _ _).trans hT.le
    have h3 : (z.fixedPts.filter fun x => ∀ q : Q, actP Q q x = x).card = 3 := by
      unfold Nat.ModEq at hmod; omega
    have hFeq : (z.fixedPts.filter fun x => ∀ q : Q, actP Q q x = x) = z.fixedPts :=
      eq_of_subset_of_card_le (filter_subset _ _) (by rw [h3, hT])
    intro q hq x hx
    rw [← hFeq] at hx
    exact (mem_filter.1 hx).2 ⟨q, hq⟩
  -- the two fixed points of `z` on `a`
  have hA2 := h.2.2.2
  rw [hk2] at hA2
  obtain ⟨x1, x2, hx12, hA⟩ := card_eq_two.mp hA2
  have hx1 : x1 ∈ z.fixedPts.filter fun x => pl.inc x a := by rw [hA]; simp
  have hx2 : x2 ∈ z.fixedPts.filter fun x => pl.inc x a := by rw [hA]; simp
  rw [mem_filter] at hx1 hx2
  have hQa : ∀ q ∈ Q, q.toL a = a := fun q hq =>
    toL_eq_of_two hx12 hx1.2 hx2.2 (hQT q hq x1 hx1.1) (hQT q hq x2 hx2.1)
  -- the `25` other points of `a`
  set Y := univ.filter fun x => pl.inc x a ∧ x ∉ z.fixedPts with hY
  have hYcard : Y.card = 25 := by
    have h1 := Finset.card_filter_add_card_filter_not (s := univ.filter fun x => pl.inc x a)
      (p := fun x => x ∈ z.fixedPts)
    rw [pl.card_on_line a] at h1
    have e1 : ((univ.filter fun x => pl.inc x a).filter fun x => x ∈ z.fixedPts) =
        z.fixedPts.filter fun x => pl.inc x a := by
      ext x; simp [and_comm]
    have e2 : ((univ.filter fun x => pl.inc x a).filter fun x => ¬ x ∈ z.fixedPts) = Y := by
      ext x; simp [hY]
    rw [e1, e2, h.2.2.2, hk2] at h1
    omega
  have hYinv : ∀ (q : Q) x, x ∈ Y → actP Q q x ∈ Y := by
    intro q x hx
    rw [hY, mem_filter] at hx ⊢
    refine ⟨mem_univ _, (inc_fixed_line (hQa q q.2) x).2 hx.2.1, fun hqx => hx.2.2 ?_⟩
    have := hmaps _ (Q.inv_mem q.2) _ hqx
    simpa using this
  have hfree : ∀ q : Q, q ≠ 1 → ∀ x ∈ Y, actP Q q x ≠ x := by
    rintro ⟨q, hq⟩ hq1 x hx hqx
    have hq1' : q ≠ 1 := fun h1 => hq1 (Subtype.ext h1)
    simp only [actP_apply] at hqx
    have hq125 : q ^ (5 ^ 3) = 1 := by
      rw [← hQ]
      exact orderOf_dvd_iff_pow_eq_one.mp (orderOf_dvd_of_mem Q hq)
    have hx0 := orderOf_pow_div_prime Nat.prime_five hq125 hq1'
    set x0 := q ^ (orderOf q / 5) with hx0def
    have hx0Q : x0 ∈ Q := Q.pow_mem hq _
    have hx0x : x0.toP x = x := by
      rw [hx0def, pow_toP]
      exact Equiv.Perm.pow_apply_eq_self_of_apply_eq_self hqx _
    have hfp : x0.fixedPts = z.fixedPts := by
      by_cases hxz : x0 ∈ Subgroup.zpowers z
      · obtain ⟨i, hi, hzi⟩ := mem_image.1 (mem_zpowers_iff_mem_range_orderOf.mp hxz)
        rw [mem_range, hz] at hi
        have hi0 : i ≠ 0 := by
          rintro rfl
          rw [pow_zero] at hzi
          rw [← hzi, orderOf_one] at hx0
          norm_num at hx0
        have hcop : Nat.Coprime i 5 := by
          rcases (show i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 by omega) with rfl | rfl | rfl | rfl <;>
            norm_num
        rw [← hzi]
        exact fixedPts_pow_coprime z (by norm_num) (pow_of_orderOf hz) hcop
      · have hc : Commute x0 z := hzc x0 hx0Q
        have hE := card_pairSub (hc := hc) hx0 hz hxz
        have hE5 : ∀ g ∈ pairSub x0 z hc, g ^ 5 = 1 :=
          fun g hg => pow_five_pairSub (pow_of_orderOf hx0) (pow_of_orderOf hz) hg
        have h1 := (theorem_3_3_1 hC _ hE hE5 left_mem_pairSub
          (by rintro h0; rw [h0, orderOf_one] at hx0; norm_num at hx0)).1
        have h2 := (theorem_3_3_1 hC _ hE hE5 right_mem_pairSub
          (by rintro h0; rw [h0, orderOf_one] at hz; norm_num at hz)).1
        rw [h1, h2]
    have : x ∈ z.fixedPts := by rw [← hfp]; exact mem_fixedPts.2 hx0x
    rw [hY, mem_filter] at hx
    exact hx.2.2 this
  have := card_dvd_of_free (actP Q) Y hYinv hfree
  rw [← Nat.card_eq_fintype_card, hQ, hYcard] at this
  norm_num at this

end Order26
