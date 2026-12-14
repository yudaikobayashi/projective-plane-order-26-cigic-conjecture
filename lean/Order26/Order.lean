import Order26.Three

/-!
# Theorem 1.4: the order of the collineation group

The proof follows the paper, but avoids the Feit–Thompson theorem, Hall subgroups and Fitting
subgroups: the cases are separated by Sylow's theorems, and a normal `3`-subgroup is found by
Burnside's normal `p`-complement theorem or by a class-formula argument
(`exists_normal_of_card_sylow`).

* `card_dvd`: `|G|` divides `3⁴ · 5² · 13`;
* `theorem_1_4`: `G` is a `3`-group of order at most `81`, or `|G| ∈ {5, 25, 13}`, or `G` is cyclic
  of order `15`, or `G` is non-abelian of order `39` or `75`;
* `theorem_1_4_card`: `|G| ∈ {1, 3, 5, 9, 13, 15, 25, 27, 39, 75, 81}`.
-/

open Finset
open scoped Classical

namespace Order26

open Collineation

/-! ## A normal `3`-subgroup from `13` Sylow `3`-subgroups -/

section group

variable {G : Type*} [Group G] [Finite G]

/-- If `G` has `13` Sylow `3`-subgroups, each of index `13` and order divisible by `9`, then some
subgroup of index `3` of a Sylow `3`-subgroup `S` is normal in `G`. (A Sylow subgroup acts on the
other `12` by conjugation; the orbits have `3`-power lengths `> 1`, so one has length `3`, and the
stabiliser `S ∩ Q` has index `3` in both `S` and `Q`.) -/
theorem exists_normal_of_card_sylow (S : Sylow 3 G) (hn : Nat.card (Sylow 3 G) = 13)
    (hidx : (S : Subgroup G).index = 13) (h9 : 9 ∣ Nat.card S) :
    ∃ D : Subgroup G, D.Normal ∧ D ≤ S ∧ Nat.card D * 3 = Nat.card S := by
  have : Fact (Nat.Prime 3) := ⟨by norm_num⟩
  letI : Fintype (Sylow 3 G) := Fintype.ofFinite _
  letI : Fintype G := Fintype.ofFinite _
  obtain ⟨k, hk⟩ := IsPGroup.iff_card.mp S.isPGroup
  have hk2 : 2 ≤ k := by
    by_contra hk2
    rw [hk] at h9
    interval_cases k <;> norm_num at h9
  set X : Finset (Sylow 3 G) := univ.erase S with hX
  have hXcard : X.card = 12 := by
    rw [hX, card_erase_of_mem (mem_univ _), card_univ, ← Nat.card_eq_fintype_card, hn]
  set φ := MulAction.toPermHom (S : Subgroup G) (Sylow 3 G) with hφ
  have hφapply : ∀ (s : (S : Subgroup G)) (Q : Sylow 3 G), φ s Q = (s : G) • Q := fun s Q => rfl
  have hSS : ∀ s : (S : Subgroup G), (s : G) • S = S := fun s =>
    Sylow.smul_eq_iff_mem_normalizer.2 (Subgroup.le_normalizer s.2)
  have hXinv : ∀ (s : (S : Subgroup G)) Q, Q ∈ X → φ s Q ∈ X := by
    intro s Q hQ
    rw [hX, mem_erase] at hQ ⊢
    refine ⟨fun h => hQ.1 ?_, mem_univ _⟩
    rw [hφapply] at h
    have := congrArg (fun R => (s : G)⁻¹ • R) h
    simp only [inv_smul_smul] at this
    rw [this]
    exact hSS s⁻¹
  letI := actOn φ X hXinv
  have hclass := MulAction.card_eq_sum_card_group_div_card_stabilizer (S : Subgroup G)
    {Q // Q ∈ X}
  simp only [← Nat.card_eq_fintype_card] at hclass
  rw [Nat.card_eq_fintype_card, Fintype.card_coe, hXcard] at hclass
  -- the stabiliser of `Q ∈ X` lies in the normaliser of `Q`
  have hstab : ∀ (Q : {Q // Q ∈ X}) (s : (S : Subgroup G)),
      s ∈ MulAction.stabilizer (S : Subgroup G) Q → (s : G) ∈ Subgroup.normalizer (Q.1 : Set G) := by
    intro Q s hs
    rw [MulAction.mem_stabilizer_iff] at hs
    have h1 : φ s Q.1 = Q.1 := congrArg Subtype.val hs
    rw [hφapply] at h1
    exact Sylow.smul_eq_iff_mem_normalizer.1 h1
  have hdvdS : ∀ Q : {Q // Q ∈ X},
      Nat.card (MulAction.stabilizer (S : Subgroup G) Q) ∣ Nat.card (S : Subgroup G) :=
    fun Q => Subgroup.card_subgroup_dvd_card _
  obtain ⟨ω, hω⟩ : ∃ ω : Quotient (MulAction.orbitRel (S : Subgroup G) {Q // Q ∈ X}),
      Nat.card (S : Subgroup G) / Nat.card (MulAction.stabilizer (S : Subgroup G) ω.out) = 3 := by
    by_contra hno
    push_neg at hno
    have h9' : 9 ∣ ∑ ω : Quotient (MulAction.orbitRel (S : Subgroup G) {Q // Q ∈ X}),
        Nat.card (S : Subgroup G) / Nat.card (MulAction.stabilizer (S : Subgroup G) ω.out) := by
      apply Finset.dvd_sum
      intro ω _
      set Q := ω.out
      have hd := Nat.div_dvd_of_dvd (hdvdS Q)
      rw [hk] at hd
      obtain ⟨i, hi, hti⟩ := (Nat.dvd_prime_pow Nat.prime_three).mp hd
      rw [← hk] at hti
      have hi0 : i ≠ 0 := by
        rintro rfl
        rw [pow_zero] at hti
        have hcard : Nat.card (MulAction.stabilizer (S : Subgroup G) Q) =
            Nat.card (S : Subgroup G) := by
          have := Nat.div_mul_cancel (hdvdS Q)
          rw [hti, one_mul] at this
          exact this
        have htop := Subgroup.eq_top_of_card_eq _ hcard
        have hSN : (S : Subgroup G) ≤ Subgroup.normalizer (Q.1 : Set G) := by
          intro s hs
          exact hstab Q ⟨s, hs⟩ (htop ▸ Subgroup.mem_top _)
        have hinf := S.isPGroup.inf_normalizer_sylow Q.1
        rw [inf_eq_left.2 hSN] at hinf
        have hSQ : (S : Subgroup G) ≤ Q.1 := by rw [hinf]; exact inf_le_right
        have heq := S.maximal_isPGroup.eq_of_ge Q.1.isPGroup hSQ
        have hQX : Q.1 ∈ univ.erase S := Q.2
        exact (mem_erase.1 hQX).1 (Sylow.ext heq)
      have hi1 : i ≠ 1 := by
        rintro rfl
        exact hno ω (by rw [hti, pow_one])
      rw [hti]
      exact (show 9 ∣ 3 ^ 2 by norm_num).trans (pow_dvd_pow 3 (by omega))
    rw [← hclass] at h9'
    norm_num at h9'
  set Q := ω.out
  set D := (MulAction.stabilizer (S : Subgroup G) Q).map (S : Subgroup G).subtype with hD
  have hDcard : Nat.card D = Nat.card (MulAction.stabilizer (S : Subgroup G) Q) :=
    Subgroup.card_map_of_injective (S : Subgroup G).subtype_injective
  have hD3 : Nat.card D * 3 = Nat.card S := by
    have h := Nat.div_mul_cancel (hdvdS Q)
    rw [hω] at h
    rw [hDcard]
    linarith
  have hDS : D ≤ S := Subgroup.map_subtype_le _
  have hDQ : D ≤ Q.1 := by
    intro x hx
    obtain ⟨s, hs, rfl⟩ := Subgroup.mem_map.1 hx
    have h1 : (s : G) ∈ (S : Subgroup G) ⊓ Subgroup.normalizer (Q.1 : Set G) :=
      Subgroup.mem_inf.2 ⟨s.2, hstab Q s hs⟩
    rw [S.isPGroup.inf_normalizer_sylow Q.1] at h1
    exact (Subgroup.mem_inf.1 h1).2
  have hQcard : Nat.card (Q.1 : Subgroup G) = Nat.card (S : Subgroup G) := by
    rw [Sylow.card_eq_multiplicity, Sylow.card_eq_multiplicity]
  -- `D` is normal in `S` and in `Q`
  have hnorm : ∀ K : Subgroup G, D ≤ K → Nat.card K = Nat.card S → K ≤ Subgroup.normalizer (D : Set G) := by
    intro K hDK hK
    rw [← Subgroup.normal_subgroupOf_iff_le_normalizer hDK]
    apply Subgroup.normal_of_index_eq_minFac_card
    have hrel := Subgroup.relIndex_mul_card (H := D) (K := K)
    rw [inf_of_le_left hDK, hK, ← hD3] at hrel
    have hD0 : 0 < Nat.card D := Nat.card_pos
    have h3 : D.relIndex K = 3 := by
      have := Nat.eq_of_mul_eq_mul_right hD0 (hrel.trans (mul_comm _ _))
      exact this
    rw [Subgroup.relIndex] at h3
    rw [h3, hK, hk, Nat.Prime.pow_minFac Nat.prime_three (by omega)]
  have hSN := hnorm S hDS rfl
  have hQN := hnorm Q.1 hDQ hQcard
  have hidxN : (Subgroup.normalizer (D : Set G)).index ∣ 13 := hidx ▸ Subgroup.index_dvd_of_le hSN
  rcases (Nat.dvd_prime (by norm_num)).mp hidxN with h1 | h13
  · exact ⟨D, Subgroup.normalizer_eq_top_iff.mp (Subgroup.index_eq_one.mp h1), hDS, hD3⟩
  · exfalso
    have hc1 := Subgroup.card_mul_index (Subgroup.normalizer (D : Set G))
    have hc2 := Subgroup.card_mul_index (S : Subgroup G)
    rw [h13] at hc1
    rw [hidx] at hc2
    have hcard : Nat.card (S : Subgroup G) = Nat.card (Subgroup.normalizer (D : Set G)) := by omega
    have hNS := Subgroup.eq_of_le_of_card_ge hSN hcard.ge
    have hQS : (Q.1 : Subgroup G) ≤ S := hNS ▸ hQN
    have heq := Q.1.maximal_isPGroup.eq_of_ge S.isPGroup hQS
    have hQX : Q.1 ∈ univ.erase S := Q.2
    exact (mem_erase.1 hQX).1 (Sylow.ext heq.symm)

/-- The order of a Sylow subgroup, from a factorisation `|G| = p ^ k * m`, `p ∤ m`. -/
lemma sylow_card_of {p : ℕ} [hp : Fact p.Prime] (P : Sylow p G) {k m : ℕ}
    (hN : Nat.card G = p ^ k * m) (hm : ¬ p ∣ m) : Nat.card P = p ^ k := by
  obtain ⟨j, hj⟩ := IsPGroup.iff_card.mp P.isPGroup
  have h1 := Subgroup.card_mul_index (P : Subgroup G)
  have hnd := P.not_dvd_index
  rw [hj, hN] at h1
  have hpos : 0 < p := hp.out.pos
  rcases lt_trichotomy j k with h | h | h
  · exfalso
    apply hnd
    have e : p ^ j * (P : Subgroup G).index = p ^ j * (p ^ (k - j) * m) := by
      rw [h1, ← mul_assoc, ← pow_add, Nat.add_sub_cancel' h.le]
    rw [Nat.eq_of_mul_eq_mul_left (pow_pos hpos j) e]
    exact Dvd.dvd.mul_right (dvd_pow_self p (by omega)) _
  · rw [hj, h]
  · exfalso
    apply hm
    have e : p ^ k * m = p ^ k * (p ^ (j - k) * (P : Subgroup G).index) := by
      rw [← h1, ← mul_assoc, ← pow_add, Nat.add_sub_cancel' h.le]
    rw [Nat.eq_of_mul_eq_mul_left (pow_pos hpos k) e]
    exact Dvd.dvd.mul_right (dvd_pow_self p (by omega)) _

lemma conj_pow_eq (g τ : G) (r : ℕ) (h : g * τ * g⁻¹ = τ ^ r) (m : ℕ) :
    g ^ m * τ * (g ^ m)⁻¹ = τ ^ (r ^ m) := by
  induction m with
  | zero => simp
  | succ m ih =>
    calc g ^ (m + 1) * τ * (g ^ (m + 1))⁻¹ = g * (g ^ m * τ * (g ^ m)⁻¹) * g⁻¹ := by group
      _ = g * τ ^ (r ^ m) * g⁻¹ := by rw [ih]
      _ = (g * τ * g⁻¹) ^ (r ^ m) := (conj_pow).symm
      _ = τ ^ (r ^ (m + 1)) := by rw [h, ← pow_mul, pow_succ, mul_comm]

/-- An element of `3`-power order normalising `⟨τ⟩`, `τ` of order `5`, centralises `τ` (as
`|Aut ℤ₅| = 4`). -/
lemma commute_of_normalizes {g τ : G} (hτ : orderOf τ = 5) (hg : g ^ (3 ^ 4) = 1)
    (h : g * τ * g⁻¹ ∈ Subgroup.zpowers τ) : Commute g τ := by
  obtain ⟨r, hr, hrτ⟩ := mem_image.1 (mem_zpowers_iff_mem_range_orderOf.mp h)
  rw [mem_range, hτ] at hr
  have key := conj_pow_eq g τ r hrτ.symm (3 ^ 4)
  rw [hg, one_mul, inv_one, mul_one] at key
  have hmod := pow_eq_pow_iff_modEq.mp ((pow_one τ).trans key)
  rw [hτ] at hmod
  unfold Nat.ModEq at hmod
  have hr1 : r = 1 := by interval_cases r <;> first | rfl | norm_num at hmod
  rw [hr1, pow_one] at hrτ
  exact (mul_inv_eq_iff_eq_mul.mp hrτ.symm)

/-- A subgroup of order `5 ^ b`, `b ≤ 2`, is commutative. -/
lemma comm_of_card_le_25 (K : Subgroup G) {b : ℕ} (hb : b ≤ 2) (hK : Nat.card K = 5 ^ b) :
    ∀ x ∈ K, ∀ y ∈ K, Commute x y := by
  have : Fact (Nat.Prime 5) := ⟨by norm_num⟩
  intro x hx y hy
  interval_cases b
  · have h1 : ∀ z ∈ K, z = 1 := by
      intro z hz
      have := orderOf_dvd_of_mem K hz
      rw [hK, pow_zero, Nat.dvd_one, orderOf_eq_one_iff] at this
      exact this
    rw [h1 x hx, h1 y hy]
  · haveI : IsCyclic K := isCyclic_of_prime_card (p := 5) (by rw [hK, pow_one])
    obtain ⟨g, hg⟩ := IsCyclic.exists_generator (α := K)
    obtain ⟨i, hi⟩ := Subgroup.mem_zpowers_iff.mp (hg ⟨x, hx⟩)
    obtain ⟨j, hj⟩ := Subgroup.mem_zpowers_iff.mp (hg ⟨y, hy⟩)
    have e1 : x = (g : G) ^ i := by rw [← Subgroup.coe_zpow, hi]
    have e2 : y = (g : G) ^ j := by rw [← Subgroup.coe_zpow, hj]
    rw [e1, e2]
    exact Commute.zpow_zpow_self _ _ _
  · have h := (IsPGroup.isMulCommutative_of_card_eq_prime_sq hK).is_comm.comm
      (⟨x, hx⟩ : K) ⟨y, hy⟩
    exact congrArg Subtype.val h

end group

/-! ## No normal `3`-subgroup when `13 ∣ |G|` -/

variable {P L : Type*} [Fintype P] [Fintype L] {pl : ProjectivePlane P L 26}

lemma conjPerm_pow_eq_one {G : Type*} [Group G] {σ : G} {m : ℕ} (h : σ ^ m = 1) :
    conjPerm G σ ^ m = 1 := by
  rw [← map_pow, h, map_one]

/-- The sum of the numbers of fixed points over the non-trivial elements of a set of elements
fixing `1` or `7` points. -/
lemma sum_fix_eq (V : Finset (Collineation pl)) (hV : ∀ v ∈ V, v.fixedPts.card = 1 ∨
    v.fixedPts.card = 7) :
    ∑ v ∈ V, (univ.filter fun x => v.toP x = x).card =
      V.card + 6 * (V.filter fun v => v.fixedPts.card = 7).card := by
  have e : ∀ v ∈ V, (univ.filter fun x => v.toP x = x).card =
      1 + 6 * (if v.fixedPts.card = 7 then 1 else 0) := by
    intro v hv
    show v.fixedPts.card = _
    rcases hV v hv with h | h <;> simp [h]
  rw [sum_congr rfl e, sum_add_distrib, sum_const, smul_eq_mul, mul_one, ← mul_sum, sum_boole]
  simp

/-- **Case `13 ∣ |G|`.** There is no normal `3`-subgroup `R ≠ 1`: `σ` of order `13` acts on `R`
without non-trivial fixed points (`C_G(σ) = ⟨σ⟩`), so `|R| = 27`; then Burnside's lemma and a
count modulo `13` show that all elements `≠ 1` of `R` are antiflag elements; a central one and its
conjugate under `σ` then force `σ` to fix an antiflag. -/
theorem no_normal_three (hC : Cigic pl) {σ : Collineation pl} (hσ : orderOf σ = 13)
    (R : Subgroup (Collineation pl)) (hRn : R.Normal) (hR1 : Nat.card R ≠ 1)
    (hR81 : Nat.card R ∣ 3 ^ 4) : False := by
  have : Fact (Nat.Prime 13) := ⟨by norm_num⟩
  have : Fact (Nat.Prime 3) := ⟨by norm_num⟩
  have hcent := centralizer_eq_zpowers (p := 13) (by norm_num) (odd_card hC)
    (semiElationCondition hC) hσ
  have hσ13 : σ ^ 13 = 1 := pow_of_orderOf hσ
  have hσ1 : σ ≠ 1 := by rintro rfl; rw [orderOf_one] at hσ; norm_num at hσ
  have hR3 : ∀ r ∈ R, r ^ (3 ^ 4) = 1 := fun r hr =>
    orderOf_dvd_iff_pow_eq_one.mp ((orderOf_dvd_of_mem R hr).trans hR81)
  have hRc : ∀ r ∈ R, σ * r * σ⁻¹ = r → r = 1 := by
    intro r hr hcomm
    have hmem : r ∈ Subgroup.centralizer {σ} := by
      rw [Subgroup.mem_centralizer_singleton_iff]
      exact (mul_inv_eq_iff_eq_mul.mp hcomm).symm
    rw [hcent] at hmem
    have h13 : r ^ 13 = 1 := by
      obtain ⟨i, rfl⟩ := Subgroup.mem_zpowers_iff.mp hmem
      rw [← zpow_natCast, ← zpow_mul, mul_comm, zpow_mul, zpow_natCast, hσ13, one_zpow]
    have hd := Nat.dvd_gcd (orderOf_dvd_of_pow_eq_one h13) (orderOf_dvd_of_pow_eq_one (hR3 r hr))
    rw [show Nat.gcd 13 (3 ^ 4) = 1 by norm_num, Nat.dvd_one, orderOf_eq_one_iff] at hd
    exact hd
  have hfσ : conjPerm _ σ ^ (13 ^ 1) = 1 := by rw [pow_one]; exact conjPerm_pow_eq_one hσ13
  -- `|R| ≡ 1 (mod 13)`, so `|R| = 27`
  have hmod := perm_modEq_on (conjPerm _ σ) 13 1 hfσ (kset R)
    (fun x hx => mem_kset.2 (hRn.conj_mem x (mem_kset.1 hx) σ))
  have hfix1 : ((kset R).filter fun x => conjPerm _ σ x = x) = {1} := by
    ext x
    rw [mem_filter, mem_kset, conjPerm_apply, mem_singleton]
    constructor
    · exact fun h => hRc x h.1 h.2
    · rintro rfl; exact ⟨R.one_mem, by group⟩
  rw [hfix1, card_singleton, card_kset] at hmod
  obtain ⟨j, hj, hjR⟩ := (Nat.dvd_prime_pow Nat.prime_three).mp hR81
  have hR27 : Nat.card R = 3 ^ 3 := by
    rw [hjR] at hmod hR1 ⊢
    unfold Nat.ModEq at hmod
    rcases (show j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3 ∨ j = 4 by omega) with rfl | rfl | rfl | rfl | rfl
    · exact absurd (pow_zero 3) hR1
    · norm_num at hmod
    · norm_num at hmod
    · rfl
    · norm_num at hmod
  -- Burnside's lemma: the number `B` of elements fixing `7` points is `≡ 0 (mod 9)`
  set R1 := (kset R).erase 1 with hR1def
  have hR1card : R1.card = 26 := by
    rw [hR1def, card_erase_of_mem (mem_kset.2 R.one_mem), card_kset, hR27]; norm_num
  have hR1mem : ∀ r ∈ R1, r ∈ R ∧ r ≠ 1 := fun r hr =>
    ⟨mem_kset.1 (mem_of_mem_erase hr), ne_of_mem_erase hr⟩
  have hcases : ∀ r ∈ R1, r.fixedPts.card = 1 ∨ r.fixedPts.card = 7 := fun r hr =>
    three_card hC (hR3 r (hR1mem r hr).1) (hR1mem r hr).2
  have hB := burnside_sub R univ (fun _ _ _ _ => mem_univ _)
  rw [← hR1def, sum_fix_eq R1 hcases, hR1card, hR27, card_univ, pl.card_points] at hB
  set B := (R1.filter fun v => v.fixedPts.card = 7).card with hBdef
  -- `B ≡ 0 (mod 13)`
  have hBmod := perm_modEq_on (conjPerm _ σ) 13 1 hfσ (R1.filter fun v => v.fixedPts.card = 7) (by
    intro x hx
    rw [mem_filter] at hx ⊢
    obtain ⟨hxR, hx1⟩ := hR1mem x hx.1
    refine ⟨mem_erase.2 ⟨?_, mem_kset.2 (hRn.conj_mem x hxR σ)⟩, ?_⟩
    · intro h
      apply hx1
      rw [conjPerm_apply] at h
      calc x = σ⁻¹ * (σ * x * σ⁻¹) * σ := by group
        _ = 1 := by rw [h]; group
    · simp only [conjPerm_apply]
      rw [card_fixedPts_conj]
      exact hx.2)
  have hBfix : ((R1.filter fun v => v.fixedPts.card = 7).filter
      fun x => conjPerm _ σ x = x) = ∅ := by
    rw [filter_eq_empty_iff]
    intro x hx hc
    rw [mem_filter] at hx
    rw [conjPerm_apply] at hc
    exact (hR1mem x hx.1).2 (hRc x (hR1mem x hx.1).1 hc)
  rw [hBfix, card_empty] at hBmod
  have hBle : B ≤ 26 := hR1card ▸ card_filter_le _ _
  unfold Nat.ModEq at hBmod
  have hB0 : B = 0 := by omega
  have hall1 : ∀ r ∈ R1, r.fixedPts.card = 1 := by
    intro r hr
    rcases hcases r hr with h | h
    · exact h
    · exfalso
      have : r ∈ R1.filter fun v => v.fixedPts.card = 7 := mem_filter.2 ⟨hr, h⟩
      have hpos : 0 < B := card_pos.2 ⟨r, this⟩
      omega
  -- a central element `z` of `R` and its conjugate `σ z σ⁻¹`
  obtain ⟨z, hzR, hz, hzc⟩ := exists_central R 3 3 (by norm_num) hR27
  have hz1 : z ≠ 1 := by rintro rfl; rw [orderOf_one] at hz; norm_num at hz
  have hzfix : z.fixedPts.card = 1 := hall1 z (mem_erase.2 ⟨hz1, mem_kset.2 hzR⟩)
  rcases hC.order3 z hz with ⟨c, a, hca, hfP, hfL⟩ | ⟨T, hF⟩
  swap
  · rw [fano_card hF] at hzfix; norm_num at hzfix
  set r := σ * z * σ⁻¹ with hr
  have hrR : r ∈ R := hRn.conj_mem z hzR σ
  have hr3 : r ^ 3 = 1 := by rw [hr, conj_pow, pow_of_orderOf hz]; group
  have hr1 : r ≠ 1 := by
    intro h
    apply hz1
    calc z = σ⁻¹ * (σ * z * σ⁻¹) * σ := by group
      _ = 1 := by rw [← hr, h]; group
  have hr3' : orderOf r = 3 := orderOf_eq_prime hr3 hr1
  have hrfix : r.fixedPts.card = 1 := by rw [hr, card_fixedPts_conj]; exact hzfix
  have hrc : r.toP c = c := comm_fix_pt hfP (hzc r hrR)
  have hra : r.toL a = a := comm_fix_line hfL (hzc r hrR)
  rcases hC.order3 r hr3' with ⟨c', a', -, hfP', hfL'⟩ | ⟨T', hF'⟩
  swap
  · rw [fano_card hF'] at hrfix; norm_num at hrfix
  have hzc0 : z.toP c = c := (fixed_iff hfP c).mpr rfl
  have hza0 : z.toL a = a := (fixedL_iff hfL a).mpr rfl
  have h1 : r.toP (σ.toP c) = σ.toP c := by simp [hr, hzc0]
  have h2 : r.toL (σ.toL a) = σ.toL a := by simp [hr, hza0]
  have hσc : σ.toP c = c :=
    ((fixed_iff hfP' _).mp h1).trans ((fixed_iff hfP' c).mp hrc).symm
  have hσa : σ.toL a = a :=
    ((fixedL_iff hfL' _).mp h2).trans ((fixedL_iff hfL' a).mp hra).symm
  obtain ⟨c0, a0, hca0, hfP0, hfL0⟩ := semiElationCondition hC σ hσ13 hσ1
  have e1 := (fixed_iff hfP0 c).mp hσc
  have e2 := (fixedL_iff hfL0 a).mp hσa
  rw [e1, e2] at hca
  exact hca hca0

/-! ## The case `3 · 5 ∣ |G|`, `13 ∤ |G|` -/

/-- An element `≠ 1` of order dividing `3⁴` commuting with an element of order `5` fixes one
point. -/
lemma card_fixedPts_of_commute (hC : Cigic pl) {g τ : Collineation pl} (hτ : orderOf τ = 5)
    (hg : g ^ (3 ^ 4) = 1) (hg1 : g ≠ 1) (hc : Commute g τ) : g.fixedPts.card = 1 := by
  have hρ := orderOf_pow_div_prime Nat.prime_three hg hg1
  rcases hC.order3 _ hρ with ⟨c, a, -, hfP, -⟩ | hF
  · have h1 := card_le_card (fixedPts_subset_pow g (orderOf g / 3))
    rw [hfP, card_singleton] at h1
    rcases three_card hC hg hg1 with h | h <;> omega
  · exact (theorem_3_1_1_five hC hF hτ (hc.symm.pow_right _)).elim

/-- **No normal complement of order `81`** to a Sylow `5`-subgroup: if `K ⊴ G`, `|K| = 81`, and
`τ` has order `5`, then counting the elements of `K` with `7` fixed points (Burnside's lemma,
modulo `5` under conjugation by `τ`, and modulo `2` under inversion) gives a contradiction. -/
theorem no_normal_81 (hC : Cigic pl) (K : Subgroup (Collineation pl)) (hKn : K.Normal)
    (hK : Nat.card K = 81) {τ : Collineation pl} (hτ : orderOf τ = 5) : False := by
  have : Fact (Nat.Prime 5) := ⟨by norm_num⟩
  have : Fact (Nat.Prime 3) := ⟨by norm_num⟩
  have hK3 : ∀ k ∈ K, k ^ (3 ^ 4) = 1 := fun k hk =>
    orderOf_dvd_iff_pow_eq_one.mp ((orderOf_dvd_of_mem K hk).trans (by rw [hK]; norm_num))
  set K1 := (kset K).erase 1 with hK1def
  have hK1card : K1.card = 80 := by
    rw [hK1def, card_erase_of_mem (mem_kset.2 K.one_mem), card_kset, hK]
  have hK1mem : ∀ k ∈ K1, k ∈ K ∧ k ≠ 1 := fun k hk =>
    ⟨mem_kset.1 (mem_of_mem_erase hk), ne_of_mem_erase hk⟩
  have hcases : ∀ k ∈ K1, k.fixedPts.card = 1 ∨ k.fixedPts.card = 7 := fun k hk =>
    three_card hC (hK3 k (hK1mem k hk).1) (hK1mem k hk).2
  have hB := burnside_sub K univ (fun _ _ _ _ => mem_univ _)
  rw [← hK1def, sum_fix_eq K1 hcases, hK1card, hK, card_univ, pl.card_points] at hB
  set B := (K1.filter fun v => v.fixedPts.card = 7).card with hBdef
  have hBle : B ≤ 80 := hK1card ▸ card_filter_le _ _
  -- the centraliser of `τ` in `K`
  have hfτ : conjPerm _ τ ^ (5 ^ 1) = 1 := by rw [pow_one]; exact conjPerm_pow_eq_one (pow_of_orderOf hτ)
  have hmod := perm_modEq_on (conjPerm _ τ) 5 1 hfτ (kset K)
    (fun x hx => mem_kset.2 (hKn.conj_mem x (mem_kset.1 hx) τ))
  have hCK : ((kset K).filter fun x => conjPerm _ τ x = x) =
      kset (K ⊓ Subgroup.centralizer {τ}) := by
    ext x
    rw [mem_filter, mem_kset, mem_kset, conjPerm_apply, Subgroup.mem_inf,
      Subgroup.mem_centralizer_singleton_iff]
    constructor
    · rintro ⟨hx, h⟩; exact ⟨hx, (mul_inv_eq_iff_eq_mul.mp h).symm⟩
    · rintro ⟨hx, h⟩; exact ⟨hx, mul_inv_eq_iff_eq_mul.mpr h.symm⟩
  rw [hCK, card_kset, card_kset, hK] at hmod
  have hd : Nat.card (K ⊓ Subgroup.centralizer {τ} : Subgroup (Collineation pl)) ∣ 3 ^ 4 :=
    (show (81 : ℕ) = 3 ^ 4 by norm_num) ▸ hK ▸ Subgroup.card_dvd_of_le inf_le_left
  obtain ⟨j, hj, hjd⟩ := (Nat.dvd_prime_pow Nat.prime_three).mp hd
  rw [hjd] at hmod
  unfold Nat.ModEq at hmod
  have hj04 : j = 0 ∨ j = 4 := by interval_cases j <;> simp_all
  rcases hj04 with rfl | rfl
  · -- `C_K(τ) = 1`: `B ≡ 0 (mod 10)`
    have hc1 : ∀ x ∈ K, τ * x * τ⁻¹ = x → x = 1 := by
      intro x hx h
      have hmem : x ∈ kset (K ⊓ Subgroup.centralizer {τ}) := by
        rw [← hCK, mem_filter, conjPerm_apply]; exact ⟨mem_kset.2 hx, h⟩
      have hle := card_le_one.mp (show (kset (K ⊓ Subgroup.centralizer {τ})).card ≤ 1 by
        rw [card_kset, hjd]; norm_num)
      exact hle x hmem 1 (mem_kset.2 (Subgroup.one_mem _))
    have hBmod := perm_modEq_on (conjPerm _ τ) 5 1 hfτ (K1.filter fun v => v.fixedPts.card = 7) (by
      intro x hx
      rw [mem_filter] at hx ⊢
      obtain ⟨hxK, hx1⟩ := hK1mem x hx.1
      refine ⟨mem_erase.2 ⟨?_, mem_kset.2 (hKn.conj_mem x hxK τ)⟩, ?_⟩
      · intro h
        apply hx1
        rw [conjPerm_apply] at h
        calc x = τ⁻¹ * (τ * x * τ⁻¹) * τ := by group
          _ = 1 := by rw [h]; group
      · rw [conjPerm_apply, card_fixedPts_conj]
        exact hx.2)
    have hBfix : ((K1.filter fun v => v.fixedPts.card = 7).filter
        fun x => conjPerm _ τ x = x) = ∅ := by
      rw [filter_eq_empty_iff]
      intro x hx hc
      rw [mem_filter] at hx
      rw [conjPerm_apply] at hc
      exact (hK1mem x hx.1).2 (hc1 x (hK1mem x hx.1).1 hc)
    rw [hBfix, card_empty] at hBmod
    unfold Nat.ModEq at hBmod
    have hBeven : Even B := by
      refine even_card_of_invol (fun k _ => k⁻¹) ?_ ?_ (fun k _ => inv_inv k)
      · intro k hk hinv
        rw [mem_filter] at hk
        obtain ⟨hkK, hk1⟩ := hK1mem k hk.1
        have h2 : k ^ 2 = 1 := by rw [pow_two]; nth_rewrite 1 [← hinv]; exact inv_mul_cancel k
        have hdd := Nat.dvd_gcd (orderOf_dvd_of_pow_eq_one h2) (orderOf_dvd_of_pow_eq_one (hK3 k hkK))
        rw [show Nat.gcd 2 (3 ^ 4) = 1 by norm_num, Nat.dvd_one, orderOf_eq_one_iff] at hdd
        exact hk1 hdd
      · intro k hk
        rw [mem_filter] at hk ⊢
        obtain ⟨hkK, hk1⟩ := hK1mem k hk.1
        exact ⟨mem_erase.2 ⟨inv_ne_one.mpr hk1, mem_kset.2 (K.inv_mem hkK)⟩,
          by rw [fixedPts_inv]; exact hk.2⟩
    obtain ⟨t, ht⟩ := hBeven
    omega
  · -- `C_K(τ) = K`: all elements of `K` fix one point
    have hall : ∀ x ∈ K, Commute x τ := by
      intro x hx
      have hsub : kset (K ⊓ Subgroup.centralizer {τ}) = kset K := by
        apply eq_of_subset_of_card_le
        · intro y hy
          exact mem_kset.2 (Subgroup.mem_inf.1 (mem_kset.1 hy)).1
        · rw [card_kset, card_kset, hjd, hK]; norm_num
      have : x ∈ kset (K ⊓ Subgroup.centralizer {τ}) := by rw [hsub]; exact mem_kset.2 hx
      have h2 := (Subgroup.mem_inf.1 (mem_kset.1 this)).2
      rw [Subgroup.mem_centralizer_singleton_iff] at h2
      exact h2
    have hB0 : B = 0 := by
      rw [hBdef, card_eq_zero, filter_eq_empty_iff]
      intro k hk h7
      obtain ⟨hkK, hk1⟩ := hK1mem k hk
      rw [card_fixedPts_of_commute hC hτ (hK3 k hkK) hk1 (hall k hkK)] at h7
      norm_num at h7
    omega

lemma pow81_of_dvd {g : Collineation pl} {a : ℕ} (ha : a ≤ 4) {H : Subgroup (Collineation pl)}
    (hH : Nat.card H = 3 ^ a) (hg : g ∈ H) : g ^ (3 ^ 4) = 1 :=
  orderOf_dvd_iff_pow_eq_one.mp ((orderOf_dvd_of_mem H hg).trans
    (hH ▸ pow_dvd_pow 3 ha))

/-- **Case `|G| = 3ᵃ · 5`, `a ≥ 1`, normal Sylow `5`-subgroup.** Then `|G| = 15` and `G` is
cyclic: every element of `3`-power order centralises the Sylow `5`-subgroup `⟨τ⟩`, so the elements
of order `3` are antiflag elements with the centre and axis of `τ`, `k(τ) = 12`, and a Sylow
`3`-subgroup acts semi-regularly on the `12` fixed points of `τ` on its axis. -/
theorem case_15 (hC : Cigic pl) {a : ℕ} (ha1 : 1 ≤ a) (ha4 : a ≤ 4)
    (hN : Nat.card (Collineation pl) = 3 ^ a * 5) (P5 : Subgroup (Collineation pl))
    (hP5n : P5.Normal) (hP5 : Nat.card P5 = 5) :
    Nat.card (Collineation pl) = 15 ∧ IsCyclic (Collineation pl) := by
  have : Fact (Nat.Prime 5) := ⟨by norm_num⟩
  have : Fact (Nat.Prime 3) := ⟨by norm_num⟩
  obtain ⟨τ', hτ'⟩ := exists_prime_orderOf_dvd_card' (G := P5) 5 (by rw [hP5])
  set τ : Collineation pl := τ'.1 with hτdef
  have hτ : orderOf τ = 5 := by rw [hτdef, ← hτ']; exact Subgroup.orderOf_coe τ'
  have hP5z : P5 = Subgroup.zpowers τ :=
    (Subgroup.eq_of_le_of_card_ge (Subgroup.zpowers_le.2 τ'.2)
      (by rw [Nat.card_zpowers, hτ, hP5])).symm
  have hcomm : ∀ g : Collineation pl, g ^ (3 ^ 4) = 1 → Commute g τ := by
    intro g hg
    apply commute_of_normalizes hτ hg
    rw [← hP5z]
    exact hP5n.conj_mem τ (hP5z ▸ Subgroup.mem_zpowers τ) g
  -- an element of order `3`
  obtain ⟨ρ, hρ⟩ := exists_prime_orderOf_dvd_card' 3
    (show 3 ∣ Nat.card (Collineation pl) by
      rw [hN]; exact Dvd.dvd.mul_right (dvd_pow_self 3 (by omega)) _)
  have hρ81 : ρ ^ (3 ^ 4) = 1 := by
    rw [show 3 ^ 4 = 3 * 27 by norm_num, pow_mul, pow_of_orderOf hρ, one_pow]
  obtain ⟨c, l, k, hk, hτh⟩ := hC.order5 τ hτ
  have hanti : ∀ g : Collineation pl, orderOf g = 3 → Commute g τ →
      ∃ c' l', g.fixedPts = {c'} ∧ g.fixedLines = {l'} ∧ k = 12 ∧ c = c' ∧ l = l' := by
    intro g hg hgc
    rcases hC.order3 g hg with ⟨c', l', -, hfP, hfL⟩ | hF
    · obtain ⟨h12, e1, e2⟩ := theorem_3_1_4 (pow_of_orderOf hg) hfP hfL hk hτh hgc
      exact ⟨c', l', hfP, hfL, h12, e1, e2⟩
    · exact (theorem_3_1_1_five hC hF hτ hgc.symm).elim
  obtain ⟨-, -, -, -, hk12, -, -⟩ := hanti ρ hρ (hcomm ρ hρ81)
  -- a subgroup of order `3 ^ a`
  obtain ⟨H, hH⟩ := Sylow.exists_subgroup_card_pow_prime 3
    (show 3 ^ a ∣ Nat.card (Collineation pl) by rw [hN]; exact Dvd.intro 5 rfl)
  set A := τ.fixedPts.filter fun x => pl.inc x l with hA
  have hAcard : A.card = 12 := by rw [hA, hτh.2.2.2, hk12]
  have hHA : ∀ (h : H) x, x ∈ A → actP H h x ∈ A := by
    intro h x hx
    rw [hA, mem_filter] at hx ⊢
    have hc := hcomm h (pow81_of_dvd ha4 hH h.2)
    have hmaps : ∀ x ∈ τ.fixedPts, (h : Collineation pl).toP x ∈ τ.fixedPts :=
      fun x hx => maps_fixedPts hc hx
    exact ⟨hmaps x hx.1, (inc_fixed_line (hτh.fixes (by omega) _ hmaps).1 x).2 hx.2⟩
  have hfree : ∀ h : H, h ≠ 1 → ∀ x ∈ A, actP H h x ≠ x := by
    rintro ⟨h, hh⟩ h1 x hx hfix
    have h1' : h ≠ 1 := fun e => h1 (Subtype.ext e)
    simp only [actP_apply] at hfix
    have h81 := pow81_of_dvd ha4 hH hh
    have hg3 := orderOf_pow_div_prime Nat.prime_three h81 h1'
    obtain ⟨c', l', hfP, -, -, hcc, -⟩ := hanti _ hg3 ((hcomm h h81).pow_left _)
    have hx' : (h ^ (orderOf h / 3)).toP x = x := by
      rw [pow_toP]; exact Equiv.Perm.pow_apply_eq_self_of_apply_eq_self hfix _
    rw [(fixed_iff hfP x).mp hx', ← hcc] at hx
    rw [hA, mem_filter] at hx
    exact hτh.1 hx.2
  have hd := card_dvd_of_free (actP H) A hHA hfree
  rw [← Nat.card_eq_fintype_card, hH, hAcard] at hd
  have ha : a = 1 := by
    interval_cases a <;> first | rfl | (norm_num at hd)
  subst ha
  refine ⟨by rw [hN]; norm_num, ?_⟩
  have hord : orderOf (τ * ρ) = 15 := by
    rw [(hcomm ρ hρ81).symm.orderOf_mul_eq_mul_orderOf_of_coprime (by rw [hτ, hρ]; norm_num),
      hτ, hρ]
  exact isCyclic_of_orderOf_eq_card (τ * ρ) (by rw [hord, hN]; norm_num)

/-- **Case `|G| = 3ᵃ · 25`, `a ≥ 1`, normal Sylow `5`-subgroup `M`.** Then `|G| = 75` and `G` is
non-abelian: no element of order `3` centralises an element of order `5` of `M` (those have
`k = 2`), so a subgroup of order `3ᵃ` acts semi-regularly on `M ∖ {1}`. -/
theorem case_75 (hC : Cigic pl) {a : ℕ} (ha1 : 1 ≤ a) (ha4 : a ≤ 4)
    (hN : Nat.card (Collineation pl) = 3 ^ a * 25) (M : Subgroup (Collineation pl))
    (hMn : M.Normal) (hM : Nat.card M = 25) :
    Nat.card (Collineation pl) = 75 ∧ ¬ ∀ x y : Collineation pl, Commute x y := by
  have : Fact (Nat.Prime 5) := ⟨by norm_num⟩
  have : Fact (Nat.Prime 3) := ⟨by norm_num⟩
  have hnc : ∀ ρ x : Collineation pl, orderOf ρ = 3 → x ∈ M → orderOf x = 5 →
      ¬ Commute ρ x := by
    intro ρ x hρ hxM hx hc
    have h3 := card_fixedPts_of_mem_25 hC hM hxM hx
    obtain ⟨c, l, k, hk, hxh⟩ := hC.order5 x hx
    rcases hC.order3 ρ hρ with ⟨c', l', -, hfP, hfL⟩ | hF
    · obtain ⟨h12, -, -⟩ := theorem_3_1_4 (pow_of_orderOf hρ) hfP hfL hk hxh hc
      rw [hxh.card, h12] at h3
      norm_num at h3
    · exact theorem_3_1_1_five hC hF hx hc.symm
  obtain ⟨H, hH⟩ := Sylow.exists_subgroup_card_pow_prime 3
    (show 3 ^ a ∣ Nat.card (Collineation pl) by rw [hN]; exact Dvd.intro 25 rfl)
  set M1 := (kset M).erase 1 with hM1
  have hM1card : M1.card = 24 := by
    rw [hM1, card_erase_of_mem (mem_kset.2 M.one_mem), card_kset, hM]
  set φ := (conjPerm (Collineation pl)).comp H.subtype with hφ
  have hinv : ∀ (h : H) x, x ∈ M1 → φ h x ∈ M1 := by
    intro h x hx
    rw [hM1, mem_erase, mem_kset] at hx ⊢
    simp only [hφ, MonoidHom.coe_comp, Function.comp_apply, Subgroup.coe_subtype,
      conjPerm_apply]
    refine ⟨fun e => hx.1 ?_, hMn.conj_mem x hx.2 h⟩
    calc x = (h : Collineation pl)⁻¹ * (h * x * (h : Collineation pl)⁻¹) * h := by group
      _ = 1 := by rw [e]; group
  have hfree : ∀ h : H, h ≠ 1 → ∀ x ∈ M1, φ h x ≠ x := by
    rintro ⟨h, hh⟩ h1 x hx hfix
    have h1' : h ≠ 1 := fun e => h1 (Subtype.ext e)
    simp only [hφ, MonoidHom.coe_comp, Function.comp_apply, Subgroup.coe_subtype,
      conjPerm_apply] at hfix
    rw [hM1, mem_erase, mem_kset] at hx
    have hc : Commute h x := mul_inv_eq_iff_eq_mul.mp hfix
    have h81 := pow81_of_dvd ha4 hH hh
    have hx25 : x ^ (5 ^ 2) = 1 :=
      orderOf_dvd_iff_pow_eq_one.mp ((orderOf_dvd_of_mem M hx.2).trans (by rw [hM]; norm_num))
    exact hnc _ _ (orderOf_pow_div_prime Nat.prime_three h81 h1')
      (M.pow_mem hx.2 _) (orderOf_pow_div_prime Nat.prime_five hx25 hx.1)
      ((hc.pow_left _).pow_right _)
  have hd := card_dvd_of_free φ M1 hinv hfree
  rw [← Nat.card_eq_fintype_card, hH, hM1card] at hd
  have ha : a = 1 := by
    interval_cases a <;> first | rfl | (norm_num at hd)
  subst ha
  refine ⟨by rw [hN]; norm_num, fun hall => ?_⟩
  obtain ⟨ρ, hρ⟩ := exists_prime_orderOf_dvd_card' 3
    (show 3 ∣ Nat.card (Collineation pl) by rw [hN]; norm_num)
  obtain ⟨τ', hτ'⟩ := exists_prime_orderOf_dvd_card' (G := M) 5 (by rw [hM]; norm_num)
  exact hnc ρ τ' hρ τ'.2 (by rw [Subgroup.orderOf_coe, hτ']) (hall _ _)

/-! ## The case `13 ∣ |G|` -/

/-- **Case `|G| = 3ᵉ · 13`, `e ∈ {3, 4}`**: impossible. A normal `3`-subgroup `≠ 1` exists (the
Sylow `3`-subgroup if it is normal, otherwise by `exists_normal_of_card_sylow`), contradicting
`no_normal_three`. -/
theorem no_351_1053 (hC : Cigic pl) {e : ℕ} (he : e = 3 ∨ e = 4)
    (hN : Nat.card (Collineation pl) = 3 ^ e * 13) : False := by
  have : Fact (Nat.Prime 13) := ⟨by norm_num⟩
  have : Fact (Nat.Prime 3) := ⟨by norm_num⟩
  obtain ⟨σ, hσ⟩ := exists_prime_orderOf_dvd_card' 13
    (show 13 ∣ Nat.card (Collineation pl) by rw [hN]; exact Dvd.intro_left _ rfl)
  obtain ⟨S⟩ : Nonempty (Sylow 3 (Collineation pl)) := inferInstance
  have hS : Nat.card S = 3 ^ e := sylow_card_of S hN (by norm_num)
  have hidx : (S : Subgroup (Collineation pl)).index = 13 := by
    have h1 := Subgroup.card_mul_index (S : Subgroup (Collineation pl))
    rw [hS, hN] at h1
    exact Nat.eq_of_mul_eq_mul_left (pow_pos (by norm_num) e) h1
  have hn3 : Nat.card (Sylow 3 (Collineation pl)) ∣ 13 := hidx ▸ Sylow.card_dvd_index S
  have he4 : 3 ^ e ∣ 3 ^ 4 := pow_dvd_pow 3 (by omega)
  have he1 : 3 ^ e ≠ 1 := by rcases he with rfl | rfl <;> norm_num
  rcases (Nat.dvd_prime (by norm_num)).mp hn3 with h1 | h13
  · haveI : Subsingleton (Sylow 3 (Collineation pl)) := (Nat.card_eq_one_iff_unique.mp h1).1
    exact no_normal_three hC hσ S (Sylow.normal_of_subsingleton S) (by rw [hS]; exact he1)
      (by rw [hS]; exact he4)
  · obtain ⟨D, hDn, -, hD3⟩ := exists_normal_of_card_sylow S h13 hidx
      (by rw [hS]; rcases he with rfl | rfl <;> norm_num)
    rw [hS] at hD3
    refine no_normal_three hC hσ D hDn ?_ ?_
    · rcases he with rfl | rfl <;> omega
    · rcases he with rfl | rfl
      · rw [show Nat.card D = 9 by omega]; norm_num
      · rw [show Nat.card D = 27 by omega]; norm_num

/-- **Case `13 ∣ |G|`.** `|G| = 13`, or `|G| = 39` and `G` is non-abelian. -/
theorem case_13 (hC : Cigic pl) {a b : ℕ} (ha : a ≤ 4) (hb : b ≤ 2)
    (hN : Nat.card (Collineation pl) = 3 ^ a * 5 ^ b * 13) :
    Nat.card (Collineation pl) = 13 ∨
      (Nat.card (Collineation pl) = 39 ∧ ¬ ∀ x y : Collineation pl, Commute x y) := by
  have : Fact (Nat.Prime 13) := ⟨by norm_num⟩
  have hOdd := odd_card hC
  have hSE := semiElationCondition hC
  obtain ⟨P⟩ : Nonempty (Sylow 13 (Collineation pl)) := inferInstance
  have h13 : ¬ 13 ∣ 3 ^ a * 5 ^ b := by
    intro h
    rcases (Nat.Prime.dvd_mul (by norm_num)).mp h with h | h
    · have := Nat.Prime.dvd_of_dvd_pow (by norm_num : Nat.Prime 13) h; norm_num at this
    · have := Nat.Prime.dvd_of_dvd_pow (by norm_num : Nat.Prime 13) h; norm_num at this
  have hP : Nat.card P = 13 := by
    have := sylow_card_of P (k := 1) (m := 3 ^ a * 5 ^ b) (by rw [hN]; ring) h13
    rwa [pow_one] at this
  obtain ⟨σ', hσ'⟩ := exists_prime_orderOf_dvd_card' (G := P) 13 (by rw [hP])
  set σ : Collineation pl := σ'.1 with hσdef
  have hσ : orderOf σ = 13 := (Subgroup.orderOf_coe σ').trans hσ'
  have hPz : (P : Subgroup (Collineation pl)) = Subgroup.zpowers σ :=
    (Subgroup.eq_of_le_of_card_ge (Subgroup.zpowers_le.2 σ'.2)
      (by rw [Nat.card_zpowers, hσ, hP])).symm
  have hn13 := Sylow.card_eq_index_normalizer P
  have hmod := card_sylow_modEq_one 13 (Collineation pl)
  rw [hn13] at hmod
  have hPset : (P : Set (Collineation pl)) =
      (Subgroup.zpowers σ : Set (Collineation pl)) := by rw [← hPz]; rfl
  have hnorm := card_normalizer_dvd (p := 13) (by norm_num) (by norm_num) hOdd hSE hσ
  have hdiv : 13 ∣ Nat.card (Subgroup.normalizer (Subgroup.zpowers σ : Set (Collineation pl))) := by
    have := Subgroup.card_dvd_of_le (Subgroup.le_normalizer (H := Subgroup.zpowers σ))
    rwa [Nat.card_zpowers, hσ] at this
  have hcm := Subgroup.index_mul_card
    (Subgroup.normalizer (Subgroup.zpowers σ : Set (Collineation pl)))
  have hidx : (Subgroup.normalizer (P : Set (Collineation pl))).index =
      (Subgroup.normalizer (Subgroup.zpowers σ : Set (Collineation pl))).index := by rw [hPset]
  rw [hidx] at hmod
  set m := Nat.card (Subgroup.normalizer (Subgroup.zpowers σ : Set (Collineation pl)))
  set i := (Subgroup.normalizer (Subgroup.zpowers σ : Set (Collineation pl))).index
  have hm : m = 13 ∨ m = 39 := by
    have hm39 : m ∣ 39 := by simpa using hnorm
    have hle := Nat.le_of_dvd (by norm_num) hm39
    obtain ⟨t, ht⟩ := hdiv
    interval_cases m <;> omega
  unfold Nat.ModEq at hmod
  rw [hN] at hcm
  have hcases : Nat.card (Collineation pl) = 13 ∨ Nat.card (Collineation pl) = 39 ∨
      Nat.card (Collineation pl) = 351 ∨ Nat.card (Collineation pl) = 1053 := by
    rw [hN]
    rcases hm with hm | hm <;> rw [hm] at hcm <;>
      interval_cases a <;> interval_cases b <;> norm_num at hcm ⊢ <;> omega
  rcases hcases with h | h | h | h
  · exact Or.inl h
  · refine Or.inr ⟨h, fun hall => ?_⟩
    have htop : Subgroup.centralizer {σ} = ⊤ := by
      ext x
      simp only [Subgroup.mem_centralizer_singleton_iff, Subgroup.mem_top, iff_true]
      exact (hall x σ).eq
    rw [centralizer_eq_zpowers (p := 13) (by norm_num) hOdd hSE hσ] at htop
    have := congrArg (fun H : Subgroup (Collineation pl) => Nat.card H) htop
    simp only [Nat.card_zpowers, hσ, Subgroup.card_top, h] at this
    norm_num at this
  · exact (no_351_1053 hC (e := 3) (Or.inl rfl) (by rw [h]; norm_num)).elim
  · exact (no_351_1053 hC (e := 4) (Or.inr rfl) (by rw [h]; norm_num)).elim

/-! ## The case `3 · 5 ∣ |G|`, assembled -/

/-- **Case `|G| = 3ᵃ 5ᵇ`, `a, b ≥ 1`.** The number of Sylow `5`-subgroups is `1` or `81`. If it is
`81`, the Sylow `5`-subgroup is self-normalising and abelian, so it has a normal complement of
order `81` (Burnside), excluded by `no_normal_81`. If it is `1`, `case_15` or `case_75` applies. -/
theorem case_35 (hC : Cigic pl) {a b : ℕ} (ha1 : 1 ≤ a) (ha4 : a ≤ 4) (hb1 : 1 ≤ b) (hb2 : b ≤ 2)
    (hN : Nat.card (Collineation pl) = 3 ^ a * 5 ^ b) :
    (Nat.card (Collineation pl) = 15 ∧ IsCyclic (Collineation pl)) ∨
      (Nat.card (Collineation pl) = 75 ∧ ¬ ∀ x y : Collineation pl, Commute x y) := by
  have : Fact (Nat.Prime 5) := ⟨by norm_num⟩
  obtain ⟨P5⟩ : Nonempty (Sylow 5 (Collineation pl)) := inferInstance
  have hP5 : Nat.card P5 = 5 ^ b := sylow_card_of P5 (m := 3 ^ a) (by rw [hN]; ring) (by
    intro h
    have := Nat.Prime.dvd_of_dvd_pow (by norm_num : Nat.Prime 5) h
    norm_num at this)
  have hidx : (P5 : Subgroup (Collineation pl)).index = 3 ^ a := by
    have h1 := Subgroup.card_mul_index (P5 : Subgroup (Collineation pl))
    rw [hP5, hN, mul_comm (3 ^ a)] at h1
    exact Nat.eq_of_mul_eq_mul_left (pow_pos (by norm_num) b) h1
  have hn5 : Nat.card (Sylow 5 (Collineation pl)) ∣ 3 ^ a := hidx ▸ Sylow.card_dvd_index P5
  have hmod := card_sylow_modEq_one 5 (Collineation pl)
  obtain ⟨i, hi, hin⟩ := (Nat.dvd_prime_pow Nat.prime_three).mp hn5
  rw [hin] at hmod
  unfold Nat.ModEq at hmod
  have hi04 : i = 0 ∨ i = 4 := by
    interval_cases a <;> interval_cases i <;> simp_all
  rcases hi04 with rfl | rfl
  · -- a normal Sylow `5`-subgroup
    haveI : Subsingleton (Sylow 5 (Collineation pl)) :=
      (Nat.card_eq_one_iff_unique.mp (by rw [hin, pow_zero])).1
    have hP5n := Sylow.normal_of_subsingleton P5
    interval_cases b
    · exact Or.inl (case_15 hC ha1 ha4 (by rw [hN, pow_one]) _ hP5n (by rw [hP5, pow_one]))
    · exact Or.inr (case_75 hC ha1 ha4 (by rw [hN]; norm_num) _ hP5n (by rw [hP5]; norm_num))
  · -- `81` Sylow `5`-subgroups: a normal complement of order `81`
    exfalso
    have ha : a = 4 := by
      have : 3 ^ 4 ≤ 3 ^ a := Nat.pow_le_pow_right (by norm_num) hi
      have h4 : a ≥ 4 := by
        by_contra h
        have : 3 ^ a ≤ 3 ^ 3 := Nat.pow_le_pow_right (by norm_num) (by omega)
        omega
      omega
    subst ha
    have hNP : Subgroup.normalizer (P5 : Set (Collineation pl)) = P5 := by
      have hn := Sylow.card_eq_index_normalizer P5
      rw [hin] at hn
      have hc1 := Subgroup.card_mul_index (Subgroup.normalizer (P5 : Set (Collineation pl)))
      have hc2 := Subgroup.card_mul_index (P5 : Subgroup (Collineation pl))
      rw [← hn] at hc1
      rw [hidx] at hc2
      exact (Subgroup.eq_of_le_of_card_ge Subgroup.le_normalizer (by
        have : Nat.card (Subgroup.normalizer (P5 : Set (Collineation pl))) =
            Nat.card (P5 : Subgroup (Collineation pl)) := by
          have h81 : (0 : ℕ) < 3 ^ 4 := by norm_num
          exact Nat.eq_of_mul_eq_mul_right h81 (hc1.trans hc2.symm)
        exact this.le)).symm
    have hPc : Subgroup.normalizer (P5 : Set (Collineation pl)) ≤
        Subgroup.centralizer (P5 : Set (Collineation pl)) := by
      rw [hNP]
      intro x hx
      rw [Subgroup.mem_centralizer_iff]
      intro y hy
      exact (comm_of_card_le_25 (P5 : Subgroup (Collineation pl)) hb2 hP5 y hy x hx).eq
    have hcomp := MonoidHom.ker_transferSylow_isComplement' P5 hPc
    have hcard := hcomp.card_mul_card
    rw [hP5, hN] at hcard
    have hK : Nat.card (MonoidHom.transferSylow P5 hPc).ker = 81 := by
      have := Nat.eq_of_mul_eq_mul_right (pow_pos (by norm_num : 0 < 5) b) hcard
      rw [this]; norm_num
    obtain ⟨τ', hτ'⟩ := exists_prime_orderOf_dvd_card' (G := (P5 : Subgroup (Collineation pl))) 5
      (by rw [hP5]; exact dvd_pow_self 5 (by omega))
    exact no_normal_81 hC _ (MonoidHom.normal_ker _) hK ((Subgroup.orderOf_coe τ').trans hτ')

/-! ## Theorem 1.4 -/

lemma not_sq13_dvd (hC : Cigic pl) : ¬ 13 ^ 2 ∣ Nat.card (Collineation pl) := by
  intro h
  have : Fact (Nat.Prime 13) := ⟨by norm_num⟩
  obtain ⟨σ, hσ⟩ := exists_prime_orderOf_dvd_card' 13 ((dvd_pow_self 13 (by norm_num)).trans h)
  exact not_sq_dvd_card (p := 13) (by norm_num) (odd_card hC) (semiElationCondition hC) hσ h

/-- `|G| = 3ᵃ 5ᵇ 13ᶜ` with `a ≤ 4`, `b ≤ 2`, `c ≤ 1` (Corollary 1.3 and Theorems 3.2, 3.3 (3),
3.4 (3)). -/
theorem card_form (hC : Cigic pl) : ∃ a b c : ℕ, a ≤ 4 ∧ b ≤ 2 ∧ c ≤ 1 ∧
    Nat.card (Collineation pl) = 3 ^ a * 5 ^ b * 13 ^ c := by
  set N := Nat.card (Collineation pl) with hNdef
  have hN0 : N ≠ 0 := Nat.card_pos.ne'
  obtain ⟨a, m1, h3, hN1⟩ := Nat.exists_eq_pow_mul_and_not_dvd hN0 3 (by norm_num)
  have hm1 : m1 ≠ 0 := by rintro rfl; rw [mul_zero] at hN1; exact hN0 hN1
  obtain ⟨b, m2, h5, hm12⟩ := Nat.exists_eq_pow_mul_and_not_dvd hm1 5 (by norm_num)
  have hm2 : m2 ≠ 0 := by rintro rfl; rw [mul_zero] at hm12; exact hm1 hm12
  obtain ⟨c, m3, h13, hm23⟩ := Nat.exists_eq_pow_mul_and_not_dvd hm2 13 (by norm_num)
  have hNe : N = 3 ^ a * 5 ^ b * 13 ^ c * m3 := by rw [hN1, hm12, hm23]; ring
  have hm3 : m3 = 1 := by
    rw [Nat.eq_one_iff_not_exists_prime_dvd]
    intro q hq hqd
    have hqN : q ∣ N := by rw [hNe]; exact Dvd.dvd.mul_left hqd _
    rcases corollary_1_3 hC q hq hqN with rfl | rfl | rfl
    · exact h3 (by rw [hm12, hm23]; exact Dvd.dvd.mul_left (Dvd.dvd.mul_left hqd _) _)
    · exact h5 (by rw [hm23]; exact Dvd.dvd.mul_left hqd _)
    · exact h13 hqd
  rw [hm3, mul_one] at hNe
  refine ⟨a, b, c, ?_, ?_, ?_, hNe⟩
  · by_contra h
    exact theorem_3_4_3 hC (by
      rw [← hNdef, hNe]
      exact Dvd.dvd.mul_right (Dvd.dvd.mul_right (pow_dvd_pow 3 (by omega)) _) _)
  · by_contra h
    exact theorem_3_3_3 hC (by
      rw [← hNdef, hNe]
      exact Dvd.dvd.mul_right (Dvd.dvd.mul_left (pow_dvd_pow 5 (by omega)) _) _)
  · by_contra h
    exact not_sq13_dvd hC (by
      rw [← hNdef, hNe]
      exact Dvd.dvd.mul_left (pow_dvd_pow 13 (by omega)) _)

/-- **Theorem 1.4.** The collineation group `G` of a projective plane of order `26` (under
Cigić's results `hC`) is a `3`-group of order at most `81`, or has order `5`, `25` or `13`, or is
cyclic of order `15`, or is non-abelian of order `39` or `75`. -/
theorem theorem_1_4 (hC : Cigic pl) :
    (∃ a ≤ 4, Nat.card (Collineation pl) = 3 ^ a) ∨
      Nat.card (Collineation pl) = 5 ∨ Nat.card (Collineation pl) = 25 ∨
      Nat.card (Collineation pl) = 13 ∨
      (Nat.card (Collineation pl) = 15 ∧ IsCyclic (Collineation pl)) ∨
      (Nat.card (Collineation pl) = 39 ∧ ¬ ∀ x y : Collineation pl, Commute x y) ∨
      (Nat.card (Collineation pl) = 75 ∧ ¬ ∀ x y : Collineation pl, Commute x y) := by
  obtain ⟨a, b, c, ha, hb, hc, hN⟩ := card_form hC
  interval_cases c
  · rw [pow_zero, mul_one] at hN
    rcases Nat.eq_zero_or_pos b with rfl | hb1
    · exact Or.inl ⟨a, ha, by rw [hN, pow_zero, mul_one]⟩
    rcases Nat.eq_zero_or_pos a with rfl | ha1
    · interval_cases b
      · exact Or.inr (Or.inl (by rw [hN]; norm_num))
      · exact Or.inr (Or.inr (Or.inl (by rw [hN]; norm_num)))
    rcases case_35 hC ha1 ha hb1 hb hN with h | h
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h))))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr h)))))
  · rw [pow_one] at hN
    rcases case_13 hC ha hb hN with h | h
    · exact Or.inr (Or.inr (Or.inr (Or.inl h)))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h)))))

/-- **Theorem 1.4**, the list of orders: `|G| ∈ {1, 3, 5, 9, 13, 15, 25, 27, 39, 75, 81}`. -/
theorem theorem_1_4_card (hC : Cigic pl) :
    Nat.card (Collineation pl) ∈ ({1, 3, 5, 9, 13, 15, 25, 27, 39, 75, 81} : Finset ℕ) := by
  rcases theorem_1_4 hC with ⟨a, ha, h⟩ | h | h | h | ⟨h, -⟩ | ⟨h, -⟩ | ⟨h, -⟩ <;> rw [h]
  · interval_cases a <;> decide
  all_goals decide

end Order26
