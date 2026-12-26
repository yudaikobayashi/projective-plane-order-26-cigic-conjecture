import Order26.Theorem15

/-!
# Shrinking the hand hypotheses of Theorem 1.5

`Reduction81` and `Reduction75` (in `Order26/Theorem15.lean`) state the whole hand part of
Sections 5 and 6 as hypotheses. This file proves the group-theoretic beginning of both sections
from Cigić's results `hC`, and replaces the two hypotheses by weaker ones that receive these facts
as input:

* `s81_frame` (the start of Section 5 and part of Lemma 5.1 (1), (2)): a group `S` of order `81`
  has a central antiflag element `z` with fixed point `P` and fixed line `L`; `S` fixes `P` and
  `L` and is transitive on the `27` points of `L`; the stabiliser in `S` of a point of `L` has
  order `3` and its elements of order `3` are Fano elements; an element of order `3` of `S` is an
  antiflag element with fixed point `P` and fixed line `L`, or a Fano element fixing `P` and `L`.
* `block_circulant` (Lemma 5.4, first sentence): a matrix on `(Fin 8 × ℤ₃)²` invariant under the
  simultaneous shift `(t, d) ↦ (t + 1, d + 1)` (the action of `σ`) is block-circulant.
* `group75` and `exists_iota` (the start of Section 6): in a group `H` of order `75` the Sylow
  `5`-subgroup `E` is elementary abelian (the cyclic case is excluded), normal, and an element `ρ`
  of order `3` acts on it without non-trivial fixed points; so there is an isomorphism
  `ι : ℤ₅² → E` and a fixed-point-free `α` of order `3` with `ρ ι(e) ρ⁻¹ = ι(α e)`.

`Reduction81'` and `Reduction75'` are the remaining hand hypotheses; `reduction81_of` and
`reduction75_of` derive the old ones, and `theorem_1_5'` is Theorem 1.5 under the new ones.
-/

open Finset
open scoped Classical

namespace Order26

variable {P L : Type*} [Fintype P] [Fintype L] {pl : ProjectivePlane P L 26}

open Collineation

/-! ## Section 5: the frame of a group of order `81` -/

/-- The stabiliser of a line. -/
def stabL (pl : ProjectivePlane P L 26) (m : L) : Subgroup (Collineation pl) where
  carrier := {g | g.toL m = m}
  mul_mem' {a b} ha hb := by
    simp only [Set.mem_setOf_eq, mul_toL, Equiv.Perm.mul_apply] at *
    rw [hb, ha]
  one_mem' := rfl
  inv_mem' {a} ha := by
    simp only [Set.mem_setOf_eq, inv_toL] at *
    rw [Equiv.Perm.inv_eq_iff_eq, ha]

@[simp] lemma mem_stabL {m : L} {g : Collineation pl} : g ∈ stabL pl m ↔ g.toL m = m := Iff.rfl

/-- A subgroup of a group of order `81` whose elements of order `3` are Fano elements has order
`1` or `3`. -/
lemma card_one_or_three {S V : Subgroup (Collineation pl)} (hS : Nat.card S = 81) (hVS : V ≤ S)
    (hV : ∀ v ∈ V, orderOf v = 3 → v.IsFano) : Nat.card V = 1 ∨ Nat.card V = 3 := by
  have h9 := not_nine_dvd_of_fano _ hV
  have hd : Nat.card V ∣ 3 ^ 4 := by
    rw [show (3 : ℕ) ^ 4 = 81 by norm_num, ← hS]; exact Subgroup.card_dvd_of_le hVS
  obtain ⟨j, hj, hjd⟩ := (Nat.dvd_prime_pow Nat.prime_three).mp hd
  rw [hjd] at h9 ⊢
  have hj1 : j ≤ 1 := by
    by_contra hj2
    exact h9 ((show 9 ∣ 3 ^ 2 by norm_num).trans (pow_dvd_pow 3 (by omega)))
  interval_cases j <;> norm_num

/-- The facts of the first paragraph of Section 5 and of Lemma 5.1 (1), (2), (4) proved here. -/
structure S81Frame (S : Subgroup (Collineation pl)) (z : Collineation pl) (c : P) (a : L) :
    Prop where
  mem : z ∈ S
  order : orderOf z = 3
  central : ∀ h ∈ S, Commute h z
  nonInc : ¬ pl.inc c a
  fixP : z.fixedPts = {c}
  fixL : z.fixedLines = {a}
  fixc : ∀ h ∈ S, h.toP c = c
  fixa : ∀ h ∈ S, h.toL a = a
  trans : ∀ R R', pl.inc R a → pl.inc R' a → ∃ h ∈ S, h.toP R = R'
  stab3 : ∀ R, pl.inc R a → Nat.card (S ⊓ stab pl R : Subgroup (Collineation pl)) = 3
  stabFano : ∀ R, pl.inc R a → ∀ v ∈ S ⊓ stab pl R, orderOf v = 3 → v.IsFano
  types : ∀ v ∈ S, orderOf v = 3 →
    (v.fixedPts = {c} ∧ v.fixedLines = {a}) ∨ (v.IsFano ∧ v.toP c = c ∧ v.toL a = a)
  /-- Lemma 5.1 (4), stabilisers: the stabiliser of a point `≠ P` has order `1` or `3`, and its
  elements of order `3` are Fano elements. -/
  stabP : ∀ q, q ≠ c → (Nat.card (S ⊓ stab pl q : Subgroup (Collineation pl)) = 1 ∨
      Nat.card (S ⊓ stab pl q : Subgroup (Collineation pl)) = 3) ∧
    ∀ v ∈ S ⊓ stab pl q, orderOf v = 3 → v.IsFano
  /-- Dually for a line `≠ L`. -/
  stabLine : ∀ m, m ≠ a → (Nat.card (S ⊓ stabL pl m : Subgroup (Collineation pl)) = 1 ∨
      Nat.card (S ⊓ stabL pl m : Subgroup (Collineation pl)) = 3) ∧
    ∀ v ∈ S ⊓ stabL pl m, orderOf v = 3 → v.IsFano

/-- **Start of Section 5, Lemma 5.1 (1), (2) (in part).** A collineation group of order `81` has
a frame `S81Frame`. -/
theorem s81_frame (hC : Cigic pl) (S : Subgroup (Collineation pl)) (hS : Nat.card S = 81) :
    ∃ z c a, S81Frame S z c a := by
  have : Fact (Nat.Prime 3) := ⟨by norm_num⟩
  have hS' : Nat.card S = 3 ^ 4 := by rw [hS]; norm_num
  obtain ⟨z, hzS, hz, hzc⟩ := exists_central S 3 4 (by norm_num) hS'
  rcases hC.order3 z hz with ⟨c, a, hca, hfP, hfL⟩ | ⟨T, hF⟩
  · have hHa : ∀ h ∈ S, h.toL a = a := fun h hh => comm_fix_line hfL (hzc h hh)
    have hHc : ∀ h ∈ S, h.toP c = c := fun h hh => comm_fix_pt hfP (hzc h hh)
    have hK : ∀ R, pl.inc R a → ∀ v ∈ S ⊓ stab pl R, orderOf v = 3 → v.IsFano := by
      intro R hR v hv hv3
      rw [Subgroup.mem_inf, mem_stab] at hv
      rcases hC.order3 v hv3 with ⟨c', a', -, hfP', -⟩ | hF'
      · exfalso
        have h1 := (fixed_iff hfP' c).mp (hHc v hv.1)
        have h2 := (fixed_iff hfP' R).mp hv.2
        have hRc : R = c := h2.trans h1.symm
        rw [hRc] at hR
        exact hca hR
      · exact hF'
    have hK3 : ∀ R, pl.inc R a →
        Nat.card (S ⊓ stab pl R : Subgroup (Collineation pl)) ≤ 3 := by
      intro R hR
      have h9 := not_nine_dvd_of_fano _ (hK R hR)
      have hd : Nat.card (S ⊓ stab pl R : Subgroup (Collineation pl)) ∣ 3 ^ 4 :=
        hS' ▸ Subgroup.card_dvd_of_le inf_le_left
      obtain ⟨j, hj, hjd⟩ := (Nat.dvd_prime_pow Nat.prime_three).mp hd
      rw [hjd] at h9 ⊢
      have hj1 : j ≤ 1 := by
        by_contra hj2
        exact h9 ((show 9 ∣ 3 ^ 2 by norm_num).trans (pow_dvd_pow 3 (by omega)))
      interval_cases j <;> norm_num
    have hfib0 : ∀ R, ((kset S).filter fun h => h.toP R = R) = kset (S ⊓ stab pl R) := by
      intro R
      ext h
      simp [mem_kset, Subgroup.mem_inf, mem_stab]
    have horb : ∀ R, pl.inc R a →
        ((kset S).image fun h => h.toP R) = univ.filter (fun x => pl.inc x a) ∧
        ((kset S).filter fun h => h.toP R = R).card = 3 := by
      intro R hR
      have hfib : ∀ y ∈ (kset S).image (fun h => h.toP R),
          ((kset S).filter fun h => h.toP R = y).card ≤ 3 := by
        intro y hy
        obtain ⟨h0, hh0, rfl⟩ := mem_image.1 hy
        calc ((kset S).filter fun h => h.toP R = h0.toP R).card
            ≤ (kset (S ⊓ stab pl R)).card := by
              refine card_le_card_of_injOn (fun h => h0⁻¹ * h) ?_ ?_
              · intro h hh
                rw [mem_coe, mem_filter] at hh
                rw [mem_coe, mem_kset, Subgroup.mem_inf, mem_stab]
                refine ⟨S.mul_mem (S.inv_mem (mem_kset.1 hh0)) (mem_kset.1 hh.1), ?_⟩
                simp only [mul_toP, inv_toP, Equiv.Perm.mul_apply, hh.2]
                exact Equiv.Perm.inv_eq_iff_eq.2 rfl
              · intro h _ h' _ hhh
                exact mul_left_cancel hhh
          _ ≤ 3 := by rw [card_kset]; exact hK3 R hR
      have hsub : ((kset S).image fun h => h.toP R) ⊆ univ.filter fun x => pl.inc x a := by
        intro y hy
        obtain ⟨h, hh, rfl⟩ := mem_image.1 hy
        rw [mem_filter]
        exact ⟨mem_univ _, (inc_fixed_line (hHa h (mem_kset.1 hh)) R).2 hR⟩
      have hline := pl.card_on_line a
      have htot := card_eq_sum_card_image (fun h : Collineation pl => h.toP R) (kset S)
      rw [card_kset, hS] at htot
      have hle := sum_le_sum hfib
      rw [sum_const, smul_eq_mul] at hle
      have himg := card_le_card hsub
      rw [hline] at himg
      have hcard : ((kset S).image fun h => h.toP R).card = 27 := by omega
      refine ⟨eq_of_subset_of_card_le hsub (by rw [hline, hcard]), ?_⟩
      have heq := (sum_eq_sum_iff_of_le hfib).1 (by rw [sum_const, smul_eq_mul, hcard]; omega)
      exact heq R (mem_image.2 ⟨1, mem_kset.2 S.one_mem, by simp⟩)
    have hKq : ∀ q, q ≠ c → ∀ v ∈ S ⊓ stab pl q, orderOf v = 3 → v.IsFano := by
      intro q hq v hv hv3
      rw [Subgroup.mem_inf, mem_stab] at hv
      rcases hC.order3 v hv3 with ⟨c', a', -, hfP', -⟩ | hF'
      · exfalso
        have h1 := (fixed_iff hfP' c).mp (hHc v hv.1)
        have h2 := (fixed_iff hfP' q).mp hv.2
        exact hq (h2.trans h1.symm)
      · exact hF'
    have hKm : ∀ m, m ≠ a → ∀ v ∈ S ⊓ stabL pl m, orderOf v = 3 → v.IsFano := by
      intro m hm v hv hv3
      rw [Subgroup.mem_inf, mem_stabL] at hv
      rcases hC.order3 v hv3 with ⟨c', a', -, -, hfL'⟩ | hF'
      · exfalso
        have h1 := (fixedL_iff hfL' a).mp (hHa v hv.1)
        have h2 := (fixedL_iff hfL' m).mp hv.2
        exact hm (h2.trans h1.symm)
      · exact hF'
    refine ⟨z, c, a, ⟨hzS, hz, hzc, hca, hfP, hfL, hHc, hHa, ?_, ?_, hK, ?_,
      fun q hq => ⟨card_one_or_three hS inf_le_left (hKq q hq), hKq q hq⟩,
      fun m hm => ⟨card_one_or_three hS inf_le_left (hKm m hm), hKm m hm⟩⟩⟩
    · intro R R' hR hR'
      have hm : R' ∈ (kset S).image fun h => h.toP R := by
        rw [(horb R hR).1, mem_filter]; exact ⟨mem_univ _, hR'⟩
      obtain ⟨h, hh, rfl⟩ := mem_image.1 hm
      exact ⟨h, mem_kset.1 hh, rfl⟩
    · intro R hR
      rw [← card_kset, ← hfib0]
      exact (horb R hR).2
    · intro v hv hv3
      rcases hC.order3 v hv3 with ⟨c', a', -, hfP', hfL'⟩ | hF'
      · left
        have h1 : c = c' := (fixed_iff hfP' c).mp (hHc v hv)
        have h2 : a = a' := (fixedL_iff hfL' a).mp (hHa v hv)
        subst h1; subst h2
        exact ⟨hfP', hfL'⟩
      · exact Or.inr ⟨hF', hHc v hv, hHa v hv⟩
  · -- `z` is a Fano element: `S` acts on its subplane, impossible for `|S| = 81`
    exfalso
    have hHF : ∀ (h : S) x, x ∈ z.fixedPts → actP S h x ∈ z.fixedPts :=
      fun h x hx => maps_fixedPts (hzc h h.2) hx
    letI := actOn (actP S) z.fixedPts hHF
    set φ := MulAction.toPermHom S {x // x ∈ z.fixedPts} with hφ
    have hcard := Subgroup.card_ker_mul_card_range φ
    rw [hS'] at hcard
    have hr : Nat.card φ.range ∣ 5040 := by
      have := Subgroup.card_subgroup_dvd_card φ.range
      rwa [Nat.card_perm, Nat.card_eq_finsetCard, fano_card hF] at this
    set Kg := φ.ker.map S.subtype with hKg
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
    rw [hKg, Subgroup.card_map_of_injective S.subtype_injective] at h9
    have hd : Nat.card φ.ker ∣ 3 ^ 4 := ⟨_, hcard.symm⟩
    obtain ⟨j, hj, hjd⟩ := (Nat.dvd_prime_pow Nat.prime_three).mp hd
    rw [hjd] at h9 hcard
    have hj1 : j ≤ 1 := by
      by_contra hj2
      exact h9 ((show 9 ∣ 3 ^ 2 by norm_num).trans (pow_dvd_pow 3 (by omega)))
    interval_cases j
    · rw [pow_zero, one_mul] at hcard
      rw [hcard] at hr
      norm_num at hr
    · have h27 : Nat.card φ.range = 27 := by
        have : 3 ^ 1 * 27 = 3 ^ 4 := by norm_num
        rw [← this] at hcard
        exact Nat.eq_of_mul_eq_mul_left (by norm_num) hcard
      rw [h27] at hr
      norm_num at hr

/-! ## Lemma 5.4: the block-circulant form -/

/-- **Lemma 5.4, first sentence.** A matrix on `(ι × ℤ₃) × (κ × ℤ₃)` invariant under the shift
`(i, t), (j, d) ↦ (i, t + 1), (j, d + 1)` (the action of `σ` on the representatives) is the
block-circulant matrix `𝐗((i, t), (j, d)) = x_ij(d - t)` with `x_ij(d) = M((i, 0), (j, d))`. -/
theorem block_circulant (M : Fin 8 × ZMod 3 → Fin 8 × ZMod 3 → ℂ)
    (h : ∀ i t j d, M (i, t + 1) (j, d + 1) = M (i, t) (j, d)) :
    M = Circulant.bigX (fun i j d => M (i, 0) (j, d)) := by
  funext ⟨i, t⟩ ⟨j, d⟩
  unfold Circulant.bigX
  simp only
  have h3 : t = 0 ∨ t = 1 ∨ t = 2 := by revert t; decide
  rcases h3 with rfl | rfl | rfl
  · rw [sub_zero]
  · have := h i 0 j (d - 1)
    rw [sub_add_cancel] at this
    exact this
  · have h1 := h i 1 j (d - 1)
    have h0 : M (i, 1) (j, d - 1) = M (i, 0) (j, d - 1 - 1) := by
      have := h i 0 j (d - 1 - 1)
      rw [sub_add_cancel] at this
      exact this
    rw [sub_add_cancel] at h1
    rw [show (2 : ZMod 3) = 1 + 1 from rfl, h1, h0]
    congr 2
    ring

/-! ## The remaining hand hypothesis for order `81` -/

/-- **Remaining hand part of Theorem 1.5 (1).** For a group `S` of order `81` with the frame
`S81Frame` (proved, `s81_frame`): the orbit matrix (Section 5.1), an `N`-matrix (Lemma 5.2), and
non-negative integers `c_e(R_i^t, T_j^d)` for the `24 × 24` matrix of Lemma 5.3, invariant under
the shift by `σ` (Lemma 5.4), with `∑_e c_e(R_i^0, T_j^d) = b_ij(d)` and `𝐗 𝐗^* = 26 I` for
`𝐗 = ∑_e c_e ω^e`. Not formalised: Lemma 5.1 (3), (4), Lemma 5.2, and that the plane's matrix
`𝐗` of Lemma 5.3 (`Unitary.lemma_5_3_star`, proved for any group) has these entries. -/
def Reduction81' (pl : ProjectivePlane P L 26) : Prop :=
  ∀ S : Subgroup (Collineation pl), Nat.card S = 81 → ∀ z c a, S81Frame S z c a →
    ∃ x : S81.Data, S81.OrbitEqs x ∧ S81.NEqs x ∧
      ∃ cf : Fin 8 × ZMod 3 → Fin 8 × ZMod 3 → ZMod 3 → ℕ,
        (∀ i t j d e, cf (i, t + 1) (j, d + 1) e = cf (i, t) (j, d) e) ∧
        (∀ i j d, ∑ e, cf (i, 0) (j, d) e = x.b i j d) ∧
        ∀ a a' : Fin 8 × ZMod 3, ∑ b, (∑ e, (cf a b e : ℂ) * S81.ω ^ e.val) *
          star (∑ e, (cf a' b e : ℂ) * S81.ω ^ e.val) = if a = a' then 26 else 0

theorem reduction81_of (hC : Cigic pl) (h : Reduction81' pl) : Reduction81 pl := by
  intro S hS
  obtain ⟨z, c, a, hF⟩ := s81_frame hC S hS
  obtain ⟨x, h1, h2, cf, hsh, hb, hX⟩ := h S hS z c a hF
  refine ⟨{ x with cl := fun i j d e => cf (i, 0) (j, d) e }, h1, h2, hb, ?_⟩
  have hM := block_circulant (fun a b => ∑ e, (cf a b e : ℂ) * S81.ω ^ e.val)
    (fun i t j d => by simp only [hsh])
  intro a a'
  rw [← hX a a']
  refine Finset.sum_congr rfl fun b _ => ?_
  have e1 := congrFun (congrFun hM a) b
  have e2 := congrFun (congrFun hM a') b
  beta_reduce at e1 e2
  rw [e1, e2]
  rfl

/-! ## Section 6: the group of order `75` -/

/-- The Sylow `5`-subgroup of a group of order `75` contains every element `τ` with `τ²⁵ = 1`. -/
lemma exists_K25' (H : Subgroup (Collineation pl)) (hH : Nat.card H = 75) :
    ∃ K : Subgroup (Collineation pl), Nat.card K = 25 ∧ K ≤ H ∧
      ∀ τ ∈ H, τ ^ 25 = 1 → τ ∈ K := by
  have : Fact (Nat.Prime 5) := ⟨by norm_num⟩
  obtain ⟨Q⟩ : Nonempty (Sylow 5 H) := inferInstance
  have hQ : Nat.card Q = 5 ^ 2 := sylow_card_of Q (m := 3) (by rw [hH]; norm_num) (by norm_num)
  have hidx : (Q : Subgroup H).index = 3 := by
    have h1 := Subgroup.card_mul_index (Q : Subgroup H)
    rw [hQ, hH] at h1
    omega
  have hn : Nat.card (Sylow 5 H) ∣ 3 := hidx ▸ Sylow.card_dvd_index Q
  have hmod := card_sylow_modEq_one 5 H
  have h1 : Nat.card (Sylow 5 H) = 1 := by
    rcases (Nat.dvd_prime Nat.prime_three).1 hn with h | h
    · exact h
    · rw [h] at hmod; unfold Nat.ModEq at hmod; norm_num at hmod
  have : Subsingleton (Sylow 5 H) := (Nat.card_eq_one_iff_unique.mp h1).1
  refine ⟨(Q : Subgroup H).map H.subtype, ?_, Subgroup.map_subtype_le _, ?_⟩
  · rw [Subgroup.card_map_of_injective H.subtype_injective, hQ]; norm_num
  · intro τ hτH hτ
    let t : H := ⟨τ, hτH⟩
    have ht : t ^ 25 = 1 := Subtype.ext (by simp [t, hτ])
    have hd : orderOf t ∣ 5 ^ 2 := orderOf_dvd_of_pow_eq_one (by norm_num; exact ht)
    obtain ⟨j, -, hj⟩ := (Nat.dvd_prime_pow Nat.prime_five).mp hd
    have hp : IsPGroup 5 (Subgroup.zpowers t) :=
      IsPGroup.of_card (n := j) (by rw [Nat.card_zpowers, hj])
    obtain ⟨Q', hQ'⟩ := hp.exists_le_sylow
    have hQQ : Q' = Q := Subsingleton.elim _ _
    subst hQQ
    exact ⟨t, hQ' (Subgroup.mem_zpowers t), rfl⟩

/-- An element of `3`-power order normalising `⟨g⟩`, `g` of order `25`, centralises `g` (as
`3 ∤ |Aut ℤ₂₅| = 20`). -/
lemma commute_of_normalizes_25 {G : Type*} [Group G] [Finite G] {g τ : G} (hτ : orderOf τ = 25)
    (hg : g ^ (3 ^ 4) = 1) (h : g * τ * g⁻¹ ∈ Subgroup.zpowers τ) : Commute g τ := by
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

/-- **Start of Section 6.** In a collineation group `H` of order `75`, the Sylow `5`-subgroup `K`
is normal, of exponent `5` (not cyclic), contains all elements of order `5`, and an element `ρ`
of order `3` of `H` centralises no element `≠ 1` of `K`. -/
theorem group75 (hC : Cigic pl) (H : Subgroup (Collineation pl)) (hH : Nat.card H = 75)
    {ρ : Collineation pl} (hρH : ρ ∈ H) (hρ : orderOf ρ = 3) :
    ∃ K : Subgroup (Collineation pl), Nat.card K = 25 ∧ K ≤ H ∧
      (∀ τ ∈ H, orderOf τ = 5 → τ ∈ K) ∧ (∀ g ∈ K, g ^ 5 = 1) ∧
      (∀ g ∈ K, ρ * g * ρ⁻¹ ∈ K) ∧ (∀ g ∈ K, ρ * g * ρ⁻¹ = g → g = 1) := by
  have : Fact (Nat.Prime 5) := ⟨by norm_num⟩
  obtain ⟨K, hK, hKH, hHK⟩ := exists_K25' H hH
  have h25 : ∀ g ∈ K, g ^ 25 = 1 := fun g hg =>
    orderOf_dvd_iff_pow_eq_one.mp ((orderOf_dvd_of_mem K hg).trans (by rw [hK]))
  have hnc : ∀ x ∈ K, orderOf x = 5 → ¬ Commute ρ x := by
    intro x hxK hx hc
    have h3 := card_fixedPts_of_mem_25 hC hK hxK hx
    obtain ⟨c, l, k, hk, hxh⟩ := hC.order5 x hx
    rcases hC.order3 ρ hρ with ⟨c', l', -, hfP, hfL⟩ | hF
    · obtain ⟨h12, -, -⟩ := theorem_3_1_4 (pow_of_orderOf hρ) hfP hfL hk hxh hc
      rw [hxh.card, h12] at h3
      norm_num at h3
    · exact theorem_3_1_1_five hC hF hx hc.symm
  have hρ81 : ρ ^ (3 ^ 4) = 1 := by
    rw [show 3 ^ 4 = 3 * 27 by norm_num, pow_mul, pow_of_orderOf hρ, one_pow]
  have hnorm : ∀ g ∈ K, ρ * g * ρ⁻¹ ∈ K := by
    intro g hg
    refine hHK _ (H.mul_mem (H.mul_mem hρH (hKH hg)) (H.inv_mem hρH)) ?_
    rw [conj_pow, h25 g hg]; group
  have hcomm : ∀ g ∈ K, Commute ρ g → g = 1 := by
    intro g hg hc
    by_contra hg1
    exact hnc _ (K.pow_mem hg _) (orderOf_pow_div_prime Nat.prime_five
      (by rw [show 5 ^ 2 = 25 by norm_num]; exact h25 g hg) hg1) (hc.pow_right _)
  refine ⟨K, hK, hKH, fun τ hτH hτ => hHK τ hτH ?_, ?_, hnorm, ?_⟩
  · rw [show 25 = 5 * 5 by norm_num, pow_mul, pow_of_orderOf hτ, one_pow]
  · intro g hg
    have hd := orderOf_dvd_of_mem K hg
    rw [hK, show (25 : ℕ) = 5 ^ 2 by norm_num] at hd
    obtain ⟨j, hj, hjd⟩ := (Nat.dvd_prime_pow Nat.prime_five).mp hd
    apply orderOf_dvd_iff_pow_eq_one.mp
    interval_cases j
    · rw [hjd]; norm_num
    · rw [hjd]; norm_num
    · -- `g` of order `25`: then `K = ⟨g⟩`, `ρ` normalises `⟨g⟩` and centralises `g`
      exfalso
      have hle : Subgroup.zpowers g ≤ K := Subgroup.zpowers_le.2 hg
      have heq := Subgroup.eq_of_le_of_card_ge hle (by rw [Nat.card_zpowers, hjd, hK]; norm_num)
      have hg25 : orderOf g = 25 := by rw [hjd]; norm_num
      have hc := commute_of_normalizes_25 hg25 hρ81 (by rw [heq]; exact hnorm g hg)
      have hg1 : g ≠ 1 := by rintro rfl; rw [orderOf_one] at hg25; norm_num at hg25
      exact hg1 (hcomm g hg hc)
  · intro g hg hfix
    exact hcomm g hg (mul_inv_eq_iff_eq_mul.mp hfix)

/-- **`E ≅ ℤ₅²`.** A commutative subgroup `K` of order `25` and exponent `5` is the image of an
injective homomorphism `ι : ℤ₅² → G`. -/
theorem exists_iota (K : Subgroup (Collineation pl)) (hK : Nat.card K = 25)
    (h5 : ∀ g ∈ K, g ^ 5 = 1) :
    ∃ ι : Multiplicative G75.E5 →* Collineation pl, Function.Injective ι ∧
      ∀ g, g ∈ K ↔ ∃ e, ι e = g := by
  have : Fact (Nat.Prime 5) := ⟨by norm_num⟩
  have hcomm := comm_of_card_le_25 K (b := 2) (by norm_num) (by rw [hK]; norm_num)
  -- `a ∈ K` of order `5`, `b ∈ K ∖ ⟨a⟩`
  obtain ⟨a0, ha0⟩ := exists_prime_orderOf_dvd_card' (G := K) 5 (by rw [hK]; norm_num)
  set a : Collineation pl := (a0 : Collineation pl) with ha
  have haK : a ∈ K := a0.2
  have ha5 : orderOf a = 5 := (Subgroup.orderOf_coe a0).trans ha0
  obtain ⟨b, hbK, hba⟩ : ∃ b ∈ K, b ∉ Subgroup.zpowers a := by
    by_contra hall
    push_neg at hall
    have hle : K ≤ Subgroup.zpowers a := fun x hx => hall x hx
    have := Subgroup.card_le_of_le hle
    rw [hK, Nat.card_zpowers, ha5] at this
    norm_num at this
  have hmod : ∀ g ∈ K, ∀ m : ℕ, g ^ (m % 5) = g ^ m := by
    intro g hg m
    conv_rhs => rw [← Nat.mod_add_div m 5, pow_add, pow_mul, h5 g hg, one_pow, mul_one]
  have hadd : ∀ g ∈ K, ∀ u v : ZMod 5, g ^ (u + v).val = g ^ u.val * g ^ v.val := by
    intro g hg u v
    rw [ZMod.val_add, hmod g hg, pow_add]
  let ι : Multiplicative G75.E5 →* Collineation pl :=
    { toFun := fun m => a ^ (Multiplicative.toAdd m).1.val * b ^ (Multiplicative.toAdd m).2.val
      map_one' := by simp
      map_mul' := by
        intro m m'
        simp only [toAdd_mul, Prod.fst_add, Prod.snd_add]
        rw [hadd a haK, hadd b hbK]
        have hc : Commute (b ^ (Multiplicative.toAdd m).2.val)
            (a ^ (Multiplicative.toAdd m').1.val) :=
          ((hcomm b hbK a haK).pow_left _).pow_right _
        rw [mul_assoc, mul_assoc, ← mul_assoc (b ^ _) (a ^ _), hc.eq]
        group }
  have hιK : ∀ m, ι m ∈ K := fun m => K.mul_mem (K.pow_mem haK _) (K.pow_mem hbK _)
  have hinj : Function.Injective ι := by
    rw [injective_iff_map_eq_one]
    intro m hm
    change a ^ (Multiplicative.toAdd m).1.val * b ^ (Multiplicative.toAdd m).2.val = 1 at hm
    set x := (Multiplicative.toAdd m).1
    set y := (Multiplicative.toAdd m).2
    have hy : y = 0 := by
      by_contra hy
      apply hba
      have hby : b ^ y.val ∈ Subgroup.zpowers a := by
        rw [eq_inv_of_mul_eq_one_right hm]
        exact Subgroup.inv_mem _ (Subgroup.pow_mem _ (Subgroup.mem_zpowers a) _)
      have : b = (b ^ y.val) ^ (y⁻¹).val := by
        rw [← pow_mul, ← hmod b hbK, ← ZMod.val_mul, mul_inv_cancel₀ hy, ZMod.val_one, pow_one]
      rw [this]
      exact Subgroup.pow_mem _ hby _
    rw [hy, ZMod.val_zero, pow_zero, mul_one] at hm
    have hx : x = 0 := by
      have hd := orderOf_dvd_of_pow_eq_one hm
      rw [ha5] at hd
      have hlt := ZMod.val_lt x
      have : x.val = 0 := by
        rcases hd with ⟨k, hk⟩
        rcases k with _ | k
        · simpa using hk
        · omega
      exact (ZMod.val_eq_zero x).1 this
    have : Multiplicative.toAdd m = 0 := Prod.ext hx hy
    simpa using this
  refine ⟨ι, hinj, fun g => ⟨fun hg => ?_, fun ⟨e, he⟩ => he ▸ hιK e⟩⟩
  -- the image has `25` elements, so it is all of `K`
  have himg : (univ : Finset (Multiplicative G75.E5)).image ι = kset K := by
    refine eq_of_subset_of_card_le (fun y hy => ?_) ?_
    · obtain ⟨m, -, rfl⟩ := mem_image.1 hy
      exact mem_kset.2 (hιK m)
    · rw [card_kset, hK, card_image_of_injective _ hinj, card_univ]
      rfl
  have : g ∈ (univ : Finset (Multiplicative G75.E5)).image ι := by
    rw [himg]; exact mem_kset.2 hg
  obtain ⟨m, -, hm⟩ := mem_image.1 this
  exact ⟨m, hm⟩

/-- **Start of Section 6, with `ι` and `α`.** For `ρ` of order `3` in a collineation group `H` of
order `75`, there are an injective `ι : ℤ₅² → H` whose image contains all elements of order `5`
of `H`, and a fixed-point-free `α` of order `3` with `ρ ι(e) ρ⁻¹ = ι(α e)`. -/
theorem exists_iota_alpha (hC : Cigic pl) (H : Subgroup (Collineation pl)) (hH : Nat.card H = 75)
    {ρ : Collineation pl} (hρH : ρ ∈ H) (hρ : orderOf ρ = 3) :
    ∃ (ι : Multiplicative G75.E5 →* Collineation pl) (α : G75.E5 →+ G75.E5),
      Function.Injective ι ∧ (∀ e, ι e ∈ H) ∧
      (∀ τ ∈ H, orderOf τ = 5 → ∃ e, ι e = τ) ∧ G75.IsFpf3 α ∧
      ∀ e, ρ * ι (Multiplicative.ofAdd e) * ρ⁻¹ = ι (Multiplicative.ofAdd (α e)) := by
  obtain ⟨K, hK, hKH, hHK, h5, hnorm, hfpf⟩ := group75 hC H hH hρH hρ
  obtain ⟨ι, hinj, hιK⟩ := exists_iota K hK h5
  have hex : ∀ e : G75.E5, ∃ f : G75.E5,
      ι (Multiplicative.ofAdd f) = ρ * ι (Multiplicative.ofAdd e) * ρ⁻¹ := by
    intro e
    obtain ⟨m, hm⟩ := (hιK _).1 (hnorm _ ((hιK _).2 ⟨_, rfl⟩))
    exact ⟨Multiplicative.toAdd m, hm⟩
  choose f hf using hex
  have hfadd : ∀ e e', f (e + e') = f e + f e' := by
    intro e e'
    apply Multiplicative.ofAdd.injective
    apply hinj
    rw [hf, ofAdd_add, map_mul, ofAdd_add, map_mul, hf, hf]
    group
  let α : G75.E5 →+ G75.E5 := AddMonoidHom.mk' f hfadd
  have hα : ∀ e, ι (Multiplicative.ofAdd (α e)) = ρ * ι (Multiplicative.ofAdd e) * ρ⁻¹ := hf
  refine ⟨ι, α, hinj, fun e => hKH ((hιK _).2 ⟨e, rfl⟩), fun τ hτH hτ => (hιK τ).1 (hHK τ hτH hτ),
    ⟨fun x => ?_, fun x hx => ?_⟩, fun e => (hα e).symm⟩
  · apply Multiplicative.ofAdd.injective
    apply hinj
    rw [hα, hα, hα]
    have h3 : ρ ^ 3 = 1 := pow_of_orderOf hρ
    calc ρ * (ρ * (ρ * ι (Multiplicative.ofAdd x) * ρ⁻¹) * ρ⁻¹) * ρ⁻¹
        = ρ ^ 3 * ι (Multiplicative.ofAdd x) * (ρ ^ 3)⁻¹ := by
          simp only [pow_succ, pow_zero, one_mul, mul_inv_rev, mul_assoc]
      _ = ι (Multiplicative.ofAdd x) := by rw [h3]; group
  · have h1 : ρ * ι (Multiplicative.ofAdd x) * ρ⁻¹ = ι (Multiplicative.ofAdd x) := by
      rw [← hα, hx]
    have h2 := hfpf _ ((hιK _).2 ⟨_, rfl⟩) h1
    rw [← map_one ι] at h2
    exact Multiplicative.ofAdd.injective (hinj h2)

/-! ## The remaining hand hypothesis for order `75` -/

/-- **Remaining hand part of Theorem 1.5 (2).** For `ρ` of type A7 in a group `H` of order `75`,
and for any `ι`, `α` as given by `exists_iota_alpha` (proved), there are `ρ`-equivariant
representatives `p`, `ℓ` of the regular orbits with the conditions `G75.Setup.Conds` (Lemma 6.1
from the orbit structure on, regularity and covering, the conditions on `𝒜`, the cell sizes of
pencils and sides). The field `conj` of `Conds` is the input hypothesis `hconj`. -/
def Reduction75' (pl : ProjectivePlane P L 26) : Prop :=
  ∀ H : Subgroup (Collineation pl), Nat.card H = 75 → ∀ ρ ∈ H, orderOf ρ = 3 → IsTypeA7 H ρ →
    ∀ (ι : Multiplicative G75.E5 →* Collineation pl) (α : G75.E5 →+ G75.E5),
      Function.Injective ι → (∀ e, ι e ∈ H) → (∀ τ ∈ H, orderOf τ = 5 → ∃ e, ι e = τ) →
      G75.IsFpf3 α → (∀ e, ρ * ι (Multiplicative.ofAdd e) * ρ⁻¹ = ι (Multiplicative.ofAdd (α e))) →
      ∃ (p : G75.Orb → P) (ℓ : G75.Orb → L), (G75.Setup.mk ι ρ p ℓ).Conds α

theorem reduction75_of (hC : Cigic pl) (h : Reduction75' pl) : Reduction75 pl := by
  intro H hH ρ hρH hρ hA7
  obtain ⟨ι, α, hinj, hιH, hHι, hα, hconj⟩ := exists_iota_alpha hC H hH hρH hρ
  obtain ⟨p, ℓ, hS⟩ := h H hH ρ hρH hρ hA7 ι α hinj hιH hHι hα hconj
  exact ⟨α, hα, G75.Setup.mk ι ρ p ℓ, rfl, hS⟩

/-- **Theorem 1.5 under the reduced hand hypotheses.** -/
theorem theorem_1_5' (hC : Cigic pl) (hR81 : Reduction81' pl) (hc81 : Computation81)
    (hR75 : Reduction75' pl) (hc75 : Computation75) :
    (∃ a ≤ 3, Nat.card (Collineation pl) = 3 ^ a) ∨
      Nat.card (Collineation pl) = 5 ∨ Nat.card (Collineation pl) = 25 ∨
      Nat.card (Collineation pl) = 13 ∨
      (Nat.card (Collineation pl) = 15 ∧ IsCyclic (Collineation pl)) ∨
      (Nat.card (Collineation pl) = 39 ∧ ¬ ∀ x y : Collineation pl, Commute x y) ∨
      (Nat.card (Collineation pl) = 75 ∧ (¬ ∀ x y : Collineation pl, Commute x y) ∧
        ∀ ρ : Collineation pl, orderOf ρ = 3 → ¬ IsTypeA7 ⊤ ρ) :=
  theorem_1_5 hC (reduction81_of hC hR81) hc81 (reduction75_of hC hR75) hc75

theorem theorem_1_5_card' (hC : Cigic pl) (hR81 : Reduction81' pl) (hc81 : Computation81) :
    Nat.card (Collineation pl) ∈ ({1, 3, 5, 9, 13, 15, 25, 27, 39, 75} : Finset ℕ) :=
  theorem_1_5_card hC (reduction81_of hC hR81) hc81

end Order26
