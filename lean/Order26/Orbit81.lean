import Order26.Red81
import Order26.OrbitEq

/-!
# Section 5.1: representatives of the regular orbits and the orbit equations (`S81.OrbitEqs`)

* `orbP S q`, `orbL S m`: `S`-orbits; `Reg81`: the `648` points `≠ P` off `L` outside `Ω`.
* `exists_reps81`: representatives `p_1..p_8` of the regular point orbits (each of size `81`);
  dually (`Reps81` in the dual plane) representatives `ℓ_1..ℓ_8` of the regular line orbits.
* With `c_i = #(Λ through p_i)`, `w_j = |ℓ_j ∩ Ω|`, `A_ij = #(T_j through p_i)` and
  `a₀ = |f ∩ Ω|` (`f ∈ Λ`): the equations (4.1) of `S81.OrbitEqs` (`orbit_eqs`), and `a₀ ∈ {2, 5}`.
-/

open Finset
open scoped Classical

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

namespace Order26

variable {P L : Type*} [Fintype P] [Fintype L] {pl : ProjectivePlane P L 26}

open Collineation

/-! ## Orbits -/

/-- The `S`-orbit of a point. -/
noncomputable def orbP (S : Subgroup (Collineation pl)) (q : P) : Finset P :=
  univ.filter fun q' => ∃ h ∈ S, h.toP q = q'

/-- The `S`-orbit of a line. -/
noncomputable def orbL (S : Subgroup (Collineation pl)) (m : L) : Finset L :=
  univ.filter fun m' => ∃ h ∈ S, h.toL m = m'

section orbits

variable {S : Subgroup (Collineation pl)}

lemma mem_orbP {q q' : P} : q' ∈ orbP S q ↔ ∃ h ∈ S, h.toP q = q' := by simp [orbP]

lemma mem_orbP_self (q : P) : q ∈ orbP S q := mem_orbP.2 ⟨1, S.one_mem, rfl⟩

lemma inv_apply_toP (h : Collineation pl) (q : P) : h⁻¹.toP (h.toP q) = q := by simp

lemma apply_inv_toP (h : Collineation pl) (q : P) : h.toP (h⁻¹.toP q) = q := by simp

lemma orbP_mem_of {q q' : P} (hq : q' ∈ orbP S q) {h : Collineation pl} (hh : h ∈ S) :
    h.toP q' ∈ orbP S q := by
  obtain ⟨k, hk, rfl⟩ := mem_orbP.1 hq
  exact mem_orbP.2 ⟨h * k, S.mul_mem hh hk, rfl⟩

lemma orbP_eq_of_mem {q q' : P} (hq : q' ∈ orbP S q) : orbP S q' = orbP S q := by
  obtain ⟨k, hk, rfl⟩ := mem_orbP.1 hq
  ext y
  constructor
  · intro hy
    obtain ⟨h, hh, rfl⟩ := mem_orbP.1 hy
    exact mem_orbP.2 ⟨h * k, S.mul_mem hh hk, rfl⟩
  · intro hy
    obtain ⟨h, hh, rfl⟩ := mem_orbP.1 hy
    refine mem_orbP.2 ⟨h * k⁻¹, S.mul_mem hh (S.inv_mem hk), ?_⟩
    simp

lemma orbL_eq_dual (m : L) : orbL S m = orbP (pl := pl.dual) (dualS S) m := by
  ext m'
  simp only [orbL, orbP, mem_filter, mem_univ, true_and]
  exact ⟨fun ⟨h, hh, e⟩ => ⟨h.dual, mem_dualS.2 hh, e⟩,
    fun ⟨h, hh, e⟩ => ⟨h.undual, mem_dualS.1 hh, e⟩⟩

/-- A free orbit has `|S|` points. -/
lemma card_orbP_free {q : P} (hq : S ⊓ stab pl q = ⊥) : (orbP S q).card = Nat.card S := by
  have e : orbP S q = (kset S).image fun g => g.toP q := by
    ext y
    simp only [mem_orbP, mem_image, mem_kset]
  rw [e, card_image_of_injOn, card_kset]
  intro g hg g' hg' hgg
  have hg := mem_kset.1 hg
  have hg' := mem_kset.1 hg'
  have hm : g'⁻¹ * g ∈ S ⊓ stab pl q := by
    refine Subgroup.mem_inf.2 ⟨S.mul_mem (S.inv_mem hg') hg, mem_stab.2 ?_⟩
    simp only [mul_toP, Equiv.Perm.mul_apply]
    simp only at hgg
    rw [hgg]; exact inv_apply_toP g' q
  rw [hq, Subgroup.mem_bot, inv_mul_eq_one] at hm
  exact hm.symm

/-- `|m ∩ O|` is invariant under `S` when `O` is. -/
lemma card_inter_map {O : Finset P} (hO : ∀ h ∈ S, ∀ q ∈ O, h.toP q ∈ O) {h : Collineation pl}
    (hh : h ∈ S) (m : L) :
    (O.filter fun q => pl.inc q (h.toL m)).card = (O.filter fun q => pl.inc q m).card := by
  have e : (O.filter fun q => pl.inc q (h.toL m)) = (O.filter fun q => pl.inc q m).image h.toP := by
    ext q
    simp only [mem_filter, mem_image]
    constructor
    · rintro ⟨hqO, hqm⟩
      refine ⟨h⁻¹.toP q, ⟨hO _ (S.inv_mem hh) q hqO, ?_⟩, apply_inv_toP h q⟩
      rw [← h.inc_iff, apply_inv_toP]; exact hqm
    · rintro ⟨q0, ⟨h1, h2⟩, rfl⟩
      exact ⟨hO h hh q0 h1, (h.inc_iff q0 m).2 h2⟩
  rw [e, card_image_of_injective _ h.toP.injective]

/-- Dually: the number of lines of an invariant `T` through a point is invariant. -/
lemma card_through_map {T : Finset L} (hT : ∀ h ∈ S, ∀ m ∈ T, h.toL m ∈ T) {h : Collineation pl}
    (hh : h ∈ S) (q : P) :
    (T.filter fun m => pl.inc (h.toP q) m).card = (T.filter fun m => pl.inc q m).card :=
  card_inter_map (pl := pl.dual) (S := dualS S)
    (fun k hk m hm => hT _ (mem_dualS.1 hk) m hm) (h := h.dual) (mem_dualS.2 hh) q

/-- Double counting with constant counts. -/
lemma dc_const {O : Finset P} {T : Finset L} {x y : ℕ}
    (hx : ∀ m ∈ T, (O.filter fun q => pl.inc q m).card = x)
    (hy : ∀ q ∈ O, (T.filter fun m => pl.inc q m).card = y) : T.card * x = O.card * y := by
  have h := double_count T O (fun m q => pl.inc q m)
  rw [sum_congr rfl hx, sum_congr rfl hy, sum_const, sum_const, smul_eq_mul, smul_eq_mul] at h
  exact h

end orbits

/-! ## Representatives of the regular orbits -/

/-- Representatives of a partition of `X` into blocks `cls x` of size `k` (`|X| = r k`). -/
lemma exists_block_reps {α : Type*} [DecidableEq α] (X : Finset α) (cls : α → Finset α) {k r : ℕ}
    (hk : 0 < k) (hself : ∀ x ∈ X, x ∈ cls x) (hsub : ∀ x ∈ X, cls x ⊆ X)
    (heq : ∀ x ∈ X, ∀ y ∈ cls x, cls y = cls x) (hcard : ∀ x ∈ X, (cls x).card = k)
    (hX : X.card = r * k) :
    ∃ p : Fin r → α, (∀ i, p i ∈ X) ∧ ∀ q ∈ X, ∃! i, q ∈ cls (p i) := by
  set B := X.image cls with hB
  have hdisj : (B : Set (Finset α)).PairwiseDisjoint id := by
    intro b hb b' hb' hne
    obtain ⟨x, hx, rfl⟩ := mem_image.1 hb
    obtain ⟨y, hy, rfl⟩ := mem_image.1 hb'
    rw [Function.onFun, Finset.disjoint_left]
    intro t ht ht'
    exact hne ((heq x hx t ht).symm.trans (heq y hy t ht'))
  have hU : B.biUnion id = X := by
    ext t
    simp only [mem_biUnion, id, hB, mem_image]
    constructor
    · rintro ⟨_, ⟨x, hx, rfl⟩, ht⟩
      exact hsub x hx ht
    · intro ht
      exact ⟨cls t, ⟨t, ht, rfl⟩, hself t ht⟩
  have hBc : B.card = r := by
    have := card_biUnion hdisj
    rw [hU, sum_congr rfl (g := fun _ => k) (fun b hb => by
      obtain ⟨x, hx, rfl⟩ := mem_image.1 hb
      exact hcard x hx), sum_const, smul_eq_mul, hX] at this
    exact (Nat.eq_of_mul_eq_mul_right hk this).symm
  have hrep : ∀ b : B, ∃ x ∈ X, cls x = b := fun b => by
    obtain ⟨x, hx, e⟩ := mem_image.1 b.2
    exact ⟨x, hx, e⟩
  choose f hfX hfc using hrep
  let e : Fin r ≃ B := (B.equivFinOfCardEq hBc).symm
  refine ⟨fun i => f (e i), fun i => hfX _, fun q hq => ?_⟩
  have hqB : cls q ∈ B := mem_image.2 ⟨q, hq, rfl⟩
  refine ⟨e.symm ⟨cls q, hqB⟩, ?_, fun i hi => ?_⟩
  · simp only [Equiv.apply_symm_apply, hfc]
    exact hself q hq
  · have h1 : cls q = cls (f (e i)) := heq _ (hfX _) q hi
    rw [hfc] at h1
    apply e.injective
    rw [Equiv.apply_symm_apply]
    exact Subtype.ext h1.symm

/-- The points `≠ P` off `L` outside `Ω` (the `8` regular orbits). -/
noncomputable def Reg81 (pl : ProjectivePlane P L 26) (S : Subgroup (Collineation pl)) (c : P)
    (a : L) : Finset P :=
  (offPL pl c a).filter fun q => q ∉ Omega pl S c a

/-- Representatives of the regular point orbits. -/
structure Reps81 (S : Subgroup (Collineation pl)) (c : P) (a : L) (p : Fin 8 → P) : Prop where
  mem : ∀ i, p i ∈ Reg81 pl S c a
  cover : ∀ q ∈ Reg81 pl S c a, ∃! i, q ∈ orbP S (p i)

section frame

variable {S : Subgroup (Collineation pl)} {z : Collineation pl} {c : P} {a : L}

lemma offPL_mem_of (hF : S81Frame S z c a) {h : Collineation pl} (hh : h ∈ S) {q : P}
    (hq : q ∈ offPL pl c a) : h.toP q ∈ offPL pl c a := by
  simp only [offPL, mem_filter, mem_univ, true_and] at hq ⊢
  refine ⟨fun e => hq.1 (h.toP.injective (e.trans (hF.fixc h hh).symm)), fun e => hq.2 ?_⟩
  have := (h.inc_iff q a).1
  rw [hF.fixa h hh] at this
  exact this e

lemma reg_mem_of (hF : S81Frame S z c a) {h : Collineation pl} (hh : h ∈ S) {q : P}
    (hq : q ∈ Reg81 pl S c a) : h.toP q ∈ Reg81 pl S c a := by
  simp only [Reg81, mem_filter] at hq ⊢
  refine ⟨offPL_mem_of hF hh hq.1, fun hO => hq.2 ?_⟩
  have := omega_mem_of hF (S.inv_mem hh) hO
  rwa [inv_apply_toP] at this

lemma reg_stab (hF : S81Frame S z c a) {q : P} (hq : q ∈ Reg81 pl S c a) : S ⊓ stab pl q = ⊥ :=
  (regular_points hF).2 q (mem_filter.1 hq).1 (mem_filter.1 hq).2

lemma card_reg (hF : S81Frame S z c a) : (Reg81 pl S c a).card = 648 := (regular_points hF).1

theorem exists_reps81 (hF : S81Frame S z c a) (hS : Nat.card S = 81) :
    ∃ p, Reps81 S c a p := by
  obtain ⟨p, h1, h2⟩ := exists_block_reps (Reg81 pl S c a) (orbP S) (k := 81) (r := 8)
    (by norm_num) (fun x _ => mem_orbP_self x)
    (fun x hx y hy => by
      obtain ⟨h, hh, rfl⟩ := mem_orbP.1 hy
      exact reg_mem_of hF hh hx)
    (fun x hx y hy => orbP_eq_of_mem hy)
    (fun x hx => by rw [card_orbP_free (reg_stab hF hx), hS])
    (by rw [card_reg hF])
  exact ⟨p, ⟨h1, h2⟩⟩


/-- Representatives of the regular line orbits (stated without the dual plane). -/
structure RepsL81 (S : Subgroup (Collineation pl)) (c : P) (a : L) (ℓ : Fin 8 → L) : Prop where
  mem : ∀ j, ℓ j ∈ offPL' pl c a ∧ ℓ j ∉ Lambda pl S c a
  cover : ∀ m ∈ offPL' pl c a, m ∉ Lambda pl S c a → ∃! j, m ∈ orbL S (ℓ j)

lemma lambda_dual_eq : Lambda pl.dual (dualS S) a c = Omega pl S c a := by
  ext q
  simp only [Lambda, Omega, mem_filter]
  refine and_congr Iff.rfl ⟨fun ⟨v, hv, hv1, hvm⟩ => ⟨v.undual, mem_dualS.1 hv,
    fun e => hv1 (congrArg Collineation.dual e), hvm⟩, fun ⟨v, hv, hv1, hvm⟩ =>
    ⟨v.dual, mem_dualS.2 hv, fun e => hv1 (congrArg Collineation.undual e), hvm⟩⟩

lemma orbL_dual_eq (q : P) : orbL (pl := pl.dual) (dualS S) q = orbP S q := by
  ext q'
  simp only [orbL, orbP, mem_filter, mem_univ, true_and]
  exact ⟨fun ⟨h, hh, e⟩ => ⟨h.undual, mem_dualS.1 hh, e⟩,
    fun ⟨h, hh, e⟩ => ⟨h.dual, mem_dualS.2 hh, e⟩⟩

lemma repsL_iff {ℓ : Fin 8 → L} :
    RepsL81 S c a ℓ ↔ Reps81 (pl := pl.dual) (dualS S) a c ℓ := by
  have hreg : ∀ m, m ∈ Reg81 pl.dual (dualS S) a c ↔ m ∈ offPL' pl c a ∧ m ∉ Lambda pl S c a := by
    intro m
    rw [Reg81, mem_filter, ← lambda_eq, ← offPL'_eq]
  constructor
  · rintro ⟨h1, h2⟩
    refine ⟨fun j => (hreg _).2 (h1 j), fun m hm => ?_⟩
    obtain ⟨hm1, hm2⟩ := (hreg m).1 hm
    simpa only [orbL_eq_dual] using h2 m hm1 hm2
  · rintro ⟨h1, h2⟩
    refine ⟨fun j => (hreg _).1 (h1 j), fun m hm1 hm2 => ?_⟩
    simpa only [orbL_eq_dual] using h2 m ((hreg m).2 ⟨hm1, hm2⟩)

lemma reps_dual {p : Fin 8 → P} (hp : Reps81 S c a p) :
    RepsL81 (pl := pl.dual) (dualS S) a c p := by
  have hreg : ∀ q, q ∈ Reg81 pl S c a ↔
      q ∈ offPL' pl.dual a c ∧ q ∉ Lambda pl.dual (dualS S) a c := by
    intro q
    rw [lambda_dual_eq, Reg81, mem_filter]
    exact Iff.rfl
  refine ⟨fun i => (hreg _).1 (hp.mem i), fun m hm1 hm2 => ?_⟩
  simpa only [orbL_dual_eq] using hp.cover m ((hreg m).2 ⟨hm1, hm2⟩)

lemma lambda_mem_of (hF : S81Frame S z c a) {h : Collineation pl} (hh : h ∈ S) {m : L}
    (hm : m ∈ Lambda pl S c a) : h.toL m ∈ Lambda pl S c a := by
  rw [lambda_eq] at hm ⊢
  exact omega_mem_of (dual_frame hF) (h := h.dual) (mem_dualS.2 hh) hm

lemma omega_sub (hq : q ∈ Omega pl S c a) : q ≠ c ∧ ¬ pl.inc q a := by
  simp only [Omega, offPL, mem_filter, mem_univ, true_and] at hq
  exact hq.1

lemma lambda_sub {m : L} (hm : m ∈ Lambda pl S c a) : m ≠ a ∧ ¬ pl.inc c m := by
  simp only [Lambda, offPL', mem_filter, mem_univ, true_and] at hm
  exact hm.1

/-! ## Types of points and lines -/

/-- The type of a point: `P`, on `L`, in `Ω`, or in the regular orbit `R_i`. -/
noncomputable def ptype (pl : ProjectivePlane P L 26) (S : Subgroup (Collineation pl)) (c : P)
    (a : L) (p : Fin 8 → P) (q : P) : Fin 3 ⊕ Fin 8 :=
  if q = c then .inl 0 else if pl.inc q a then .inl 1 else if q ∈ Omega pl S c a then .inl 2
  else if h : ∃ i, q ∈ orbP S (p i) then .inr (Classical.choose h) else .inl 0

lemma orbP_sub_reg (hF : S81Frame S z c a) {p : Fin 8 → P} (hp : Reps81 S c a p) (i : Fin 8) :
    orbP S (p i) ⊆ Reg81 pl S c a := fun q hq => by
  obtain ⟨h, hh, rfl⟩ := mem_orbP.1 hq
  exact reg_mem_of hF hh (hp.mem i)

lemma ptype_spec (hF : S81Frame S z c a) {p : Fin 8 → P} (hp : Reps81 S c a p) (q : P) :
    (ptype pl S c a p q = .inl 0 ↔ q = c) ∧ (ptype pl S c a p q = .inl 1 ↔ pl.inc q a) ∧
      (ptype pl S c a p q = .inl 2 ↔ q ∈ Omega pl S c a) ∧
      ∀ i, (ptype pl S c a p q = .inr i ↔ q ∈ orbP S (p i)) := by
  have hreg : ∀ i, q ∈ orbP S (p i) → (q ≠ c ∧ ¬ pl.inc q a) ∧ q ∉ Omega pl S c a :=
    fun i hi => by
      have := orbP_sub_reg hF hp i hi
      simp only [Reg81, offPL, mem_filter, mem_univ, true_and] at this
      exact this
  unfold ptype
  by_cases h0 : q = c
  · subst h0
    rw [if_pos rfl]
    exact ⟨iff_of_true rfl rfl, iff_of_false (by simp) hF.nonInc,
      iff_of_false (by simp) (fun h => (omega_sub h).1 rfl),
      fun i => iff_of_false (by simp) (fun h => (hreg i h).1.1 rfl)⟩
  rw [if_neg h0]
  by_cases h1 : pl.inc q a
  · rw [if_pos h1]
    exact ⟨iff_of_false (by simp) h0, iff_of_true rfl h1,
      iff_of_false (by simp) (fun h => (omega_sub h).2 h1),
      fun i => iff_of_false (by simp) (fun h => (hreg i h).1.2 h1)⟩
  rw [if_neg h1]
  by_cases h2 : q ∈ Omega pl S c a
  · rw [if_pos h2]
    exact ⟨iff_of_false (by simp) h0, iff_of_false (by simp) h1, iff_of_true rfl h2,
      fun i => iff_of_false (by simp) (fun h => (hreg i h).2 h2)⟩
  rw [if_neg h2]
  have hqR : q ∈ Reg81 pl S c a := by
    simp only [Reg81, offPL, mem_filter, mem_univ, true_and]
    exact ⟨⟨h0, h1⟩, h2⟩
  obtain ⟨i0, hi0, hu⟩ := hp.cover q hqR
  have hex : ∃ i, q ∈ orbP S (p i) := ⟨i0, hi0⟩
  rw [dif_pos hex]
  have hc : Classical.choose hex = i0 := hu _ (Classical.choose_spec hex)
  rw [hc]
  refine ⟨iff_of_false (by simp) h0, iff_of_false (by simp) h1, iff_of_false (by simp) h2,
    fun i => ⟨fun e => ?_, fun h => ?_⟩⟩
  · rw [← Sum.inr.inj e]; exact hi0
  · rw [hu i h]


/-- The type of a line: `L`, through `P`, in `Λ`, or in the regular orbit `T_j`. -/
noncomputable def ltype (pl : ProjectivePlane P L 26) (S : Subgroup (Collineation pl)) (c : P)
    (a : L) (ℓ : Fin 8 → L) (m : L) : Fin 3 ⊕ Fin 8 :=
  ptype pl.dual (dualS S) a c ℓ m

lemma point_cases (hF : S81Frame S z c a) {p : Fin 8 → P} (hp : Reps81 S c a p) (q : P) :
    (q = c ∧ ptype pl S c a p q = .inl 0) ∨ (pl.inc q a ∧ ptype pl S c a p q = .inl 1) ∨
      (q ∈ Omega pl S c a ∧ ptype pl S c a p q = .inl 2) ∨
      ∃ i, q ∈ orbP S (p i) ∧ ptype pl S c a p q = .inr i := by
  have hs := ptype_spec hF hp q
  by_cases h0 : q = c
  · exact Or.inl ⟨h0, hs.1.2 h0⟩
  by_cases h1 : pl.inc q a
  · exact Or.inr (Or.inl ⟨h1, hs.2.1.2 h1⟩)
  by_cases h2 : q ∈ Omega pl S c a
  · exact Or.inr (Or.inr (Or.inl ⟨h2, hs.2.2.1.2 h2⟩))
  obtain ⟨i, hi, -⟩ := hp.cover q (by
    simp only [Reg81, offPL, mem_filter, mem_univ, true_and]
    exact ⟨⟨h0, h1⟩, h2⟩)
  exact Or.inr (Or.inr (Or.inr ⟨i, hi, (hs.2.2.2 i).2 hi⟩))

lemma line_cases (hF : S81Frame S z c a) {ℓ : Fin 8 → L} (hl : RepsL81 S c a ℓ) (m : L) :
    (m = a ∧ ltype pl S c a ℓ m = .inl 0) ∨ (pl.inc c m ∧ ltype pl S c a ℓ m = .inl 1) ∨
      (m ∈ Lambda pl S c a ∧ ltype pl S c a ℓ m = .inl 2) ∨
      ∃ j, m ∈ orbL S (ℓ j) ∧ ltype pl S c a ℓ m = .inr j := by
  rcases point_cases (dual_frame hF) (repsL_iff.1 hl) m with h | h | ⟨h1, h2⟩ | ⟨j, h1, h2⟩
  · exact Or.inl h
  · exact Or.inr (Or.inl h)
  · rw [← lambda_eq] at h1
    exact Or.inr (Or.inr (Or.inl ⟨h1, h2⟩))
  · rw [← orbL_eq_dual] at h1
    exact Or.inr (Or.inr (Or.inr ⟨j, h1, h2⟩))

/-! ## Counts -/

/-- `c_i`: the lines of `Λ` through `p_i`. -/
noncomputable def cc81 (pl : ProjectivePlane P L 26) (S : Subgroup (Collineation pl)) (c : P)
    (a : L) (p : Fin 8 → P) (i : Fin 8) : ℕ :=
  ((Lambda pl S c a).filter fun m => pl.inc (p i) m).card

/-- `w_j = |ℓ_j ∩ Ω|`. -/
noncomputable def ww81 (pl : ProjectivePlane P L 26) (S : Subgroup (Collineation pl)) (c : P)
    (a : L) (ℓ : Fin 8 → L) (j : Fin 8) : ℕ :=
  ((Omega pl S c a).filter fun q => pl.inc q (ℓ j)).card

/-- `A_ij`: the lines of `T_j` through `p_i`. -/
noncomputable def AA81 (pl : ProjectivePlane P L 26) (S : Subgroup (Collineation pl))
    (p : Fin 8 → P) (ℓ : Fin 8 → L) (i j : Fin 8) : ℕ :=
  ((orbL S (ℓ j)).filter fun m => pl.inc (p i) m).card

/-- `a₀ = |f ∩ Ω|`. -/
noncomputable def a081 (pl : ProjectivePlane P L 26) (S : Subgroup (Collineation pl)) (c : P)
    (a : L) (f : L) : ℕ :=
  ((Omega pl S c a).filter fun q => pl.inc q f).card

lemma mem_orbL {m m' : L} : m' ∈ orbL S m ↔ ∃ h ∈ S, h.toL m = m' := by simp [orbL]

lemma orbL_mem_of {m m' : L} (hm : m' ∈ orbL S m) {h : Collineation pl} (hh : h ∈ S) :
    h.toL m' ∈ orbL S m := by
  obtain ⟨k, hk, rfl⟩ := mem_orbL.1 hm
  exact mem_orbL.2 ⟨h * k, S.mul_mem hh hk, rfl⟩

variable {p : Fin 8 → P} {ℓ : Fin 8 → L}

lemma card_R (hF : S81Frame S z c a) (hS : Nat.card S = 81) (hp : Reps81 S c a p) (i : Fin 8) :
    (orbP S (p i)).card = 81 := by
  rw [card_orbP_free (reg_stab hF (hp.mem i)), hS]

lemma card_T (hF : S81Frame S z c a) (hS : Nat.card S = 81) (hl : RepsL81 S c a ℓ) (j : Fin 8) :
    (orbL S (ℓ j)).card = 81 := by
  rw [orbL_eq_dual, card_orbP_free (reg_stab (dual_frame hF) ((repsL_iff.1 hl).mem j)),
    card_dualS, hS]

lemma lam_inv (hF : S81Frame S z c a) : ∀ h ∈ S, ∀ m ∈ Lambda pl S c a, h.toL m ∈ Lambda pl S c a :=
  fun _ hh _ hm => lambda_mem_of hF hh hm

lemma om_inv (hF : S81Frame S z c a) : ∀ h ∈ S, ∀ q ∈ Omega pl S c a, h.toP q ∈ Omega pl S c a :=
  fun _ hh _ hq => omega_mem_of hF hh hq

lemma R_inv (i : Fin 8) : ∀ h ∈ S, ∀ q ∈ orbP S (p i), h.toP q ∈ orbP S (p i) :=
  fun _ hh _ hq => orbP_mem_of hq hh

lemma T_inv (j : Fin 8) : ∀ h ∈ S, ∀ m ∈ orbL S (ℓ j), h.toL m ∈ orbL S (ℓ j) :=
  fun _ hh _ hm => orbL_mem_of hm hh

lemma lam_through_R (hF : S81Frame S z c a) {i : Fin 8} {q : P} (hq : q ∈ orbP S (p i)) :
    ((Lambda pl S c a).filter fun m => pl.inc q m).card = cc81 pl S c a p i := by
  obtain ⟨h, hh, rfl⟩ := mem_orbP.1 hq
  exact card_through_map (lam_inv hF) hh (p i)

lemma T_through_R {i j : Fin 8} {q : P} (hq : q ∈ orbP S (p i)) :
    ((orbL S (ℓ j)).filter fun m => pl.inc q m).card = AA81 pl S p ℓ i j := by
  obtain ⟨h, hh, rfl⟩ := mem_orbP.1 hq
  exact card_through_map (T_inv j) hh (p i)

lemma inter_T {O : Finset P} (hO : ∀ h ∈ S, ∀ q ∈ O, h.toP q ∈ O) {j : Fin 8} {m : L}
    (hm : m ∈ orbL S (ℓ j)) :
    (O.filter fun q => pl.inc q m).card = (O.filter fun q => pl.inc q (ℓ j)).card := by
  obtain ⟨h, hh, rfl⟩ := mem_orbL.1 hm
  exact card_inter_map hO hh (ℓ j)

lemma inter_lam (hF : S81Frame S z c a) (hS : Nat.card S = 81) {O : Finset P}
    (hO : ∀ h ∈ S, ∀ q ∈ O, h.toP q ∈ O) {f m : L} (hf : f ∈ Lambda pl S c a)
    (hm : m ∈ Lambda pl S c a) :
    (O.filter fun q => pl.inc q m).card = (O.filter fun q => pl.inc q f).card := by
  obtain ⟨h, hh, rfl⟩ := lambda_orbit hF hS hf hm
  exact card_inter_map hO hh f

/-- A line of `Λ` meets `R_i` in `3 c_i` points. -/
lemma lam_inter_R (hF : S81Frame S z c a) (hS : Nat.card S = 81) (hp : Reps81 S c a p)
    (i : Fin 8) {m : L} (hm : m ∈ Lambda pl S c a) :
    ((orbP S (p i)).filter fun q => pl.inc q m).card = 3 * cc81 pl S c a p i := by
  have := dc_const (T := Lambda pl S c a) (O := orbP S (p i))
    (fun m' hm' => inter_lam hF hS (R_inv i) hm hm') (fun q hq => lam_through_R hF hq)
  rw [card_lambda hF, card_R hF hS hp] at this
  omega

/-- `|ℓ_j ∩ R_i| = A_ij`. -/
lemma T_inter_R (hF : S81Frame S z c a) (hS : Nat.card S = 81) (hp : Reps81 S c a p)
    (hl : RepsL81 S c a ℓ) (i j : Fin 8) :
    ((orbP S (p i)).filter fun q => pl.inc q (ℓ j)).card = AA81 pl S p ℓ i j := by
  have := dc_const (T := orbL S (ℓ j)) (O := orbP S (p i))
    (fun m hm => inter_T (R_inv i) hm) (fun q hq => T_through_R hq)
  rw [card_T hF hS hl, card_R hF hS hp] at this
  omega

/-- A line through `P` meets `R_i` in `3` points. -/
lemma pencil_inter_R (hF : S81Frame S z c a) (hS : Nat.card S = 81) (hp : Reps81 S c a p)
    (i : Fin 8) {m : L} (hcm : pl.inc c m) :
    ((orbP S (p i)).filter fun q => pl.inc q m).card = 3 := by
  have hconst : ∀ m', pl.inc c m' →
      ((orbP S (p i)).filter fun q => pl.inc q m').card =
        ((orbP S (p i)).filter fun q => pl.inc q m).card := fun m' hm' => by
    obtain ⟨h, hh, e⟩ := (dual_frame hF).trans m m' hcm hm'
    rw [← e]
    exact card_inter_map (S := S) (R_inv i) (h := h.undual) (mem_dualS.1 hh) m
  have := dc_const (T := univ.filter fun m' => pl.inc c m') (O := orbP S (p i)) (y := 1)
    (fun m' hm' => hconst m' (mem_filter.1 hm').2) (fun q hq => by
      rw [filter_filter]
      have hqc : c ≠ q := fun e => by
        have := orbP_sub_reg hF hp i hq
        simp only [Reg81, offPL, mem_filter, mem_univ, true_and] at this
        exact this.1.1 e.symm
      have := pl.card_lines_through c q
      rwa [if_neg hqc] at this)
  rw [pl.card_through c, card_R hF hS hp] at this
  omega

/-- A point of `Ω` lies on `a₀` lines of `Λ`. -/
lemma lam_through_omega (hF : S81Frame S z c a) (hS : Nat.card S = 81) {f : L}
    (hf : f ∈ Lambda pl S c a) {q : P} (hq : q ∈ Omega pl S c a) :
    ((Lambda pl S c a).filter fun m => pl.inc q m).card = a081 pl S c a f := by
  have := dc_const (T := Lambda pl S c a) (O := Omega pl S c a) (x := a081 pl S c a f)
    (fun m hm => inter_lam hF hS (om_inv hF) hf hm) (fun q' hq' => by
      obtain ⟨h, hh, e⟩ := omega_orbit hF hS hq hq'
      rw [← e]
      exact card_through_map (lam_inv hF) hh q)
  rw [card_lambda hF, card_omega hF] at this
  omega


/-! ## The orbit equations (rows) -/

/-- A function on `Fin 3` given by three values. -/
def tri (x y w : ℕ) : Fin 3 → ℕ := fun u => if u = 0 then x else if u = 1 then y else w

@[simp] lemma tri_zero (x y w : ℕ) : tri x y w 0 = x := rfl
@[simp] lemma tri_one (x y w : ℕ) : tri x y w 1 = y := rfl
@[simp] lemma tri_two (x y w : ℕ) : tri x y w 2 = w := rfl

@[simp] lemma dual_inc (m : L) (q : P) : pl.dual.inc m q = pl.inc q m := rfl

lemma filter_and_mem {α : Type*} [Fintype α] (s : Finset α) (r : α → Prop) :
    (univ.filter fun x => r x ∧ x ∈ s) = s.filter r := by
  ext x
  simp [and_comm]

lemma ltype_spec (hF : S81Frame S z c a) (hl : RepsL81 S c a ℓ) (m : L) :
    (ltype pl S c a ℓ m = .inl 0 ↔ m = a) ∧ (ltype pl S c a ℓ m = .inl 1 ↔ pl.inc c m) ∧
      (ltype pl S c a ℓ m = .inl 2 ↔ m ∈ Lambda pl S c a) ∧
      ∀ j, (ltype pl S c a ℓ m = .inr j ↔ m ∈ orbL S (ℓ j)) := by
  have h := ptype_spec (dual_frame hF) (repsL_iff.1 hl) m
  rw [← lambda_eq] at h
  simp only [← orbL_eq_dual] at h
  exact h

lemma reg_facts (hF : S81Frame S z c a) (hp : Reps81 S c a p) (i : Fin 8) {q : P}
    (hq : q ∈ orbP S (p i)) : q ≠ c ∧ ¬ pl.inc q a ∧ q ∉ Omega pl S c a := by
  have := orbP_sub_reg hF hp i hq
  simp only [Reg81, offPL, mem_filter, mem_univ, true_and] at this
  exact ⟨this.1.1, this.1.2, this.2⟩

lemma mem_R_iff (hp : Reps81 S c a p) (i k : Fin 8) : p i ∈ orbP S (p k) ↔ i = k := by
  constructor
  · intro h
    obtain ⟨i0, -, hu⟩ := hp.cover (p i) (hp.mem i)
    exact (hu i (mem_orbP_self _)).trans (hu k h).symm
  · rintro rfl
    exact mem_orbP_self _

/-- Lines through `p_i` by type. -/
lemma nb_vals (hF : S81Frame S z c a) (hp : Reps81 S c a p) (hl : RepsL81 S c a ℓ) (i : Fin 8) :
    (univ.filter fun m => pl.inc (p i) m ∧ ltype pl S c a ℓ m = .inl 0).card = 0 ∧
    (univ.filter fun m => pl.inc (p i) m ∧ ltype pl S c a ℓ m = .inl 1).card = 1 ∧
    (univ.filter fun m => pl.inc (p i) m ∧ ltype pl S c a ℓ m = .inl 2).card =
      cc81 pl S c a p i ∧
    ∀ j, (univ.filter fun m => pl.inc (p i) m ∧ ltype pl S c a ℓ m = .inr j).card =
      AA81 pl S p ℓ i j := by
  have hr := reg_facts hF hp i (mem_orbP_self (p i))
  refine ⟨?_, ?_, ?_, fun j => ?_⟩
  · refine card_eq_zero.2 (filter_eq_empty_iff.2 fun m _ h => ?_)
    have := (ltype_spec hF hl m).1.1 h.2
    subst this
    exact hr.2.1 h.1
  · rw [filter_congr (fun m _ => and_congr_right' (ltype_spec hF hl m).2.1)]
    have := pl.card_lines_through (p i) c
    rwa [if_neg hr.1] at this
  · rw [filter_congr (fun m _ => and_congr_right' (ltype_spec hF hl m).2.2.1), filter_and_mem]
    rfl
  · rw [filter_congr (fun m _ => and_congr_right' ((ltype_spec hF hl m).2.2.2 j)),
      filter_and_mem]
    rfl

/-- Points of `f ∈ Λ` by type. -/
lemma np_vals (hF : S81Frame S z c a) (hS : Nat.card S = 81) (hp : Reps81 S c a p) {f : L}
    (hf : f ∈ Lambda pl S c a) :
    (univ.filter fun q => pl.inc q f ∧ ptype pl S c a p q = .inl 0).card = 0 ∧
    (univ.filter fun q => pl.inc q f ∧ ptype pl S c a p q = .inl 1).card = 1 ∧
    (univ.filter fun q => pl.inc q f ∧ ptype pl S c a p q = .inl 2).card = a081 pl S c a f ∧
    ∀ i, (univ.filter fun q => pl.inc q f ∧ ptype pl S c a p q = .inr i).card =
      3 * cc81 pl S c a p i := by
  have hfl := lambda_sub hf
  refine ⟨?_, ?_, ?_, fun i => ?_⟩
  · refine card_eq_zero.2 (filter_eq_empty_iff.2 fun q _ h => ?_)
    have := (ptype_spec hF hp q).1.1 h.2
    subst this
    exact hfl.2 h.1
  · rw [filter_congr (fun q _ => and_congr_right' (ptype_spec hF hp q).2.1)]
    have := pl.card_points_on f a
    rwa [if_neg hfl.1] at this
  · rw [filter_congr (fun q _ => and_congr_right' (ptype_spec hF hp q).2.2.1), filter_and_mem]
    rfl
  · rw [filter_congr (fun q _ => and_congr_right' ((ptype_spec hF hp q).2.2.2 i)),
      filter_and_mem]
    exact lam_inter_R hF hS hp i hf

/-- Equation (4.1) (`ProjectivePlane.orbit_equation`) with a `DecidableEq` index type. -/
theorem orbit_eq' {X Y : Type*} [Fintype X] [Fintype Y] (pl' : ProjectivePlane X Y 26)
    {ι : Type*} [Fintype ι] [DecidableEq ι] (cls : Y → ι) (f : ι → ℕ) (O' : Finset X)
    (ha : ∀ ℓ, (O'.filter fun q => pl'.inc q ℓ).card = f (cls ℓ)) (p : X) :
    ∑ i, (univ.filter fun ℓ => pl'.inc p ℓ ∧ cls ℓ = i).card * f i =
      O'.card + if p ∈ O' then 26 else 0 := by
  rw [← pl'.sum_card_inter p O', ← Finset.sum_fiberwise (univ.filter fun ℓ => pl'.inc p ℓ) cls]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Finset.card_eq_sum_ones, Finset.sum_mul, one_mul, Finset.filter_filter]
  refine Finset.sum_congr rfl fun ℓ hℓ => ?_
  rw [ha, (Finset.mem_filter.1 hℓ).2.2]

theorem row_eq3 (hF : S81Frame S z c a) (hp : Reps81 S c a p) (hl : RepsL81 S c a ℓ)
    (i : Fin 8) : 1 + cc81 pl S c a p i + ∑ j, AA81 pl S p ℓ i j = 27 := by
  have h := card_eq_sum_card_fiberwise (f := ltype pl S c a ℓ)
    (s := univ.filter fun m => pl.inc (p i) m) (t := univ) (fun _ _ => mem_univ _)
  rw [pl.card_through] at h
  simp only [filter_filter] at h
  rw [Fintype.sum_sum_type, Fin.sum_univ_three] at h
  obtain ⟨h0, h1, h2, h3⟩ := nb_vals hF hp hl i
  simp only [h0, h1, h2, h3] at h
  omega

theorem row_eq4 (hF : S81Frame S z c a) (hS : Nat.card S = 81) (hp : Reps81 S c a p)
    (hl : RepsL81 S c a ℓ) {f : L} (hf : f ∈ Lambda pl S c a) (i : Fin 8) :
    1 + cc81 pl S c a p i * a081 pl S c a f + ∑ j, AA81 pl S p ℓ i j * ww81 pl S c a ℓ j = 27 := by
  have h := orbit_eq' pl (ltype pl S c a ℓ) (Sum.elim (tri 0 1 (a081 pl S c a f))
    (ww81 pl S c a ℓ)) (Omega pl S c a) (fun m => by
      rcases line_cases hF hl m with ⟨rfl, ht⟩ | ⟨hcm, ht⟩ | ⟨hm, ht⟩ | ⟨j, hj, ht⟩ <;>
        rw [ht] <;> simp only [Sum.elim_inl, Sum.elim_inr, tri_zero, tri_one, tri_two]
      · exact card_eq_zero.2 (filter_eq_empty_iff.2 fun q hq => (omega_sub hq).2)
      · exact omega_on_pencil hF hcm (fun e => hF.nonInc (e ▸ hcm))
      · exact inter_lam hF hS (om_inv hF) hf hm
      · exact inter_T (om_inv hF) hj) (p i)
  rw [Fintype.sum_sum_type, Fin.sum_univ_three, card_omega hF,
    if_neg (reg_facts hF hp i (mem_orbP_self _)).2.2] at h
  obtain ⟨h0, h1, h2, h3⟩ := nb_vals hF hp hl i
  simp only [Sum.elim_inl, Sum.elim_inr, tri_zero, tri_one, tri_two] at h
  simp only [h0, h1, h2, h3] at h
  omega

theorem row_eq5 (hF : S81Frame S z c a) (hS : Nat.card S = 81) (hp : Reps81 S c a p)
    (hl : RepsL81 S c a ℓ) (i k : Fin 8) :
    3 + cc81 pl S c a p i * (3 * cc81 pl S c a p k) +
      ∑ j, AA81 pl S p ℓ i j * AA81 pl S p ℓ k j = 81 + if i = k then 26 else 0 := by
  have h := orbit_eq' pl (ltype pl S c a ℓ) (Sum.elim (tri 0 3 (3 * cc81 pl S c a p k))
    (fun j => AA81 pl S p ℓ k j)) (orbP S (p k)) (fun m => by
      rcases line_cases hF hl m with ⟨rfl, ht⟩ | ⟨hcm, ht⟩ | ⟨hm, ht⟩ | ⟨j, hj, ht⟩ <;>
        rw [ht] <;> simp only [Sum.elim_inl, Sum.elim_inr, tri_zero, tri_one, tri_two]
      · exact card_eq_zero.2 (filter_eq_empty_iff.2 fun q hq => (reg_facts hF hp k hq).2.1)
      · exact pencil_inter_R hF hS hp k hcm
      · exact lam_inter_R hF hS hp k hm
      · rw [inter_T (R_inv k) hj]
        exact T_inter_R hF hS hp hl k j) (p i)
  rw [Fintype.sum_sum_type, Fin.sum_univ_three, card_R hF hS hp] at h
  obtain ⟨h0, h1, h2, h3⟩ := nb_vals hF hp hl i
  simp only [Sum.elim_inl, Sum.elim_inr, tri_zero, tri_one, tri_two] at h
  simp only [h0, h1, h2, h3] at h
  by_cases hik : i = k
  · rw [if_pos hik]; rw [if_pos ((mem_R_iff hp i k).2 hik)] at h; omega
  · rw [if_neg hik]; rw [if_neg (fun h' => hik ((mem_R_iff hp i k).1 h'))] at h; omega

theorem row_eq1 (hF : S81Frame S z c a) (hS : Nat.card S = 81) (hp : Reps81 S c a p) {f : L}
    (hf : f ∈ Lambda pl S c a) : 1 + a081 pl S c a f + ∑ i, 3 * cc81 pl S c a p i = 27 := by
  have h := card_eq_sum_card_fiberwise (f := ptype pl S c a p)
    (s := univ.filter fun q => pl.inc q f) (t := univ) (fun _ _ => mem_univ _)
  rw [pl.card_on_line] at h
  simp only [filter_filter] at h
  rw [Fintype.sum_sum_type, Fin.sum_univ_three] at h
  obtain ⟨h0, h1, h2, h3⟩ := np_vals hF hS hp hf
  simp only [h0, h1, h2, h3] at h
  omega

theorem row_eq2 (hF : S81Frame S z c a) (hS : Nat.card S = 81) (hp : Reps81 S c a p) {f : L}
    (hf : f ∈ Lambda pl S c a) :
    1 + a081 pl S c a f * a081 pl S c a f + ∑ i, 3 * cc81 pl S c a p i * cc81 pl S c a p i =
      53 := by
  have h := orbit_eq' pl.dual (ptype pl S c a p) (Sum.elim (tri 0 1 (a081 pl S c a f))
    (cc81 pl S c a p)) (Lambda pl S c a) (fun q => by
      simp only [dual_inc]
      rcases point_cases hF hp q with ⟨rfl, ht⟩ | ⟨hqa, ht⟩ | ⟨hq, ht⟩ | ⟨i, hi, ht⟩ <;>
        rw [ht] <;> simp only [Sum.elim_inl, Sum.elim_inr, tri_zero, tri_one, tri_two]
      · exact card_eq_zero.2 (filter_eq_empty_iff.2 fun m hm => (lambda_sub hm).2)
      · exact lambda_on_point hF hqa
      · exact lam_through_omega hF hS hf hq
      · exact lam_through_R hF hi) f
  rw [Fintype.sum_sum_type, Fin.sum_univ_three, card_lambda hF, if_pos hf] at h
  obtain ⟨h0, h1, h2, h3⟩ := np_vals hF hS hp hf
  have h0' : (univ.filter fun q => pl.dual.inc f q ∧ ptype pl S c a p q = .inl 0).card = 0 := h0
  have h1' : (univ.filter fun q => pl.dual.inc f q ∧ ptype pl S c a p q = .inl 1).card = 1 := h1
  have h2' : (univ.filter fun q => pl.dual.inc f q ∧ ptype pl S c a p q = .inl 2).card =
    a081 pl S c a f := h2
  have h3' : ∀ i, (univ.filter fun q => pl.dual.inc f q ∧ ptype pl S c a p q = .inr i).card =
    3 * cc81 pl S c a p i := h3
  simp only [Sum.elim_inl, Sum.elim_inr, tri_zero, tri_one, tri_two] at h
  simp only [h0', h1', h2', h3'] at h
  omega

/-! ## Columns, by duality -/

lemma cc_dual (j : Fin 8) : cc81 pl.dual (dualS S) a c ℓ j = ww81 pl S c a ℓ j := by
  unfold cc81 ww81
  rw [lambda_dual_eq]
  rfl

lemma ww_dual (i : Fin 8) : ww81 pl.dual (dualS S) a c p i = cc81 pl S c a p i := by
  unfold cc81 ww81
  rw [← lambda_eq]
  rfl

lemma AA_dual (hF : S81Frame S z c a) (hS : Nat.card S = 81) (hp : Reps81 S c a p)
    (hl : RepsL81 S c a ℓ) (j i : Fin 8) : AA81 pl.dual (dualS S) ℓ p j i = AA81 pl S p ℓ i j := by
  unfold AA81
  rw [orbL_dual_eq]
  exact T_inter_R hF hS hp hl i j

lemma a0_dual (hF : S81Frame S z c a) (hS : Nat.card S = 81) {f : L} (hf : f ∈ Lambda pl S c a)
    {q : P} (hq : q ∈ Omega pl S c a) : a081 pl.dual (dualS S) a c q = a081 pl S c a f := by
  unfold a081
  rw [← lambda_eq]
  exact lam_through_omega hF hS hf hq

/-- All ten orbit equations (4.1) in `ℕ`, rows and columns. -/
theorem orbit_eqs_nat (hF : S81Frame S z c a) (hS : Nat.card S = 81) (hp : Reps81 S c a p)
    (hl : RepsL81 S c a ℓ) {f : L} (hf : f ∈ Lambda pl S c a) :
    let cc := cc81 pl S c a p
    let ww := ww81 pl S c a ℓ
    let A := AA81 pl S p ℓ
    let a0 := a081 pl S c a f
    1 + a0 + ∑ i, 3 * cc i = 27 ∧ 1 + a0 * a0 + ∑ i, 3 * cc i * cc i = 53 ∧
    (∀ i, 1 + cc i + ∑ j, A i j = 27) ∧ (∀ i, 1 + cc i * a0 + ∑ j, A i j * ww j = 27) ∧
    (∀ i k, 3 + cc i * (3 * cc k) + ∑ j, A i j * A k j = 81 + if i = k then 26 else 0) ∧
    1 + a0 + ∑ j, 3 * ww j = 27 ∧ 1 + a0 * a0 + ∑ j, 3 * ww j * ww j = 53 ∧
    (∀ j, 1 + ww j + ∑ i, A i j = 27) ∧ (∀ j, 1 + ww j * a0 + ∑ i, A i j * cc i = 27) ∧
    (∀ j l, 3 + ww j * (3 * ww l) + ∑ i, A i j * A i l = 81 + if j = l then 26 else 0) := by
  intro cc ww A a0
  have hFd := dual_frame hF
  have hSd : Nat.card (dualS S) = 81 := (card_dualS S).trans hS
  have hpd := repsL_iff.1 hl
  have hld := reps_dual hp
  obtain ⟨ω, hω⟩ := Finset.card_pos.1 (by rw [card_omega hF]; norm_num :
    0 < (Omega pl S c a).card)
  have hωd : ω ∈ Lambda pl.dual (dualS S) a c := by rw [lambda_dual_eq]; exact hω
  have ha := a0_dual hF hS hf hω
  refine ⟨row_eq1 hF hS hp hf, row_eq2 hF hS hp hf, row_eq3 hF hp hl, row_eq4 hF hS hp hl hf,
    row_eq5 hF hS hp hl, ?_, ?_, fun j => ?_, fun j => ?_, fun j l => ?_⟩
  · have h := row_eq1 hFd hSd hpd hωd
    simp only [cc_dual, ha] at h
    exact h
  · have h := row_eq2 hFd hSd hpd hωd
    simp only [cc_dual, ha] at h
    exact h
  · have h := row_eq3 hFd hpd hld j
    simp only [cc_dual, AA_dual hF hS hp hl] at h
    exact h
  · have h := row_eq4 hFd hSd hpd hld hωd j
    simp only [cc_dual, ww_dual, AA_dual hF hS hp hl, ha] at h
    exact h
  · have h := row_eq5 hFd hSd hpd hld j l
    simp only [cc_dual, AA_dual hF hS hp hl] at h
    exact h

/-- `a₀ ∈ {2, 5}`. -/
theorem a0_two_or_five (hF : S81Frame S z c a) (hS : Nat.card S = 81) (hp : Reps81 S c a p)
    {f : L} (hf : f ∈ Lambda pl S c a) : a081 pl S c a f = 2 ∨ a081 pl S c a f = 5 := by
  have h2 := row_eq2 hF hS hp hf
  have h3 := a0_mod3 hF hf
  set n := a081 pl S c a f with hn
  have h3' : n % 3 = 2 := h3
  have h7 : n ≤ 7 := by
    by_contra hc
    have : 8 * 8 ≤ n * n := Nat.mul_le_mul (by omega) (by omega)
    omega
  interval_cases n <;> omega

/-- **Section 5.1, orbit equations.** With representatives of the regular orbits, the counted
`c`, `w`, `A` and `a₀` satisfy `S81.OrbitEqs`. -/
theorem orbit_eqs (hF : S81Frame S z c a) (hS : Nat.card S = 81) (hp : Reps81 S c a p)
    (hl : RepsL81 S c a ℓ) :
    ∃ x : S81.Data, S81.OrbitEqs x ∧ x.c = cc81 pl S c a p ∧ x.w = ww81 pl S c a ℓ ∧
      x.A = AA81 pl S p ℓ ∧ ∀ f ∈ Lambda pl S c a, (a081 pl S c a f : ℤ) = S81.a0 x.cyc := by
  obtain ⟨f, hf⟩ := Finset.card_pos.1 (by rw [card_lambda hF]; norm_num :
    0 < (Lambda pl S c a).card)
  set n := a081 pl S c a f with hn
  have h25 := a0_two_or_five hF hS hp hf
  rw [← hn] at h25
  have hcyc : (n : ℤ) = S81.a0 (decide (n = 5)) := by
    rcases h25 with h | h <;> simp [S81.a0, h]
  refine ⟨⟨decide (n = 5), cc81 pl S c a p, ww81 pl S c a ℓ, AA81 pl S p ℓ, fun _ _ => 0,
    fun _ _ => 0, fun _ _ _ => 0, fun _ _ _ _ => 0⟩, ?_, rfl, rfl, rfl, fun f' hf' => ?_⟩
  · obtain ⟨e1, e2, e3, e4, e5, e6, e7, e8, e9, e10⟩ := orbit_eqs_nat hF hS hp hl hf
    simp only [S81.OrbitEqs, ← hcyc, S81.ind]
    rw [← hn] at e1 e2 e4 e6 e7 e9
    have sq : ∀ u : Fin 8 → ℕ, ∑ i, ((u i : ℕ) : ℤ) ^ 2 = ∑ i, ((u i : ℤ) * (u i : ℤ)) :=
      fun u => sum_congr rfl fun i _ => by ring
    refine ⟨?_, ?_, fun i => ?_, fun i => ?_, fun i k => ?_, ?_, ?_, fun j => ?_, fun j => ?_,
      fun j l => ?_⟩
    · have := congrArg (fun m : ℕ => (m : ℤ)) e1
      push_cast at this
      rw [Finset.mul_sum]
      linear_combination this
    · have := congrArg (fun m : ℕ => (m : ℤ)) e2
      push_cast at this
      rw [sq, Finset.mul_sum]
      have e : ∑ i, (3 : ℤ) * ((cc81 pl S c a p i : ℤ) * (cc81 pl S c a p i : ℤ)) =
          ∑ i, 3 * (cc81 pl S c a p i : ℤ) * (cc81 pl S c a p i : ℤ) :=
        sum_congr rfl fun i _ => by ring
      rw [e]
      linear_combination this
    · have := congrArg (fun m : ℕ => (m : ℤ)) (e3 i)
      push_cast at this
      linear_combination this
    · have := congrArg (fun m : ℕ => (m : ℤ)) (e4 i)
      push_cast at this
      linear_combination this
    · have := congrArg (fun m : ℕ => (m : ℤ)) (e5 i k)
      push_cast at this
      by_cases hik : i = k
      · simp only [hik, if_true] at this ⊢
        subst hik
        linear_combination this
      · simp only [hik, if_false] at this ⊢
        linear_combination this
    · have := congrArg (fun m : ℕ => (m : ℤ)) e6
      push_cast at this
      rw [Finset.mul_sum]
      linear_combination this
    · have := congrArg (fun m : ℕ => (m : ℤ)) e7
      push_cast at this
      rw [sq, Finset.mul_sum]
      have e : ∑ j, (3 : ℤ) * ((ww81 pl S c a ℓ j : ℤ) * (ww81 pl S c a ℓ j : ℤ)) =
          ∑ j, 3 * (ww81 pl S c a ℓ j : ℤ) * (ww81 pl S c a ℓ j : ℤ) :=
        sum_congr rfl fun j _ => by ring
      rw [e]
      linear_combination this
    · have := congrArg (fun m : ℕ => (m : ℤ)) (e8 j)
      push_cast at this
      linear_combination this
    · have := congrArg (fun m : ℕ => (m : ℤ)) (e9 j)
      push_cast at this
      linear_combination this
    · have := congrArg (fun m : ℕ => (m : ℤ)) (e10 j l)
      push_cast at this
      by_cases hjl : j = l
      · simp only [hjl, if_true] at this ⊢
        subst hjl
        linear_combination this
      · simp only [hjl, if_false] at this ⊢
        linear_combination this
  · have : a081 pl S c a f' = n := inter_lam hF hS (om_inv hF) hf hf'
    rw [this, hcyc]

end frame

/-! ## The hypothesis with the orbit equations proved -/

/-- `Reduction81'''` where the hand argument also receives representatives `p`, `ℓ` of the
regular orbits and the orbit data `x` (`c`, `w`, `A`, `a₀` as counted) satisfying `OrbitEqs`; it
must only supply the `N`-data (`NEqs`) and `𝐗`, keeping `cyc`, `c`, `w`, `A`. -/
def Reduction81R (pl : ProjectivePlane P L 26) : Prop :=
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
    (∀ x (hxS : x ∈ S), orderOf x = 3 → x.IsFano →
      ∃ N : Subgroup S, N.Normal ∧ Nat.card N = 27 ∧ commutator S ≤ N ∧
        ∀ v (hvS : v ∈ S), v.IsFano → (⟨v, hvS⟩ : S) ∈ N) →
    (∀ m, pl.inc c m → m ≠ a → ((Omega pl S c a).filter fun q => pl.inc q m).card = 1) →
    (Lambda pl S c a).card = 27 →
    (∀ m ∈ Lambda pl S c a, ∀ m' ∈ Lambda pl S c a, ∃ h ∈ S, h.toL m = m') →
    (∀ m ∈ offPL' pl c a, m ∉ Lambda pl S c a → S ⊓ stabL pl m = ⊥) →
    (∀ R, pl.inc R a → ((Lambda pl S c a).filter fun m => pl.inc R m).card = 1) →
    ∀ p ℓ, Reps81 S c a p → RepsL81 S c a ℓ →
    ∀ x : S81.Data, S81.OrbitEqs x → x.c = cc81 pl S c a p → x.w = ww81 pl S c a ℓ →
    x.A = AA81 pl S p ℓ → (∀ f ∈ Lambda pl S c a, (a081 pl S c a f : ℤ) = S81.a0 x.cyc) →
    ∃ y : S81.Data, y.cyc = x.cyc ∧ y.c = x.c ∧ y.w = x.w ∧ y.A = x.A ∧ S81.NEqs y ∧
      ∃ cf : Fin 8 × ZMod 3 → Fin 8 × ZMod 3 → ZMod 3 → ℕ,
        (∀ i t j d e, cf (i, t + 1) (j, d + 1) e = cf (i, t) (j, d) e) ∧
        (∀ i j d, ∑ e, cf (i, 0) (j, d) e = y.b i j d) ∧
        ∀ a a' : Fin 8 × ZMod 3, ∑ b, (∑ e, (cf a b e : ℂ) * S81.ω ^ e.val) *
          star (∑ e, (cf a' b e : ℂ) * S81.ω ^ e.val) = if a = a' then 26 else 0

theorem reduction81'''_of_R (h : Reduction81R pl) : Reduction81''' pl := by
  intro S hS z c a hF h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 h12 h13 h14 _
  obtain ⟨p, hp⟩ := exists_reps81 hF hS
  obtain ⟨ℓ, hℓ⟩ := exists_reps81 (dual_frame hF) ((card_dualS S).trans hS)
  have hl : RepsL81 S c a ℓ := repsL_iff.2 hℓ
  obtain ⟨x, hx, hxc, hxw, hxA, hxa⟩ := orbit_eqs hF hS hp hl
  obtain ⟨y, hyc, hyc', hyw, hyA, hN, cf, hcf⟩ :=
    h S hS z c a hF h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 h12 h13 h14 p ℓ hp hl x hx hxc hxw hxA hxa
  refine ⟨y, ?_, hN, cf, hcf⟩
  unfold S81.OrbitEqs
  rw [hyc, hyc', hyw, hyA]
  exact hx

/-- **Theorem 1.5** from Cigić's results, the two computations and `Reduction81R`. -/
theorem theorem_1_5_R (hC : Cigic pl) (hR81 : Reduction81R pl) (hc81 : Computation81)
    (hc75 : Computation75) :
    (∃ a ≤ 3, Nat.card (Collineation pl) = 3 ^ a) ∨
      Nat.card (Collineation pl) = 5 ∨ Nat.card (Collineation pl) = 25 ∨
      Nat.card (Collineation pl) = 13 ∨
      (Nat.card (Collineation pl) = 15 ∧ IsCyclic (Collineation pl)) ∨
      (Nat.card (Collineation pl) = 39 ∧ ¬ ∀ x y : Collineation pl, Commute x y) ∨
      (Nat.card (Collineation pl) = 75 ∧ (¬ ∀ x y : Collineation pl, Commute x y) ∧
        ∀ ρ : Collineation pl, orderOf ρ = 3 → ¬ IsTypeA7 ⊤ ρ) :=
  theorem_1_5'''' hC (reduction81'''_of_R hR81) hc81 hc75

end Order26
