import Order26.Phi81

/-!
# Duality and Lemma 5.1 (4) for lines

* `ProjectivePlane.dual`: points and lines swapped; `Collineation.dualEquiv`: the collineation
  group of `pl` is isomorphic to that of `pl.dual` (`σ ↦ σ.dual` swaps `toP`, `toL`).
* `dual_frame`: an `S81Frame S z c a` gives an `S81Frame` of the image of `S` in the dual plane,
  with `c` and `a` swapped. So every result of `Lemma51.lean` holds for lines.
* `Lambda pl S c a` (`Λ`): the lines `≠ L` not through `P` with a non-trivial stabiliser.
  `card_lambda` (`|Λ| = 27`), `lambda_orbit` (one orbit), `regular_lines` (648 lines in regular
  orbits), `lambda_on_point` (every point of `L` lies on exactly one line of `Λ`).
* `a0_mod3`: for `f ∈ Λ`, `a₀ = |f ∩ Ω| ≡ 2 (mod 3)`.
-/

open Finset
open scoped Classical

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

namespace Order26

section general

variable {P L : Type*} [Fintype P] [Fintype L] {n : ℕ}

/-- The dual plane: lines become points. -/
def ProjectivePlane.dual (pl : ProjectivePlane P L n) : ProjectivePlane L P n where
  inc ℓ x := pl.inc x ℓ
  line_through ℓ m h := pl.point_on ℓ m h
  point_on x y h := pl.line_through x y h
  card_on_line x := pl.card_through x
  card_through ℓ := pl.card_on_line ℓ
  card_points := pl.card_lines
  card_lines := pl.card_points

namespace Collineation

variable {pl : ProjectivePlane P L n}

/-- The dual collineation. -/
def dual (σ : Collineation pl) : Collineation pl.dual := ⟨σ.toL, σ.toP, fun ℓ x => σ.inc_iff x ℓ⟩

/-- Back from the dual plane. -/
def undual (τ : Collineation pl.dual) : Collineation pl := ⟨τ.toL, τ.toP, fun x ℓ => τ.inc_iff ℓ x⟩

/-- The collineation groups of `pl` and `pl.dual` are isomorphic. -/
def dualEquiv : Collineation pl ≃* Collineation pl.dual where
  toFun := dual
  invFun := undual
  left_inv _ := rfl
  right_inv _ := rfl
  map_mul' _ _ := rfl

@[simp] lemma dualEquiv_apply (σ : Collineation pl) : dualEquiv σ = σ.dual := rfl
lemma dual_toP (σ : Collineation pl) : σ.dual.toP = σ.toL := rfl
lemma dual_toL (σ : Collineation pl) : σ.dual.toL = σ.toP := rfl
lemma dual_fixedPts (σ : Collineation pl) : σ.dual.fixedPts = σ.fixedLines := rfl
lemma dual_fixedLines (σ : Collineation pl) : σ.dual.fixedLines = σ.fixedPts := rfl

lemma orderOf_dual (σ : Collineation pl) : orderOf σ.dual = orderOf σ :=
  orderOf_injective (dualEquiv (pl := pl)).toMonoidHom dualEquiv.injective σ

end Collineation

end general

variable {P L : Type*} [Fintype P] [Fintype L] {pl : ProjectivePlane P L 26}

open Collineation

/-- A Fano element is a Fano element of the dual plane. -/
lemma isFano_dual {σ : Collineation pl} (hσ : σ.IsFano) : σ.dual.IsFano := by
  obtain ⟨T, sub, hsub⟩ := hσ
  have hT : σ.fixedLines = T := fano_fixedLines ⟨sub, hsub⟩
  refine ⟨σ.fixedPts, ?_⟩
  rw [dual_fixedPts, hT]
  exact ⟨sub.dual, fun ℓ x => hsub x ℓ⟩

/-- The image of a subgroup in the collineation group of the dual plane. -/
def dualS (K : Subgroup (Collineation pl)) : Subgroup (Collineation pl.dual) :=
  K.map (dualEquiv (pl := pl)).toMonoidHom

lemma mem_dualS {K : Subgroup (Collineation pl)} {τ : Collineation pl.dual} :
    τ ∈ dualS K ↔ τ.undual ∈ K := by
  constructor
  · rintro ⟨x, hx, rfl⟩
    exact hx
  · intro h
    exact ⟨_, h, rfl⟩

lemma card_dualS (K : Subgroup (Collineation pl)) : Nat.card (dualS K) = Nat.card K :=
  Subgroup.card_map_of_injective dualEquiv.injective

lemma inf_stab_dual (K : Subgroup (Collineation pl)) (m : L) :
    dualS K ⊓ stab pl.dual m = dualS (K ⊓ stabL pl m) := by
  ext τ
  rw [Subgroup.mem_inf, mem_dualS, mem_dualS, Subgroup.mem_inf]
  exact Iff.rfl

lemma inf_stabL_dual (K : Subgroup (Collineation pl)) (x : P) :
    dualS K ⊓ stabL pl.dual x = dualS (K ⊓ stab pl x) := by
  ext τ
  rw [Subgroup.mem_inf, mem_dualS, mem_dualS, Subgroup.mem_inf]
  exact Iff.rfl

section frame

variable {S : Subgroup (Collineation pl)} {z : Collineation pl} {c : P} {a : L}

/-- A line through `P` meets `L` in a point `R`, and `S`-elements fix the line iff they fix `R`. -/
lemma meet_a (hF : S81Frame S z c a) {m : L} (hcm : pl.inc c m) :
    ∃ R, pl.inc R m ∧ pl.inc R a ∧ c ≠ R ∧ ∀ h ∈ S, (h.toL m = m ↔ h.toP R = R) := by
  have hma : m ≠ a := fun h => hF.nonInc (h ▸ hcm)
  obtain ⟨R, ⟨hRm, hRa⟩, -⟩ := pl.point_on m a hma
  have hcR : c ≠ R := fun h => hF.nonInc (h ▸ hRa)
  refine ⟨R, hRm, hRa, hcR, fun h hh => ⟨fun hhm => ?_, fun hhR => ?_⟩⟩
  · exact fixed_point_of_fixed_lines h hhm (hF.fixa h hh) hma hRm hRa
  · exact fixed_line_of_fixed_points h (hF.fixc h hh) hhR hcR hcm hRm

lemma inf_stabL_eq (hF : S81Frame S z c a) {m : L} {R : P}
    (hR : ∀ h ∈ S, (h.toL m = m ↔ h.toP R = R)) : S ⊓ stabL pl m = S ⊓ stab pl R := by
  ext h
  rw [Subgroup.mem_inf, Subgroup.mem_inf, mem_stabL, mem_stab]
  exact ⟨fun ⟨h1, h2⟩ => ⟨h1, (hR h h1).1 h2⟩, fun ⟨h1, h2⟩ => ⟨h1, (hR h h1).2 h2⟩⟩

/-- **Duality.** The frame of `S` gives a frame of `S` acting on the dual plane. -/
theorem dual_frame (hF : S81Frame S z c a) : S81Frame (dualS S) z.dual a c where
  mem := mem_dualS.2 hF.mem
  order := (orderOf_dual z).trans hF.order
  central h hh := (hF.central _ (mem_dualS.1 hh)).map (dualEquiv (pl := pl))
  nonInc := hF.nonInc
  fixP := (dual_fixedPts z).trans hF.fixL
  fixL := (dual_fixedLines z).trans hF.fixP
  fixc h hh := hF.fixa _ (mem_dualS.1 hh)
  fixa h hh := hF.fixc _ (mem_dualS.1 hh)
  trans m m' hm hm' := by
    obtain ⟨R, hRm, hRa, -, -⟩ := meet_a hF hm
    obtain ⟨R', hR'm', hR'a, hcR', -⟩ := meet_a hF hm'
    obtain ⟨h, hhS, hhR⟩ := hF.trans R R' hRa hR'a
    obtain ⟨ℓ, -, hu⟩ := pl.line_through c R' hcR'
    have e1 := hu (h.toL m) ⟨by have := (h.inc_iff c m).2 hm; rwa [hF.fixc h hhS] at this,
      by have := (h.inc_iff R m).2 hRm; rwa [hhR] at this⟩
    have e2 := hu m' ⟨hm', hR'm'⟩
    exact ⟨h.dual, mem_dualS.2 hhS, e1.trans e2.symm⟩
  stab3 m hm := by
    obtain ⟨R, -, hRa, -, hR⟩ := meet_a hF hm
    rw [inf_stab_dual, card_dualS, inf_stabL_eq hF hR]
    exact hF.stab3 R hRa
  stabFano m hm v hv hv3 := by
    obtain ⟨R, -, hRa, -, hR⟩ := meet_a hF hm
    rw [inf_stab_dual, mem_dualS, inf_stabL_eq hF hR] at hv
    exact isFano_dual (hF.stabFano R hRa _ hv ((orderOf_dual v.undual).symm.trans hv3))
  types v hv hv3 := by
    rcases hF.types _ (mem_dualS.1 hv) ((orderOf_dual v.undual).symm.trans hv3) with
      ⟨h1, h2⟩ | ⟨hf, h1, h2⟩
    · exact Or.inl ⟨h2, h1⟩
    · exact Or.inr ⟨isFano_dual hf, h2, h1⟩
  stabP q hq := by
    obtain ⟨h1, h2⟩ := hF.stabLine q hq
    rw [inf_stab_dual, card_dualS]
    refine ⟨h1, fun v hv hv3 => ?_⟩
    rw [mem_dualS] at hv
    exact isFano_dual (h2 _ hv ((orderOf_dual v.undual).symm.trans hv3))
  stabLine m hm := by
    obtain ⟨h1, h2⟩ := hF.stabP m hm
    rw [inf_stabL_dual, card_dualS]
    refine ⟨h1, fun v hv hv3 => ?_⟩
    rw [mem_dualS] at hv
    exact isFano_dual (h2 _ hv ((orderOf_dual v.undual).symm.trans hv3))

/-- The lines `≠ L` not through `P`. -/
noncomputable def offPL' (pl : ProjectivePlane P L 26) (c : P) (a : L) : Finset L :=
  univ.filter fun m => m ≠ a ∧ ¬ pl.inc c m

/-- `Λ`: the lines `≠ L` not through `P` with a non-trivial stabiliser in `S`. -/
noncomputable def Lambda (pl : ProjectivePlane P L 26) (S : Subgroup (Collineation pl)) (c : P)
    (a : L) : Finset L :=
  (offPL' pl c a).filter fun m => ∃ v ∈ S, v ≠ 1 ∧ v.toL m = m

lemma offPL'_eq : offPL' pl c a = offPL pl.dual a c := rfl

lemma lambda_eq : Lambda pl S c a = Omega pl.dual (dualS S) a c := by
  ext m
  simp only [Lambda, Omega, mem_filter, offPL'_eq]
  refine and_congr Iff.rfl ⟨fun ⟨v, hv, hv1, hvm⟩ => ⟨v.dual, mem_dualS.2 hv,
    fun e => hv1 (congrArg Collineation.undual e), hvm⟩, fun ⟨v, hv, hv1, hvm⟩ =>
    ⟨v.undual, mem_dualS.1 hv, fun e => hv1 (congrArg Collineation.dual e), hvm⟩⟩

/-- **Lemma 5.1 (4), lines.** `|Λ| = 27`. -/
theorem card_lambda (hF : S81Frame S z c a) : (Lambda pl S c a).card = 27 := by
  rw [lambda_eq]
  exact card_omega (dual_frame hF)

/-- `Λ` is one `S`-orbit. -/
theorem lambda_orbit (hF : S81Frame S z c a) (hS : Nat.card S = 81) {m m' : L}
    (hm : m ∈ Lambda pl S c a) (hm' : m' ∈ Lambda pl S c a) : ∃ h ∈ S, h.toL m = m' := by
  rw [lambda_eq] at hm hm'
  obtain ⟨h, hh, e⟩ := omega_orbit (dual_frame hF) (by rw [card_dualS]; exact hS) hm hm'
  exact ⟨h.undual, mem_dualS.1 hh, e⟩

/-- The other `648` lines `≠ L` not through `P` have trivial stabiliser (8 regular orbits). -/
theorem regular_lines (hF : S81Frame S z c a) :
    ((offPL' pl c a).filter fun m => m ∉ Lambda pl S c a).card = 648 ∧
      ∀ m ∈ offPL' pl c a, m ∉ Lambda pl S c a → S ⊓ stabL pl m = ⊥ := by
  obtain ⟨h1, h2⟩ := regular_points (dual_frame hF)
  rw [← lambda_eq, ← offPL'_eq] at h1
  refine ⟨h1, fun m hm hmL => ?_⟩
  rw [lambda_eq] at hmL
  have := h2 m hm hmL
  rw [inf_stab_dual] at this
  exact (Subgroup.map_eq_bot_iff_of_injective _ dualEquiv.injective).1 this

/-- Every point of `L` lies on exactly one line of `Λ`. -/
theorem lambda_on_point (hF : S81Frame S z c a) {R : P} (hRa : pl.inc R a) :
    ((Lambda pl S c a).filter fun m => pl.inc R m).card = 1 := by
  rw [lambda_eq]
  exact omega_on_pencil (dual_frame hF) hRa (ne_c hF hRa)

/-- `Ω` is `S`-invariant. -/
lemma omega_mem_of (hF : S81Frame S z c a) {h : Collineation pl} (hh : h ∈ S) {q : P}
    (hq : q ∈ Omega pl S c a) : h.toP q ∈ Omega pl S c a := by
  simp only [Omega, offPL, mem_filter, mem_univ, true_and] at hq ⊢
  obtain ⟨⟨hqc, hqa⟩, v, hv, hv1, hvq⟩ := hq
  refine ⟨⟨fun e => hqc (h.toP.injective (e.trans (hF.fixc h hh).symm)), fun e => hqa ?_⟩,
    h * v * h⁻¹, S.mul_mem (S.mul_mem hh hv) (S.inv_mem hh), fun e => hv1 ?_, ?_⟩
  · have := (h.inc_iff q a).1
    rw [hF.fixa h hh] at this
    exact this e
  · have := congrArg (fun t => h⁻¹ * t * h) e
    simpa [mul_assoc] using this
  · simp [Equiv.Perm.mul_apply, hvq]

/-- A set invariant under a permutation of order dividing `3` has size `≡ #fixed (mod 3)`. -/
lemma card_modEq_fixed {α : Type*} [Fintype α] (g : Equiv.Perm α) (hg : g ^ 3 = 1)
    (X : Finset α) (hX : ∀ x ∈ X, g x ∈ X) :
    X.card ≡ (X.filter fun x => g x = x).card [MOD 3] := by
  have : Fact (Nat.Prime 3) := ⟨by norm_num⟩
  have hggg : ∀ x, g (g (g x)) = x := fun x => by
    have := congrArg (fun f : Equiv.Perm α => f x) hg
    simpa [pow_succ, Equiv.Perm.mul_apply] using this
  have hiff : ∀ x, g x ∈ X ↔ x ∈ X := fun x =>
    ⟨fun h => by rw [← hggg x]; exact hX _ (hX _ h), hX x⟩
  let τ : Equiv.Perm {x // x ∈ X} := g.subtypePerm hiff
  have hτ : τ ^ 3 = 1 := by
    ext ⟨x, hx⟩
    have := congrArg (fun f : Equiv.Perm α => f x) hg
    simpa [τ, Equiv.Perm.subtypePerm_pow] using this
  have h := Equiv.Perm.card_fixedPoints_modEq (f := τ) (p := 3) (n := 1) (by
    have : (τ : {x // x ∈ X} → {x // x ∈ X})^[3] = id := by
      have := congrArg (fun f : Equiv.Perm {x // x ∈ X} => (f : _ → _)) hτ
      simpa [Equiv.Perm.coe_pow] using this
    simpa using this)
  have hc : Fintype.card {x // x ∈ X} = X.card := Fintype.card_coe X
  have e : Fintype.card (Function.fixedPoints τ) = (X.filter fun x => g x = x).card := by
    rw [← Fintype.card_coe]
    refine Fintype.card_congr (Equiv.ofBijective (fun y => ⟨y.1.1, ?_⟩) ⟨?_, ?_⟩)
    · have hy := y.2
      simp only [Function.IsFixedPt, τ, Equiv.Perm.subtypePerm_apply] at hy
      exact mem_filter.2 ⟨y.1.2, congrArg Subtype.val hy⟩
    · intro a b hab
      have h1 := congrArg Subtype.val hab
      exact Subtype.ext (Subtype.ext h1)
    · rintro ⟨x, hx⟩
      rw [mem_filter] at hx
      refine ⟨⟨⟨x, hx.1⟩, ?_⟩, rfl⟩
      simp only [Function.IsFixedPt, τ, Equiv.Perm.subtypePerm_apply]
      exact Subtype.ext hx.2
  rw [hc, e] at h
  exact h

/-- **Lemma 5.1 (4).** For a line `f ∈ Λ`, `a₀ = |f ∩ Ω| ≡ 2 (mod 3)`. -/
theorem a0_mod3 (hF : S81Frame S z c a) {f : L} (hf : f ∈ Lambda pl S c a) :
    ((Omega pl S c a).filter fun q => pl.inc q f).card % 3 = 2 := by
  simp only [Lambda, offPL', mem_filter, mem_univ, true_and] at hf
  obtain ⟨⟨hfa, hcf⟩, u, huS, hu1, huf⟩ := hf
  have hK := hF.stabLine f hfa
  have huK : u ∈ S ⊓ stabL pl f := Subgroup.mem_inf.2 ⟨huS, huf⟩
  have hu3 : orderOf u = 3 := orderOf_eq_three hK.1 huK hu1
  have huF : u.IsFano := hK.2 u huK hu3
  have hg : u.toP ^ 3 = 1 := by
    rw [← pow_toP, ← hu3, pow_orderOf_eq_one, one_toP]
  set X := (Omega pl S c a).filter fun q => pl.inc q f with hXd
  have hX : ∀ q ∈ X, u.toP q ∈ X := by
    intro q hq
    rw [mem_filter] at hq ⊢
    refine ⟨omega_mem_of hF huS hq.1, ?_⟩
    have := (u.inc_iff q f).2 hq.2
    rwa [huf] at this
  obtain ⟨R, ⟨hRf, hRa⟩, -⟩ := pl.point_on f a hfa
  have hRF : R ∈ u.fixedPts.filter fun y => pl.inc y f :=
    mem_filter.2 ⟨mem_fixedPts.2 (fixed_point_of_fixed_lines u huf (hF.fixa u huS) hfa hRf hRa),
      hRf⟩
  have hfix : (X.filter fun q => u.toP q = q) = (u.fixedPts.filter fun y => pl.inc y f).erase R := by
    ext q
    simp only [hXd, mem_filter, mem_erase, mem_fixedPts, Omega, offPL, mem_univ, true_and]
    constructor
    · rintro ⟨⟨⟨⟨hqc, hqa⟩, -⟩, hqf⟩, hq⟩
      exact ⟨fun e => hqa (e ▸ hRa), hq, hqf⟩
    · rintro ⟨hqR, hq, hqf⟩
      have hqc : q ≠ c := fun e => hcf (e ▸ hqf)
      have hqa : ¬ pl.inc q a := fun h => hqR (pl.pt_eq_of_inc_inc hfa hqf h hRf hRa)
      exact ⟨⟨⟨⟨hqc, hqa⟩, u, huS, hu1, hq⟩, hqf⟩, hq⟩
  have h2 : (X.filter fun q => u.toP q = q).card = 2 := by
    rw [hfix, card_erase_of_mem hRF, fano_on_line huF huf]
  have := card_modEq_fixed u.toP hg X hX
  rw [h2] at this
  unfold Nat.ModEq at this
  omega

end frame

end Order26
