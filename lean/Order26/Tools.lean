import Order26.Centralizer

/-!
# Tools: fixed points of powers and conjugates, Burnside's lemma on an invariant set

* `Collineation.fixedPts_pow_gcd`: `Fix(σⁱ) = Fix(σ^gcd(i, N))` if `σ ^ N = 1`;
* `card_fixedPts_conj`: conjugate collineations have the same number of fixed points;
* `burnside`, `card_dvd_of_free`: Burnside's lemma for a finite group acting (through a
  homomorphism to a permutation group) on an invariant finite set;
* `pgroup_modEq`, `perm_modEq_on`: the number of fixed points of a `p`-group, or of a
  permutation of `p`-power order, on an invariant set is congruent to its size mod `p`.
-/

open Finset
open scoped Classical

namespace Order26

/-! ## Groups acting on invariant finite sets -/

section action

variable {H α : Type*} [Group H] [Fintype H] [Fintype α] (φ : H →* Equiv.Perm α) (S : Finset α)

/-- The action of `H` on an invariant finset. -/
def actOn (hS : ∀ (h : H) x, x ∈ S → φ h x ∈ S) : MulAction H {x // x ∈ S} where
  smul h x := ⟨φ h x, hS h x x.2⟩
  one_smul x := Subtype.ext (show φ 1 x.1 = x.1 by simp)
  mul_smul h k x := Subtype.ext (show φ (h * k) x.1 = φ h (φ k x.1) by simp)

/-- **Burnside's lemma** on an invariant finset. -/
theorem burnside (hS : ∀ (h : H) x, x ∈ S → φ h x ∈ S) :
    Fintype.card H ∣ ∑ h : H, (S.filter fun x => φ h x = x).card := by
  letI := actOn φ S hS
  have key := MulAction.sum_card_fixedBy_eq_card_orbits_mul_card_group H {x // x ∈ S}
  have e : ∀ h : H, Fintype.card (MulAction.fixedBy {x // x ∈ S} h) =
      (S.filter fun x => φ h x = x).card := by
    intro h
    rw [← Fintype.card_coe]
    refine Fintype.card_congr
      { toFun := fun y => ⟨y.1.1, mem_filter.2 ⟨y.1.2, congrArg Subtype.val
          (MulAction.mem_fixedBy.mp y.2)⟩⟩
        invFun := fun y => ⟨⟨y.1, (mem_filter.1 y.2).1⟩, MulAction.mem_fixedBy.mpr
          (Subtype.ext (mem_filter.1 y.2).2)⟩
        left_inv := fun y => rfl
        right_inv := fun y => rfl }
  rw [Finset.sum_congr rfl fun h _ => (e h).symm, key]
  exact Dvd.intro_left _ rfl

/-- A group acting freely on an invariant finset: `|H|` divides its size. -/
theorem card_dvd_of_free (hS : ∀ (h : H) x, x ∈ S → φ h x ∈ S)
    (hfree : ∀ h : H, h ≠ 1 → ∀ x ∈ S, φ h x ≠ x) : Fintype.card H ∣ S.card := by
  have h := burnside φ S hS
  rw [Finset.sum_eq_single (1 : H)] at h
  · rwa [show S.filter (fun x => φ 1 x = x) = S from
      Finset.filter_true_of_mem fun x _ => by simp] at h
  · intro h _ hh
    rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
    exact fun x hx => hfree h hh x hx
  · intro h; exact absurd (Finset.mem_univ _) h

/-- A `p`-group acting on an invariant finset: the number of common fixed points is congruent to
its size mod `p`. -/
theorem pgroup_modEq {p : ℕ} [Fact p.Prime] (hH : IsPGroup p H)
    (hS : ∀ (h : H) x, x ∈ S → φ h x ∈ S) :
    S.card ≡ (S.filter fun x => ∀ h : H, φ h x = x).card [MOD p] := by
  letI := actOn φ S hS
  have key := hH.card_modEq_card_fixedPoints {x // x ∈ S}
  have e1 : Nat.card {x // x ∈ S} = S.card := by
    rw [Nat.card_eq_fintype_card, Fintype.card_coe]
  have e2 : Nat.card (MulAction.fixedPoints H {x // x ∈ S}) =
      (S.filter fun x => ∀ h : H, φ h x = x).card := by
    rw [← Nat.card_eq_finsetCard]
    refine Nat.card_congr
      { toFun := fun y => ⟨y.1.1, mem_filter.2 ⟨y.1.2, fun h => congrArg Subtype.val
          ((MulAction.mem_fixedPoints).mp y.2 h)⟩⟩
        invFun := fun y => ⟨⟨y.1, (mem_filter.1 y.2).1⟩, (MulAction.mem_fixedPoints).mpr
          fun h => Subtype.ext ((mem_filter.1 y.2).2 h)⟩
        left_inv := fun y => rfl
        right_inv := fun y => rfl }
  rwa [e1, e2] at key

/-- A permutation of `p`-power order on an invariant finset: the number of fixed points is
congruent to its size mod `p`. -/
theorem perm_modEq_on (f : Equiv.Perm α) (p a : ℕ) [Fact p.Prime] (hf : f ^ (p ^ a) = 1)
    (S : Finset α) (hS : ∀ x ∈ S, f x ∈ S) :
    S.card ≡ (S.filter fun x => f x = x).card [MOD p] := by
  have himg : S.image f = S := Finset.eq_of_subset_of_card_le
    (fun y hy => by obtain ⟨x, hx, rfl⟩ := mem_image.1 hy; exact hS x hx)
    (by rw [card_image_of_injective _ f.injective])
  have hiff : ∀ x, x ∈ S ↔ f x ∈ S := fun x => ⟨hS x, fun h => by
    rw [← himg] at h
    obtain ⟨y, hy, hxy⟩ := mem_image.1 h
    rwa [← f.injective hxy]⟩
  let τ : Equiv.Perm {x // x ∈ S} := f.subtypePerm fun x => (hiff x).symm
  have hτ : τ ^ (p ^ a) = 1 := by
    ext ⟨x, hx⟩
    have := congrArg (fun g : Equiv.Perm α => g x) hf
    simpa [τ, Equiv.Perm.subtypePerm_pow] using this
  have h := Equiv.Perm.card_fixedPoints_modEq (f := τ) (p := p) (n := a) (by
    have : (τ : {x // x ∈ S} → {x // x ∈ S})^[p ^ a] = id := by
      have := congrArg (fun g : Equiv.Perm {x // x ∈ S} => (g : _ → _)) hτ
      simpa [Equiv.Perm.coe_pow] using this
    simpa using this)
  have hc : Fintype.card {x // x ∈ S} = S.card := Fintype.card_coe S
  have e : Fintype.card (Function.fixedPoints τ) = (S.filter fun x => f x = x).card := by
    rw [← Fintype.card_coe]
    refine Fintype.card_congr (Equiv.ofBijective (fun y => ⟨y.1.1, ?_⟩) ⟨?_, ?_⟩)
    · have hy := y.2
      simp only [Function.IsFixedPt, τ, Equiv.Perm.subtypePerm_apply] at hy
      exact mem_filter.2 ⟨y.1.2, congrArg Subtype.val hy⟩
    · intro a b hab
      have h1 := congrArg Subtype.val hab
      exact Subtype.ext (Subtype.ext h1)
    · rintro ⟨x, hx⟩
      refine ⟨⟨⟨x, (mem_filter.1 hx).1⟩, ?_⟩, rfl⟩
      simp only [Function.IsFixedPt, τ, Equiv.Perm.subtypePerm_apply]
      exact Subtype.ext (mem_filter.1 hx).2
  rwa [hc, e] at h

end action

/-- Conjugation as a homomorphism to the permutations of the group. -/
def conjPerm (G : Type*) [Group G] : G →* Equiv.Perm G where
  toFun g := ⟨fun x => g * x * g⁻¹, fun x => g⁻¹ * x * g, fun x => by group, fun x => by group⟩
  map_one' := by ext; simp
  map_mul' a b := by ext x; simp [mul_assoc]

@[simp] lemma conjPerm_apply {G : Type*} [Group G] (g x : G) : conjPerm G g x = g * x * g⁻¹ := rfl

/-! ## Collineations: fixed points of powers and conjugates -/

variable {P L : Type*} [Fintype P] [Fintype L] {n : ℕ} {pl : ProjectivePlane P L n}

namespace Collineation

noncomputable instance : Fintype (Collineation pl) := Fintype.ofFinite _

/-- The action on points, as a homomorphism. -/
def toPHom : Collineation pl →* Equiv.Perm P where
  toFun σ := σ.toP
  map_one' := rfl
  map_mul' _ _ := rfl

/-- The action on lines, as a homomorphism. -/
def toLHom : Collineation pl →* Equiv.Perm L where
  toFun σ := σ.toL
  map_one' := rfl
  map_mul' _ _ := rfl

@[simp] lemma toPHom_apply (σ : Collineation pl) : toPHom σ = σ.toP := rfl
@[simp] lemma toLHom_apply (σ : Collineation pl) : toLHom σ = σ.toL := rfl

lemma pow_toL (σ : Collineation pl) (k : ℕ) : (σ ^ k).toL = σ.toL ^ k := by
  induction k with
  | zero => rfl
  | succ k ih => rw [pow_succ, pow_succ, mul_toL, ih]

lemma mem_fixedPts {σ : Collineation pl} {x : P} : x ∈ σ.fixedPts ↔ σ.toP x = x := by
  simp [fixedPts]

lemma mem_fixedLines {σ : Collineation pl} {ℓ : L} : ℓ ∈ σ.fixedLines ↔ σ.toL ℓ = ℓ := by
  simp [fixedLines]

lemma fixedPts_subset_pow (σ : Collineation pl) (k : ℕ) : σ.fixedPts ⊆ (σ ^ k).fixedPts := by
  intro x hx
  rw [mem_fixedPts] at hx ⊢
  rw [pow_toP]
  exact Equiv.Perm.pow_apply_eq_self_of_apply_eq_self hx k

lemma fixedLines_subset_pow (σ : Collineation pl) (k : ℕ) :
    σ.fixedLines ⊆ (σ ^ k).fixedLines := by
  intro x hx
  rw [mem_fixedLines] at hx ⊢
  rw [pow_toL]
  exact Equiv.Perm.pow_apply_eq_self_of_apply_eq_self hx k

/-- `Fix(σⁱ) = Fix(σ^gcd(i, N))` when `σ ^ N = 1`. -/
lemma fixedPts_pow_gcd (σ : Collineation pl) {N : ℕ} (hN0 : 0 < N) (hN : σ ^ N = 1) (i : ℕ) :
    (σ ^ i).fixedPts = (σ ^ Nat.gcd i N).fixedPts := by
  apply Subset.antisymm
  · by_cases hg : Nat.gcd i N < N
    · obtain ⟨m, -, hm⟩ := Nat.exists_mul_mod_eq_gcd hg
      have e : σ ^ Nat.gcd i N = (σ ^ i) ^ m := by
        rw [← hm, ← pow_mul, pow_mod_eq_of_pow_eq_one hN]
      rw [e]
      exact fixedPts_subset_pow _ m
    · have hgN : Nat.gcd i N = N := le_antisymm (Nat.gcd_le_right _ hN0) (not_lt.mp hg)
      have hi : σ ^ i = 1 := by
        obtain ⟨t, ht⟩ := hgN ▸ Nat.gcd_dvd_left i N
        rw [ht, pow_mul, hN, one_pow]
      rw [hgN, hi, hN]
  · have e : σ ^ i = (σ ^ Nat.gcd i N) ^ (i / Nat.gcd i N) := by
      rw [← pow_mul, Nat.mul_div_cancel' (Nat.gcd_dvd_left i N)]
    rw [e]
    exact fixedPts_subset_pow _ _

/-- A generator of `⟨σ⟩` has the same fixed points as `σ`. -/
lemma fixedPts_pow_coprime (σ : Collineation pl) {N : ℕ} (hN0 : 0 < N) (hN : σ ^ N = 1) {i : ℕ}
    (hi : Nat.Coprime i N) : (σ ^ i).fixedPts = σ.fixedPts := by
  rw [fixedPts_pow_gcd σ hN0 hN i, hi.gcd_eq_one, pow_one]

/-- An element commuting with `σ` maps the fixed points of `σ` to fixed points. -/
lemma maps_fixedPts {c σ : Collineation pl} (h : Commute c σ) {x : P} (hx : x ∈ σ.fixedPts) :
    c.toP x ∈ σ.fixedPts := by
  rw [mem_fixedPts] at hx ⊢
  have := congrArg (fun f : Equiv.Perm P => f x) (congrArg Collineation.toP h.eq)
  simp only [mul_toP, Equiv.Perm.mul_apply, hx] at this
  exact this.symm

lemma maps_fixedLines {c σ : Collineation pl} (h : Commute c σ) {ℓ : L}
    (hℓ : ℓ ∈ σ.fixedLines) : c.toL ℓ ∈ σ.fixedLines := by
  rw [mem_fixedLines] at hℓ ⊢
  have := congrArg (fun f : Equiv.Perm L => f ℓ) (congrArg Collineation.toL h.eq)
  simp only [mul_toL, Equiv.Perm.mul_apply, hℓ] at this
  exact this.symm

lemma fixedPts_conj (c σ : Collineation pl) :
    (c * σ * c⁻¹).fixedPts = σ.fixedPts.image c.toP := by
  ext x
  simp only [mem_fixedPts, mem_image, mul_toP, inv_toP, Equiv.Perm.mul_apply]
  constructor
  · intro h
    refine ⟨c.toP.symm x, ?_, by simp⟩
    have := congrArg c.toP.symm h
    simpa [Equiv.Perm.inv_def] using this
  · rintro ⟨y, hy, rfl⟩
    simp [hy]

lemma card_fixedPts_conj (c σ : Collineation pl) :
    (c * σ * c⁻¹).fixedPts.card = σ.fixedPts.card := by
  rw [fixedPts_conj, card_image_of_injective _ c.toP.injective]

lemma fixedPts_inv (σ : Collineation pl) : σ⁻¹.fixedPts = σ.fixedPts := by
  ext x
  simp only [mem_fixedPts, inv_toP]
  constructor
  · intro h; conv_lhs => rw [← h]
    simp
  · intro h; rw [Equiv.Perm.inv_eq_iff_eq, h]

end Collineation

/-- An element of `p`-power order `≠ 1` has a power of order `p`. -/
lemma orderOf_pow_div_prime {G : Type*} [Group G] {g : G} {p a : ℕ} (hp : p.Prime)
    (hg : g ^ (p ^ a) = 1) (hg1 : g ≠ 1) : orderOf (g ^ (orderOf g / p)) = p := by
  have hd : orderOf g ∣ p ^ a := orderOf_dvd_of_pow_eq_one hg
  obtain ⟨k, -, hk⟩ := (Nat.dvd_prime_pow hp).mp hd
  have hk0 : k ≠ 0 := by
    rintro rfl
    rw [pow_zero, orderOf_eq_one_iff] at hk
    exact hg1 hk
  have hpd : p ∣ orderOf g := by
    rw [hk]; exact dvd_pow_self p hk0
  exact orderOf_pow_orderOf_div (Nat.pos_of_dvd_of_pos hd (pow_pos hp.pos a)).ne' hpd

end Order26
