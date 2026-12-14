import Order26.Basic

/-!
# No elation group of order `n / 2` when `n ≡ 2 (mod 4)` (Theorem 1.1, Corollary 1.2)

* `four_dvd_card_of_orthogonal`: three pairwise orthogonal `±1` vectors of length `N` force `4 ∣ N`.
* `four_dvd_of_hadamard`, `no_hadamard`: a Hadamard matrix of order `m > 2` has `4 ∣ m`
  (self-contained; this is step (5) of the paper).
* `Collineation` is made a group; `pl.elations c a` is the subgroup of collineations fixing every
  point of the line `a` and every line through the point `c` (the elations with centre `c` and
  axis `a`, together with the identity).
* `ProjectivePlane.four_dvd_of_half_elation_group`: if `E ≤ pl.elations c a`, `c ∈ a`, `n ≥ 3` and
  `2 |E| = n`, then `4 ∣ n` (steps (1)–(4) of the paper, followed by the three-row argument).
* `ProjectivePlane.no_half_elation_group` (Theorem 1.1),
  `ProjectivePlane.orderOf_elation_ne` and `ProjectivePlane.elation_eq_one_of_pow_prime`
  (Corollary 1.2).
-/

open Finset
open scoped Classical

namespace Order26

/-! ## Three pairwise orthogonal `±1` vectors; Hadamard matrices -/

/-- If `x, y, z` are `±1` on `s` and pairwise orthogonal on `s`, then `4 ∣ |s|`:
`∑ (x + y) (x + z) = |s|`, and every term is `0` or `±4`. -/
theorem four_dvd_card_of_orthogonal {α : Type*} (s : Finset α) (x y z : α → ℤ)
    (hx : ∀ i ∈ s, x i = 1 ∨ x i = -1) (hy : ∀ i ∈ s, y i = 1 ∨ y i = -1)
    (hz : ∀ i ∈ s, z i = 1 ∨ z i = -1)
    (hxy : ∑ i ∈ s, x i * y i = 0) (hxz : ∑ i ∈ s, x i * z i = 0)
    (hyz : ∑ i ∈ s, y i * z i = 0) : (4 : ℤ) ∣ s.card := by
  have hexp : ∑ i ∈ s, (x i + y i) * (x i + z i) = s.card := by
    have h : ∀ i ∈ s, (x i + y i) * (x i + z i) = 1 + x i * z i + x i * y i + y i * z i := by
      intro i hi
      rcases hx i hi with h | h <;> rw [h] <;> ring
    rw [Finset.sum_congr rfl h, Finset.sum_add_distrib, Finset.sum_add_distrib,
      Finset.sum_add_distrib, hxy, hxz, hyz]
    simp
  rw [← hexp]
  apply Finset.dvd_sum
  intro i hi
  rcases hx i hi with h1 | h1 <;> rcases hy i hi with h2 | h2 <;> rcases hz i hi with h3 | h3 <;>
    norm_num [h1, h2, h3]

/-- A Hadamard matrix of order `m > 2` has `4 ∣ m` (the three-row argument). -/
theorem four_dvd_of_hadamard {m : ℕ} (H : Matrix (Fin m) (Fin m) ℤ)
    (hpm : ∀ i j, H i j = 1 ∨ H i j = -1)
    (hH : H * H.transpose = (m : ℤ) • (1 : Matrix (Fin m) (Fin m) ℤ)) (hm : 2 < m) :
    4 ∣ m := by
  have horth : ∀ i j : Fin m, i ≠ j → ∑ k, H i k * H j k = 0 := by
    intro i j hij
    have := congrFun (congrFun hH i) j
    simpa [Matrix.mul_apply, Matrix.one_apply_ne hij] using this
  let i0 : Fin m := ⟨0, by omega⟩
  let i1 : Fin m := ⟨1, by omega⟩
  let i2 : Fin m := ⟨2, by omega⟩
  have h := four_dvd_card_of_orthogonal (univ : Finset (Fin m)) (H i0) (H i1) (H i2)
    (fun k _ => hpm _ k) (fun k _ => hpm _ k) (fun k _ => hpm _ k)
    (horth _ _ (by simp [i0, i1, Fin.ext_iff])) (horth _ _ (by simp [i0, i2, Fin.ext_iff]))
    (horth _ _ (by simp [i1, i2, Fin.ext_iff]))
  rw [Finset.card_univ, Fintype.card_fin] at h
  exact_mod_cast h

/-- There is no Hadamard matrix of order `m ≡ 2 (mod 4)`, `m > 2`. -/
theorem no_hadamard {m : ℕ} (hm4 : m % 4 = 2) (hm : 2 < m) :
    ¬ ∃ H : Matrix (Fin m) (Fin m) ℤ, (∀ i j, H i j = 1 ∨ H i j = -1) ∧
      H * H.transpose = (m : ℤ) • (1 : Matrix (Fin m) (Fin m) ℤ) := by
  rintro ⟨H, hpm, hH⟩
  have := four_dvd_of_hadamard H hpm hH hm
  omega

variable {P L : Type*} [Fintype P] [Fintype L] {n : ℕ}

/-! ## Elementary facts on projective planes -/

namespace ProjectivePlane

variable (pl : ProjectivePlane P L n)

lemma eq_of_inc_inc {x y : P} (hxy : x ≠ y) {ℓ m : L} (hxℓ : pl.inc x ℓ) (hyℓ : pl.inc y ℓ)
    (hxm : pl.inc x m) (hym : pl.inc y m) : ℓ = m := by
  obtain ⟨k, _, hk⟩ := pl.line_through x y hxy
  rw [hk ℓ ⟨hxℓ, hyℓ⟩, hk m ⟨hxm, hym⟩]

lemma pt_eq_of_inc_inc {ℓ m : L} (hℓm : ℓ ≠ m) {x y : P} (hxℓ : pl.inc x ℓ) (hxm : pl.inc x m)
    (hyℓ : pl.inc y ℓ) (hym : pl.inc y m) : x = y := by
  obtain ⟨z, _, hz⟩ := pl.point_on ℓ m hℓm
  rw [hz x ⟨hxℓ, hxm⟩, hz y ⟨hyℓ, hym⟩]

/-- Any two lines have a common point. -/
lemma exists_point (ℓ m : L) : ∃ x, pl.inc x ℓ ∧ pl.inc x m := by
  by_cases h : ℓ = m
  · subst h
    obtain ⟨x, hx⟩ : (univ.filter fun x => pl.inc x ℓ).Nonempty := by
      rw [← Finset.card_pos, pl.card_on_line]; omega
    simp only [mem_filter, mem_univ, true_and] at hx
    exact ⟨x, hx, hx⟩
  · exact (pl.point_on ℓ m h).exists

/-- A line through `x` other than `ℓ`. -/
lemma exists_line_ne (hn : 1 ≤ n) (x : P) (ℓ : L) : ∃ m, pl.inc x m ∧ m ≠ ℓ := by
  have : 1 < (univ.filter fun m => pl.inc x m).card := by rw [pl.card_through]; omega
  obtain ⟨m₁, h₁, m₂, h₂, hne⟩ := Finset.one_lt_card.mp this
  simp only [mem_filter, mem_univ, true_and] at h₁ h₂
  by_cases h : m₁ = ℓ
  · exact ⟨m₂, h₂, fun h' => hne (h.trans h'.symm)⟩
  · exact ⟨m₁, h₁, h⟩

/-- A line is determined by its points. -/
lemma line_eq_of_same_points (hn : 1 ≤ n) {ℓ m : L} (h : ∀ x, pl.inc x ℓ ↔ pl.inc x m) :
    ℓ = m := by
  have : 1 < (univ.filter fun x => pl.inc x ℓ).card := by rw [pl.card_on_line]; omega
  obtain ⟨x, hx, y, hy, hne⟩ := Finset.one_lt_card.mp this
  simp only [mem_filter, mem_univ, true_and] at hx hy
  exact pl.eq_of_inc_inc hne hx hy ((h x).mp hx) ((h y).mp hy)

/-- For `n ≥ 2`, some point lies on neither of two given lines. -/
lemma exists_point_off (hn : 2 ≤ n) (ℓ m : L) : ∃ x, ¬ pl.inc x ℓ ∧ ¬ pl.inc x m := by
  by_contra hcon
  push Not at hcon
  have hsub : (univ : Finset P) ⊆
      (univ.filter fun x => pl.inc x ℓ) ∪ (univ.filter fun x => pl.inc x m) := by
    intro x _
    simp only [mem_union, mem_filter, mem_univ, true_and]
    by_cases h : pl.inc x ℓ
    · exact Or.inl h
    · exact Or.inr (hcon x h)
  have h1 := Finset.card_le_card hsub
  have h2 := Finset.card_union_le (univ.filter fun x => pl.inc x ℓ)
    (univ.filter fun x => pl.inc x m)
  rw [Finset.card_univ, pl.card_points] at h1
  rw [pl.card_on_line, pl.card_on_line] at h2
  nlinarith

/-- The points of `g` off `a`. -/
noncomputable def offPts (a g : L) : Finset P := univ.filter fun x => pl.inc x g ∧ ¬ pl.inc x a

/-- The lines through `c` other than `a`. -/
noncomputable def linesThrough (c : P) (a : L) : Finset L := univ.filter fun g => pl.inc c g ∧ g ≠ a

lemma card_offPts {c : P} {a g : L} (hca : pl.inc c a) (hcg : pl.inc c g) (hga : g ≠ a) :
    (pl.offPts a g).card = n := by
  have e : pl.offPts a g = (univ.filter fun x => pl.inc x g).erase c := by
    ext x
    simp only [offPts, mem_filter, mem_univ, true_and, mem_erase]
    constructor
    · rintro ⟨hxg, hxa⟩
      exact ⟨fun h => hxa (by rw [h]; exact hca), hxg⟩
    · rintro ⟨hxc, hxg⟩
      exact ⟨hxg, fun hxa => hxc (pl.pt_eq_of_inc_inc hga hxg hxa hcg hca)⟩
  rw [e, Finset.card_erase_of_mem (by simpa using hcg), pl.card_on_line]
  omega

lemma card_linesThrough {c : P} {a : L} (hca : pl.inc c a) : (pl.linesThrough c a).card = n := by
  have e : pl.linesThrough c a = (univ.filter fun g => pl.inc c g).erase a := by
    ext g
    simp only [linesThrough, mem_filter, mem_univ, true_and, mem_erase]
    exact and_comm
  rw [e, Finset.card_erase_of_mem (by simpa using hca), pl.card_through]
  omega

end ProjectivePlane

/-! ## The collineation group -/

namespace Collineation

variable {pl : ProjectivePlane P L n}

lemma ext' {σ τ : Collineation pl} (h1 : σ.toP = τ.toP) (h2 : σ.toL = τ.toL) : σ = τ := by
  cases σ
  cases τ
  cases h1
  cases h2
  rfl

instance : Group (Collineation pl) where
  mul σ τ := ⟨σ.toP * τ.toP, σ.toL * τ.toL, fun x ℓ => by
    simp only [Equiv.Perm.mul_apply, σ.inc_iff, τ.inc_iff]⟩
  one := ⟨1, 1, fun _ _ => Iff.rfl⟩
  inv σ := ⟨σ.toP⁻¹, σ.toL⁻¹, fun x ℓ => by
    have h := σ.inc_iff (σ.toP⁻¹ x) (σ.toL⁻¹ ℓ)
    rw [← Equiv.Perm.mul_apply, ← Equiv.Perm.mul_apply, mul_inv_cancel, mul_inv_cancel] at h
    exact h.symm⟩
  mul_assoc _ _ _ := ext' (mul_assoc _ _ _) (mul_assoc _ _ _)
  one_mul _ := ext' (one_mul _) (one_mul _)
  mul_one _ := ext' (mul_one _) (mul_one _)
  inv_mul_cancel _ := ext' (inv_mul_cancel _) (inv_mul_cancel _)

@[simp] lemma mul_toP (σ τ : Collineation pl) : (σ * τ).toP = σ.toP * τ.toP := rfl
@[simp] lemma mul_toL (σ τ : Collineation pl) : (σ * τ).toL = σ.toL * τ.toL := rfl
@[simp] lemma inv_toP (σ : Collineation pl) : σ⁻¹.toP = σ.toP⁻¹ := rfl
@[simp] lemma inv_toL (σ : Collineation pl) : σ⁻¹.toL = σ.toL⁻¹ := rfl
@[simp] lemma one_toP : (1 : Collineation pl).toP = 1 := rfl
@[simp] lemma one_toL : (1 : Collineation pl).toL = 1 := rfl

instance : Finite (Collineation pl) :=
  Finite.of_injective (fun σ : Collineation pl => (σ.toP, σ.toL))
    (fun _ _ h => ext' (congrArg Prod.fst h) (congrArg Prod.snd h))

end Collineation

/-! ## Elations -/

namespace ProjectivePlane

variable (pl : ProjectivePlane P L n)

/-- The collineations fixing every point of the line `a` and every line through the point `c`:
for `c ∈ a`, the elations with centre `c` and axis `a`, together with the identity. -/
def elations (c : P) (a : L) : Subgroup (Collineation pl) where
  carrier := {σ | (∀ x, pl.inc x a → σ.toP x = x) ∧ ∀ ℓ, pl.inc c ℓ → σ.toL ℓ = ℓ}
  mul_mem' := by
    rintro σ τ ⟨h1, h2⟩ ⟨h3, h4⟩
    refine ⟨fun x hx => ?_, fun ℓ hℓ => ?_⟩
    · simp only [Collineation.mul_toP, Equiv.Perm.mul_apply, h3 x hx, h1 x hx]
    · simp only [Collineation.mul_toL, Equiv.Perm.mul_apply, h4 ℓ hℓ, h2 ℓ hℓ]
  one_mem' := ⟨fun _ _ => rfl, fun _ _ => rfl⟩
  inv_mem' := by
    rintro σ ⟨h1, h2⟩
    refine ⟨fun x hx => ?_, fun ℓ hℓ => ?_⟩
    · simp only [Collineation.inv_toP, Equiv.Perm.inv_eq_iff_eq]
      exact (h1 x hx).symm
    · simp only [Collineation.inv_toL, Equiv.Perm.inv_eq_iff_eq]
      exact (h2 ℓ hℓ).symm

variable {pl} {c : P} {a : L}

lemma elation_inc_iff {σ : Collineation pl} (hσ : σ ∈ pl.elations c a) {ℓ : L}
    (hcℓ : pl.inc c ℓ) (x : P) : pl.inc (σ.toP x) ℓ ↔ pl.inc x ℓ := by
  have h := σ.inc_iff x ℓ
  rwa [hσ.2 ℓ hcℓ] at h

/-- An elation fixing a point off its axis is the identity. -/
theorem elation_eq_one (hn : 2 ≤ n) (hca : pl.inc c a) {σ : Collineation pl}
    (hσ : σ ∈ pl.elations c a) {x : P} (hxa : ¬ pl.inc x a) (hfix : σ.toP x = x) : σ = 1 := by
  -- a fixed point `y` off `a` fixes every point `z` off `a` and off the line `k = cy`
  have stepA : ∀ (y z : P) (k : L), ¬ pl.inc y a → σ.toP y = y → pl.inc c k → pl.inc y k →
      ¬ pl.inc z a → ¬ pl.inc z k → σ.toP z = z := by
    intro y z k hya hy hck hyk hza hzk
    have hyz : y ≠ z := fun h => hzk (h ▸ hyk)
    obtain ⟨m, ⟨hym, hzm⟩, -⟩ := pl.line_through y z hyz
    have hma : m ≠ a := fun h => hya (h ▸ hym)
    obtain ⟨r, ⟨hrm, hra⟩, -⟩ := pl.point_on m a hma
    have hr : σ.toP r = r := hσ.1 r hra
    have hry : r ≠ y := fun h => hya (h ▸ hra)
    have hmfix : σ.toL m = m := σ.fixed_line_of_fixed_points hr hy hry hrm hym
    have hcz : c ≠ z := fun h => hza (h ▸ hca)
    obtain ⟨k', ⟨hck', hzk'⟩, -⟩ := pl.line_through c z hcz
    have hk'fix : σ.toL k' = k' := hσ.2 k' hck'
    have hk'm : k' ≠ m := by
      intro h
      have hcy : c ≠ y := fun h' => hya (h' ▸ hca)
      have hcm : pl.inc c m := h ▸ hck'
      have hmk : m = k := pl.eq_of_inc_inc hcy hcm hym hck hyk
      exact hzk (hmk ▸ hzm)
    exact σ.fixed_point_of_fixed_lines hk'fix hmfix hk'm hzk' hzm
  have hcx : c ≠ x := fun h => hxa (h ▸ hca)
  obtain ⟨k, ⟨hck, hxk⟩, -⟩ := pl.line_through c x hcx
  have hall : ∀ z, σ.toP z = z := by
    intro z
    by_cases hza : pl.inc z a
    · exact hσ.1 z hza
    by_cases hzk : pl.inc z k
    · obtain ⟨w, hwa, hwk⟩ := pl.exists_point_off hn a k
      have hw : σ.toP w = w := stepA x w k hxa hfix hck hxk hwa hwk
      have hcw : c ≠ w := fun h => hwa (h ▸ hca)
      obtain ⟨k', ⟨hck', hwk'⟩, -⟩ := pl.line_through c w hcw
      have hzk' : ¬ pl.inc z k' := by
        intro hzk'
        have hcz : c ≠ z := fun h => hza (h ▸ hca)
        have hkk : k' = k := pl.eq_of_inc_inc hcz hck' hzk' hck hzk
        exact hwk (hkk ▸ hwk')
      exact stepA w z k' hwa hw hck' hwk' hza hzk'
    · exact stepA x z k hxa hfix hck hxk hza hzk
  have hP : σ.toP = 1 := Equiv.ext hall
  have hL : σ.toL = 1 := by
    ext ℓ
    show σ.toL ℓ = ℓ
    refine pl.line_eq_of_same_points (by omega) (fun y => ?_)
    have h := σ.inc_iff y ℓ
    rw [hall y] at h
    exact h
  exact Collineation.ext' hP hL

/-- Elations with centre `c` and axis `a` agreeing at a point off `a` are equal. -/
theorem elation_inj (hn : 2 ≤ n) (hca : pl.inc c a) {σ τ : Collineation pl}
    (hσ : σ ∈ pl.elations c a) (hτ : τ ∈ pl.elations c a) {x : P} (hxa : ¬ pl.inc x a)
    (h : σ.toP x = τ.toP x) : σ = τ := by
  have hmem : τ⁻¹ * σ ∈ pl.elations c a := mul_mem (inv_mem hτ) hσ
  have h1 : (τ⁻¹ * σ).toP x = x := by
    show τ.toP⁻¹ (σ.toP x) = x
    rw [h, ← Equiv.Perm.mul_apply, inv_mul_cancel]; rfl
  exact (inv_mul_eq_one.mp (elation_eq_one hn hca hmem hxa h1)).symm

/-! ## Orbits of a group of elations -/

section orbits

variable (E : Subgroup (Collineation pl)) [Fintype E]

/-- The `E`-orbit of a point. -/
noncomputable def orb (x : P) : Finset P := univ.image fun e : E => (e : Collineation pl).toP x

variable {E}

lemma mem_orb {x y : P} : y ∈ orb E x ↔ ∃ e : E, (e : Collineation pl).toP x = y := by
  simp [orb]

lemma orb_symm {x y : P} (h : y ∈ orb E x) : x ∈ orb E y := by
  obtain ⟨e, rfl⟩ := mem_orb.1 h
  refine mem_orb.2 ⟨e⁻¹, ?_⟩
  show (e : Collineation pl).toP⁻¹ ((e : Collineation pl).toP x) = x
  simp

lemma orb_trans {x y z : P} (h1 : y ∈ orb E x) (h2 : z ∈ orb E y) : z ∈ orb E x := by
  obtain ⟨e, rfl⟩ := mem_orb.1 h1
  obtain ⟨e', rfl⟩ := mem_orb.1 h2
  exact mem_orb.2 ⟨e' * e, rfl⟩

lemma card_orb (hn : 2 ≤ n) (hca : pl.inc c a) (hE : E ≤ pl.elations c a) {x : P}
    (hxa : ¬ pl.inc x a) : (orb E x).card = Fintype.card E := by
  rw [orb, Finset.card_image_of_injective, Finset.card_univ]
  intro e e' h
  exact Subtype.ext (elation_inj hn hca (hE e.2) (hE e'.2) hxa h)

lemma orb_subset (hca : pl.inc c a) (hE : E ≤ pl.elations c a) {g : L} (hcg : pl.inc c g)
    {x : P} (hx : x ∈ pl.offPts a g) : orb E x ⊆ pl.offPts a g := by
  intro y hy
  obtain ⟨e, rfl⟩ := mem_orb.1 hy
  simp only [offPts, mem_filter, mem_univ, true_and] at hx ⊢
  rw [elation_inc_iff (hE e.2) hcg, elation_inc_iff (hE e.2) hca]
  exact hx

/-- If `2 |E| = n`, the points of a line `g ≠ a` through `c` off `a` form two `E`-orbits. -/
lemma two_orbits (hn : 2 ≤ n) (hca : pl.inc c a) (hE : E ≤ pl.elations c a)
    (hq : Fintype.card E * 2 = n) {g : L} (hcg : pl.inc c g) (hga : g ≠ a) {x y z : P}
    (hx : x ∈ pl.offPts a g) (hy : y ∈ pl.offPts a g) (hz : z ∈ pl.offPts a g)
    (hyx : y ∉ orb E x) (hzx : z ∉ orb E x) : z ∈ orb E y := by
  have hoff : ∀ w ∈ pl.offPts a g, ¬ pl.inc w a := by
    intro w hw
    simp only [offPts, mem_filter, mem_univ, true_and] at hw
    exact hw.2
  have hdisj : Disjoint (orb E x) (orb E y) := by
    rw [Finset.disjoint_left]
    intro w hwx hwy
    exact hyx (orb_trans hwx (orb_symm hwy))
  have hsub : orb E x ∪ orb E y ⊆ pl.offPts a g :=
    Finset.union_subset (orb_subset hca hE hcg hx) (orb_subset hca hE hcg hy)
  have hcard : (pl.offPts a g).card ≤ (orb E x ∪ orb E y).card := by
    rw [Finset.card_union_of_disjoint hdisj, card_orb hn hca hE (hoff x hx),
      card_orb hn hca hE (hoff y hy), pl.card_offPts hca hcg hga]
    omega
  have heq := Finset.eq_of_subset_of_card_le hsub hcard
  rw [← heq] at hz
  rcases Finset.mem_union.1 hz with h | h
  · exact absurd h hzx
  · exact h

end orbits

/-! ## The double count -/

/-- A line `m ≠ a` through a point `R ∈ a` and the map `g ↦ m ∩ g`. -/
lemma exists_transversal (hn : 1 ≤ n) (R : P) (a : L) :
    ∃ (m : L) (A : L → P), pl.inc R m ∧ m ≠ a ∧ ∀ g, pl.inc (A g) m ∧ pl.inc (A g) g := by
  obtain ⟨m, hRm, hma⟩ := pl.exists_line_ne hn R a
  have hA : ∀ g, ∃ x, pl.inc x m ∧ pl.inc x g := fun g => pl.exists_point m g
  choose A hA using hA
  exact ⟨m, A, hRm, hma, hA⟩

/-- Steps (2)–(3) of the paper: for two points `R ≠ R'` of `a \ {c}` and lines `m ∋ R`,
`m' ∋ R'` other than `a`, the points `m ∩ g` and `m' ∩ g` are in the same `E`-orbit for exactly
`|E|` lines `g ≠ a` through `c`. -/
theorem card_same (hn : 2 ≤ n) (hca : pl.inc c a) (E : Subgroup (Collineation pl)) [Fintype E]
    (hE : E ≤ pl.elations c a) {R R' : P} (hRR' : R ≠ R') (hRa : pl.inc R a)
    (hR'a : pl.inc R' a) (hRc : R ≠ c) (hR'c : R' ≠ c) {m m' : L} {A A' : L → P}
    (hRm : pl.inc R m) (hma : m ≠ a) (hA : ∀ g, pl.inc (A g) m ∧ pl.inc (A g) g)
    (hR'm' : pl.inc R' m') (hm'a : m' ≠ a) (hA' : ∀ g, pl.inc (A' g) m' ∧ pl.inc (A' g) g) :
    ((pl.linesThrough c a).filter fun g => A' g ∈ orb E (A g)).card = Fintype.card E := by
  set G := pl.linesThrough c a with hGdef
  have hcm : ¬ pl.inc c m := fun h => hma (pl.eq_of_inc_inc hRc hRm h hRa hca)
  have hAoff : ∀ g ∈ G, ¬ pl.inc (A g) a := by
    intro g hg h
    simp only [hGdef, linesThrough, mem_filter, mem_univ, true_and] at hg
    have h' : A g = c := pl.pt_eq_of_inc_inc hg.2 (hA g).2 h hg.1 hca
    exact hcm (h' ▸ (hA g).1)
  -- the number of pairs `(e, e')` with `e (m ∩ g) = e' (m' ∩ g)`, for a fixed `g`
  have hinner1 : ∀ g ∈ G, (∑ e' : E, ∑ e : E,
      if (e : Collineation pl).toP (A g) = (e' : Collineation pl).toP (A' g) then 1 else 0)
      = if A' g ∈ orb E (A g) then Fintype.card E else 0 := by
    intro g hg
    split_ifs with hsame
    · obtain ⟨e₀, he₀⟩ := mem_orb.1 hsame
      have hone : ∀ e' : E, (∑ e : E,
          if (e : Collineation pl).toP (A g) = (e' : Collineation pl).toP (A' g) then 1 else 0)
          = 1 := by
        intro e'
        have hiff : ∀ e : E, (e : Collineation pl).toP (A g) = (e' : Collineation pl).toP (A' g)
            ↔ e = e' * e₀ := by
          intro e
          rw [← he₀]
          constructor
          · intro h
            exact Subtype.ext (elation_inj hn hca (hE e.2) (hE (e' * e₀).2) (hAoff g hg) h)
          · rintro rfl
            rfl
        simp only [hiff]
        simp
      simp only [hone]
      simp
    · apply Finset.sum_eq_zero
      intro e' _
      apply Finset.sum_eq_zero
      intro e _
      split_ifs with h
      · exfalso
        apply hsame
        refine mem_orb.2 ⟨e'⁻¹ * e, ?_⟩
        show (e' : Collineation pl).toP⁻¹ ((e : Collineation pl).toP (A g)) = A' g
        rw [h, ← Equiv.Perm.mul_apply, inv_mul_cancel]; rfl
      · rfl
  -- for a fixed pair `(e, e')`, exactly one `g`
  have hinner2 : ∀ e e' : E, (∑ g ∈ G,
      if (e : Collineation pl).toP (A g) = (e' : Collineation pl).toP (A' g) then 1 else 0) = 1 := by
    intro e e'
    rw [Finset.sum_boole, Nat.cast_id]
    have hel : (e : Collineation pl) ∈ pl.elations c a := hE e.2
    have hel' : (e' : Collineation pl) ∈ pl.elations c a := hE e'.2
    set M := (e : Collineation pl).toL m with hMdef
    set M' := (e' : Collineation pl).toL m' with hM'def
    have hRM : pl.inc R M := by
      have h := (e : Collineation pl).inc_iff R m
      rw [hel.1 R hRa] at h
      exact h.mpr hRm
    have hR'M' : pl.inc R' M' := by
      have h := (e' : Collineation pl).inc_iff R' m'
      rw [hel'.1 R' hR'a] at h
      exact h.mpr hR'm'
    have hMa : M ≠ a := by
      intro h
      apply hma
      exact (e : Collineation pl).toL.injective (h.trans (hel.2 a hca).symm)
    have hM'a : M' ≠ a := by
      intro h
      apply hm'a
      exact (e' : Collineation pl).toL.injective (h.trans (hel'.2 a hca).symm)
    have hcM : ¬ pl.inc c M := fun h => hMa (pl.eq_of_inc_inc hRc hRM h hRa hca)
    have hcM' : ¬ pl.inc c M' := fun h => hM'a (pl.eq_of_inc_inc hR'c hR'M' h hR'a hca)
    have hMM' : M ≠ M' := by
      intro h
      have hR'M : pl.inc R' M := h ▸ hR'M'
      exact hMa (pl.eq_of_inc_inc hRR' hRM hR'M hRa hR'a)
    obtain ⟨Z, ⟨hZM, hZM'⟩, -⟩ := pl.point_on M M' hMM'
    have hZa : ¬ pl.inc Z a := by
      intro hZa
      have h1 : Z = R := pl.pt_eq_of_inc_inc hMa hZM hZa hRM hRa
      have h2 : Z = R' := pl.pt_eq_of_inc_inc hM'a hZM' hZa hR'M' hR'a
      exact hRR' (h1.symm.trans h2)
    have hcZ : c ≠ Z := fun h => hZa (h ▸ hca)
    obtain ⟨g₀, ⟨hcg₀, hZg₀⟩, -⟩ := pl.line_through c Z hcZ
    have hg₀a : g₀ ≠ a := fun h => hZa (h ▸ hZg₀)
    have himg : ∀ g, pl.inc c g →
        pl.inc ((e : Collineation pl).toP (A g)) M ∧ pl.inc ((e : Collineation pl).toP (A g)) g :=
      fun g hcg => ⟨((e : Collineation pl).inc_iff _ _).mpr (hA g).1,
        (elation_inc_iff hel hcg _).mpr (hA g).2⟩
    have himg' : ∀ g, pl.inc c g →
        pl.inc ((e' : Collineation pl).toP (A' g)) M' ∧
          pl.inc ((e' : Collineation pl).toP (A' g)) g :=
      fun g hcg => ⟨((e' : Collineation pl).inc_iff _ _).mpr (hA' g).1,
        (elation_inc_iff hel' hcg _).mpr (hA' g).2⟩
    rw [Finset.card_eq_one]
    refine ⟨g₀, ?_⟩
    ext g
    simp only [hGdef, linesThrough, mem_filter, mem_univ, true_and, mem_singleton]
    constructor
    · rintro ⟨⟨hcg, -⟩, heq⟩
      have hW' : pl.inc ((e : Collineation pl).toP (A g)) M' := by
        rw [heq]; exact (himg' g hcg).1
      have hW : (e : Collineation pl).toP (A g) = Z :=
        pl.pt_eq_of_inc_inc hMM' (himg g hcg).1 hW' hZM hZM'
      have hZg : pl.inc Z g := hW ▸ (himg g hcg).2
      exact pl.eq_of_inc_inc hcZ hcg hZg hcg₀ hZg₀
    · rintro rfl
      refine ⟨⟨hcg₀, hg₀a⟩, ?_⟩
      have hMg : M ≠ g := fun h => hcM (h ▸ hcg₀)
      have hM'g : M' ≠ g := fun h => hcM' (h ▸ hcg₀)
      have h1 : (e : Collineation pl).toP (A g) = Z :=
        pl.pt_eq_of_inc_inc hMg (himg g hcg₀).1 (himg g hcg₀).2 hZM hZg₀
      have h2 : (e' : Collineation pl).toP (A' g) = Z :=
        pl.pt_eq_of_inc_inc hM'g (himg' g hcg₀).1 (himg' g hcg₀).2 hZM' hZg₀
      rw [h1, h2]
  -- double count
  have htot : (∑ g ∈ G, ∑ e' : E, ∑ e : E,
      if (e : Collineation pl).toP (A g) = (e' : Collineation pl).toP (A' g) then 1 else 0)
      = ∑ e' : E, ∑ e : E, ∑ g ∈ G,
      if (e : Collineation pl).toP (A g) = (e' : Collineation pl).toP (A' g) then 1 else 0 := by
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun e' _ => Finset.sum_comm
  rw [Finset.sum_congr rfl hinner1] at htot
  simp only [hinner2] at htot
  rw [Finset.sum_ite, Finset.sum_const, Finset.sum_const_zero] at htot
  simp only [smul_eq_mul, add_zero, Finset.sum_const, Finset.card_univ, mul_one] at htot
  have hpos : 0 < Fintype.card E := Fintype.card_pos_iff.mpr ⟨1⟩
  exact Nat.eq_of_mul_eq_mul_right hpos htot

/-! ## Theorem 1.1 -/

/-- If `E` is a group of elations with centre `c` and axis `a` and `2 |E| = n ≥ 3`, then
`4 ∣ n`. -/
theorem four_dvd_of_half_elation_group (hn : 3 ≤ n) (hca : pl.inc c a)
    (E : Subgroup (Collineation pl)) (hE : E ≤ pl.elations c a) (hcard : 2 * Nat.card E = n) :
    4 ∣ n := by
  have : Fintype E := Fintype.ofFinite E
  have hq : Fintype.card E * 2 = n := by rw [← Nat.card_eq_fintype_card]; omega
  have h3 : 2 < ((univ.filter fun x => pl.inc x a).erase c).card := by
    rw [Finset.card_erase_of_mem (by simpa using hca), pl.card_on_line]; omega
  obtain ⟨R₀, h₀, R₁, h₁, R₂, h₂, h01, h02, h12⟩ := Finset.two_lt_card.mp h3
  simp only [mem_erase, mem_filter, mem_univ, true_and] at h₀ h₁ h₂
  obtain ⟨m₀, A₀, hRm₀, hm₀a, hA₀⟩ := pl.exists_transversal (by omega) R₀ a
  obtain ⟨m₁, A₁, hRm₁, hm₁a, hA₁⟩ := pl.exists_transversal (by omega) R₁ a
  obtain ⟨m₂, A₂, hRm₂, hm₂a, hA₂⟩ := pl.exists_transversal (by omega) R₂ a
  have hn2 : 2 ≤ n := by omega
  have hs01 := card_same hn2 hca E hE h01 h₀.2 h₁.2 h₀.1 h₁.1 hRm₀ hm₀a hA₀ hRm₁ hm₁a hA₁
  have hs02 := card_same hn2 hca E hE h02 h₀.2 h₂.2 h₀.1 h₂.1 hRm₀ hm₀a hA₀ hRm₂ hm₂a hA₂
  have hs12 := card_same hn2 hca E hE h12 h₁.2 h₂.2 h₁.1 h₂.1 hRm₁ hm₁a hA₁ hRm₂ hm₂a hA₂
  set G := pl.linesThrough c a with hGdef
  have hG : G.card = n := pl.card_linesThrough hca
  -- the `±1` vectors
  let s : Prop → ℤ := fun p => if p then 1 else -1
  have hs_pm : ∀ p : Prop, s p = 1 ∨ s p = -1 := by
    intro p
    by_cases hp : p
    · left; simp [s, hp]
    · right; simp [s, hp]
  have hsum : ∀ p : L → Prop, (G.filter p).card = Fintype.card E → ∑ g ∈ G, s (p g) = 0 := by
    intro p hp
    have hsplit := Finset.card_filter_add_card_filter_not (s := G) p
    have h0 : ((G.filter p).card : ℤ) + -((G.filter fun g => ¬ p g).card : ℤ) = 0 := by
      omega
    simp only [s]
    rw [Finset.sum_ite, Finset.sum_const, Finset.sum_const]
    simp only [nsmul_eq_mul, mul_one, mul_neg]
    convert h0
  -- membership in `offPts`
  have hoff : ∀ g ∈ G, ∀ (R : P) (mR : L) (AR : L → P), pl.inc R a → R ≠ c → pl.inc R mR →
      mR ≠ a → (∀ g, pl.inc (AR g) mR ∧ pl.inc (AR g) g) → AR g ∈ pl.offPts a g := by
    intro g hg R mR AR hRa hRc hRm hma hA
    simp only [hGdef, linesThrough, mem_filter, mem_univ, true_and] at hg
    simp only [offPts, mem_filter, mem_univ, true_and]
    refine ⟨(hA g).2, fun h => ?_⟩
    have h' : AR g = c := pl.pt_eq_of_inc_inc hg.2 (hA g).2 h hg.1 hca
    have hcm : pl.inc c mR := h' ▸ (hA g).1
    exact hma (pl.eq_of_inc_inc hRc hRm hcm hRa hca)
  have hrel : ∀ g ∈ G, s (A₂ g ∈ orb E (A₁ g)) =
      s (A₁ g ∈ orb E (A₀ g)) * s (A₂ g ∈ orb E (A₀ g)) := by
    intro g hg
    have hgG := hg
    simp only [hGdef, linesThrough, mem_filter, mem_univ, true_and] at hgG
    by_cases b : A₁ g ∈ orb E (A₀ g) <;> by_cases b' : A₂ g ∈ orb E (A₀ g)
    · have h : A₂ g ∈ orb E (A₁ g) := orb_trans (orb_symm b) b'
      simp [s, h, b, b']
    · have h : A₂ g ∉ orb E (A₁ g) := fun h => b' (orb_trans b h)
      simp [s, h, b, b']
    · have h : A₂ g ∉ orb E (A₁ g) := fun h => b (orb_trans b' (orb_symm h))
      simp [s, h, b, b']
    · have h : A₂ g ∈ orb E (A₁ g) :=
        two_orbits hn2 hca hE hq hgG.1 hgG.2
          (hoff g hg R₀ m₀ A₀ h₀.2 h₀.1 hRm₀ hm₀a hA₀)
          (hoff g hg R₁ m₁ A₁ h₁.2 h₁.1 hRm₁ hm₁a hA₁)
          (hoff g hg R₂ m₂ A₂ h₂.2 h₂.1 hRm₂ hm₂a hA₂) b b'
      simp [s, h, b, b']
  have h4 := four_dvd_card_of_orthogonal G (fun _ => 1) (fun g => s (A₁ g ∈ orb E (A₀ g)))
    (fun g => s (A₂ g ∈ orb E (A₀ g))) (fun _ _ => Or.inl rfl) (fun g _ => hs_pm _)
    (fun g _ => hs_pm _) (by simpa using hsum _ (by convert hs01)) (by simpa using hsum _ (by convert hs02))
    (by rw [← Finset.sum_congr rfl hrel]; exact hsum _ (by convert hs12))
  rw [hG] at h4
  exact_mod_cast h4

/-- **Theorem 1.1.** Let `n ≡ 2 (mod 4)`, `n > 2`. A projective plane of order `n` has no group
of elations of order `n / 2` with a common centre and a common axis. -/
theorem no_half_elation_group (hn4 : n % 4 = 2) (hn : 2 < n) (hca : pl.inc c a)
    (E : Subgroup (Collineation pl)) (hE : E ≤ pl.elations c a) : Nat.card E ≠ n / 2 := by
  intro h
  have := four_dvd_of_half_elation_group (by omega) hca E hE (by omega)
  omega

/-- **Corollary 1.2** (general form). If `n = 2p` with `p > 1` odd, there is no elation of order
`p` (with centre `c` and axis `a`, `c ∈ a`). -/
theorem orderOf_elation_ne {p : ℕ} (hp : Odd p) (hp1 : 1 < p) (hn : n = 2 * p)
    (hca : pl.inc c a) {σ : Collineation pl} (hσ : σ ∈ pl.elations c a) : orderOf σ ≠ p := by
  intro h
  obtain ⟨k, rfl⟩ := hp
  refine no_half_elation_group (by omega) (by omega) hca (Subgroup.zpowers σ)
    (Subgroup.zpowers_le.mpr hσ) ?_
  rw [Nat.card_zpowers, h]
  omega

/-- **Corollary 1.2.** Let `p` be an odd prime. In a projective plane of order `2p`, an elation
`σ` (centre `c`, axis `a`, `c ∈ a`) with `σ ^ p = 1` is the identity. -/
theorem elation_eq_one_of_pow_prime {p : ℕ} (hp : p.Prime) (hp2 : p ≠ 2) (hn : n = 2 * p)
    (hca : pl.inc c a) {σ : Collineation pl} (hσ : σ ∈ pl.elations c a) (hpow : σ ^ p = 1) :
    σ = 1 := by
  by_contra hne
  have := Fact.mk hp
  exact orderOf_elation_ne (hp.odd_of_ne_two hp2) hp.one_lt hn hca hσ (orderOf_eq_prime hpow hne)

end ProjectivePlane

end Order26
