import Order26.Count61
import Order26.Lemma51
import Order26.Transversal

/-!
# Lemma 6.1: the representatives of the regular orbits (proof of `Reduction75''`)

For `H` of order `75` and `ρ` of type A7, with `ι`, `α` as in `exists_iota_alpha`, this file
constructs `ρ`-equivariant representatives `p`, `ℓ` of the `28 + 28` regular `E`-orbits
(`25` general orbits indexed by `Gen`, `3` side orbits / pencils indexed by `ℤ₃`) and proves all
conditions of `G75.Setup.CondsF`. So `Reduction75''` holds (`reduction75''_holds`), and
Theorem 1.5 (2) needs no hand hypothesis besides Cigić's results.

Geometry used (the triangle `T` of vertices `c, d₁, d₂` and sides `a, s₂, s₃`):
* general lines (through no vertex): `625` of them; sides: `3`; pencil lines (through exactly one
  vertex, not a side): `75`; points on the sides other than the vertices: `75`;
* `E` acts freely on non-vertex points and on non-side lines; `ρ` fixes no vertex, so its fixed
  points and fixed lines are general;
* the `E`-orbit of a side point is the set of the `25` non-vertex points of its side, so a
  general line meets it once; dually for a pencil line and a general point.
-/

open Finset
open scoped Classical

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

namespace Order26

variable {P L : Type*} [Fintype P] [Fintype L] {pl : ProjectivePlane P L 26}

open Collineation

/-- A general line: through no vertex. -/
def IsGenL (H : Subgroup (Collineation pl)) (m : L) : Prop := ∀ v, IsVertex H v → ¬ pl.inc v m

/-- A side: a line through two distinct vertices. -/
def IsSideL (H : Subgroup (Collineation pl)) (m : L) : Prop :=
  ∃ v w, IsVertex H v ∧ IsVertex H w ∧ v ≠ w ∧ pl.inc v m ∧ pl.inc w m

/-- The triangle data. -/
structure Tri (H : Subgroup (Collineation pl)) (c d₁ d₂ : P) (a s₂ s₃ : L) : Prop where
  hca : ¬ pl.inc c a
  hd1 : pl.inc d₁ a
  hd2 : pl.inc d₂ a
  hd : d₁ ≠ d₂
  hc2 : pl.inc c s₂
  hd12 : pl.inc d₁ s₂
  hc3 : pl.inc c s₃
  hd23 : pl.inc d₂ s₃
  hV : ∀ x, IsVertex H x ↔ x = c ∨ x = d₁ ∨ x = d₂
  hG : ∀ x, IsGeneral H x ↔ ¬ pl.inc x a ∧ ¬ pl.inc x s₂ ∧ ¬ pl.inc x s₃

lemma exists_tri (hC : Cigic pl) {H : Subgroup (Collineation pl)} (hH : Nat.card H = 75) :
    ∃ (c d₁ d₂ : P) (a s₂ s₃ : L), Tri H c d₁ d₂ a s₂ s₃ := by
  obtain ⟨c, d₁, d₂, a, s₂, s₃, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10⟩ := triangle hC hH
  exact ⟨c, d₁, d₂, a, s₂, s₃, ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10⟩⟩

namespace Tri

variable {H : Subgroup (Collineation pl)} {c d₁ d₂ : P} {a s₂ s₃ : L}

lemma hcd1 (t : Tri H c d₁ d₂ a s₂ s₃) : c ≠ d₁ := fun h => t.hca (h ▸ t.hd1)
lemma hcd2 (t : Tri H c d₁ d₂ a s₂ s₃) : c ≠ d₂ := fun h => t.hca (h ▸ t.hd2)
lemma ha2 (t : Tri H c d₁ d₂ a s₂ s₃) : a ≠ s₂ := fun h => t.hca (h ▸ t.hc2)
lemma ha3 (t : Tri H c d₁ d₂ a s₂ s₃) : a ≠ s₃ := fun h => t.hca (h ▸ t.hc3)
lemma h23 (t : Tri H c d₁ d₂ a s₂ s₃) : s₂ ≠ s₃ := by
  intro h
  have hd23 := t.hd23
  rw [← h] at hd23
  exact t.ha2 (line_unique t.hd t.hd1 t.hd2 t.hd12 hd23)
lemma vc (t : Tri H c d₁ d₂ a s₂ s₃) : IsVertex H c := (t.hV c).2 (Or.inl rfl)
lemma vd1 (t : Tri H c d₁ d₂ a s₂ s₃) : IsVertex H d₁ := (t.hV d₁).2 (Or.inr (Or.inl rfl))
lemma vd2 (t : Tri H c d₁ d₂ a s₂ s₃) : IsVertex H d₂ := (t.hV d₂).2 (Or.inr (Or.inr rfl))

lemma genL_iff (t : Tri H c d₁ d₂ a s₂ s₃) (m : L) :
    IsGenL H m ↔ ¬ pl.inc c m ∧ ¬ pl.inc d₁ m ∧ ¬ pl.inc d₂ m := by
  constructor
  · intro h; exact ⟨h c t.vc, h d₁ t.vd1, h d₂ t.vd2⟩
  · rintro ⟨h1, h2, h3⟩ v hv
    rcases (t.hV v).1 hv with rfl | rfl | rfl <;> assumption

lemma side_iff (t : Tri H c d₁ d₂ a s₂ s₃) (m : L) :
    IsSideL H m ↔ m = a ∨ m = s₂ ∨ m = s₃ := by
  have hd1 := t.hd1
  have hd2 := t.hd2
  have hc2 := t.hc2
  have hd12 := t.hd12
  have hc3 := t.hc3
  have hd23 := t.hd23
  constructor
  · rintro ⟨v, w, hv, hw, hvw, hvm, hwm⟩
    rcases (t.hV v).1 hv with rfl | rfl | rfl <;> rcases (t.hV w).1 hw with rfl | rfl | rfl <;>
      first
      | exact absurd rfl hvw
      | exact Or.inl (line_unique hvw hvm hwm (by assumption) (by assumption))
      | exact Or.inr (Or.inl (line_unique hvw hvm hwm (by assumption) (by assumption)))
      | exact Or.inr (Or.inr (line_unique hvw hvm hwm (by assumption) (by assumption)))
  · rintro (rfl | rfl | rfl)
    · exact ⟨d₁, d₂, t.vd1, t.vd2, t.hd, hd1, hd2⟩
    · exact ⟨c, d₁, t.vc, t.vd1, t.hcd1, hc2, hd12⟩
    · exact ⟨c, d₂, t.vc, t.vd2, t.hcd2, hc3, hd23⟩

lemma side_not_gen (t : Tri H c d₁ d₂ a s₂ s₃) {m : L} (hm : IsSideL H m) : ¬ IsGenL H m := by
  obtain ⟨v, w, hv, -, -, hvm, -⟩ := hm
  exact fun h => h v hv hvm

/-- No line contains three distinct vertices. -/
lemma three (t : Tri H c d₁ d₂ a s₂ s₃) {p q r : P} {m : L} (hp : IsVertex H p)
    (hq : IsVertex H q) (hr : IsVertex H r) (hpq : p ≠ q) (hpr : p ≠ r) (hqr : q ≠ r)
    (hpm : pl.inc p m) (hqm : pl.inc q m) (hrm : pl.inc r m) : False := by
  have hsub : ({p, q, r} : Finset P) ⊆ {c, d₁, d₂} := by
    intro x hx
    simp only [mem_insert, mem_singleton] at hx ⊢
    rcases hx with rfl | rfl | rfl
    · exact (t.hV _).1 hp
    · exact (t.hV _).1 hq
    · exact (t.hV _).1 hr
  have hcard : ({p, q, r} : Finset P).card = 3 := by
    rw [card_insert_of_notMem (by simp [hpq, hpr]), card_pair hqr]
  have heq := eq_of_subset_of_card_le hsub (by rw [hcard]; exact card_le_three)
  have hon : ∀ x ∈ ({c, d₁, d₂} : Finset P), pl.inc x m := by
    rw [← heq]
    intro x hx
    simp only [mem_insert, mem_singleton] at hx
    rcases hx with rfl | rfl | rfl <;> assumption
  have hla := line_unique t.hd (hon d₁ (by simp)) (hon d₂ (by simp)) t.hd1 t.hd2
  exact t.hca (hla ▸ hon c (by simp))

/-- There are `625` general lines. -/
lemma card_genL (t : Tri H c d₁ d₂ a s₂ s₃) : (univ.filter fun m => IsGenL H m).card = 625 := by
  have i12 : (univ.filter fun m => pl.inc d₁ m) ∩ (univ.filter fun m => pl.inc d₂ m) = {a} := by
    ext m
    simp only [mem_inter, mem_filter, mem_univ, true_and, mem_singleton]
    constructor
    · rintro ⟨h1, h2⟩; exact line_unique t.hd h1 h2 t.hd1 t.hd2
    · rintro rfl; exact ⟨t.hd1, t.hd2⟩
  have i3 : ((univ.filter fun m => pl.inc d₁ m) ∪ (univ.filter fun m => pl.inc d₂ m)) ∩
      (univ.filter fun m => pl.inc c m) = {s₂, s₃} := by
    ext m
    rw [mem_inter, mem_union, mem_filter, mem_filter, mem_filter, mem_insert, mem_singleton]
    constructor
    · rintro ⟨h1 | h1, -, h2⟩
      · exact Or.inl (line_unique t.hcd1.symm h1.2 h2 t.hd12 t.hc2)
      · exact Or.inr (line_unique t.hcd2.symm h1.2 h2 t.hd23 t.hc3)
    · rintro (rfl | rfl)
      · exact ⟨Or.inl ⟨mem_univ _, t.hd12⟩, mem_univ _, t.hc2⟩
      · exact ⟨Or.inr ⟨mem_univ _, t.hd23⟩, mem_univ _, t.hc3⟩
  have u1 := card_union_add_card_inter (univ.filter fun m => pl.inc d₁ m)
    (univ.filter fun m => pl.inc d₂ m)
  have u2 := card_union_add_card_inter ((univ.filter fun m => pl.inc d₁ m) ∪
    (univ.filter fun m => pl.inc d₂ m)) (univ.filter fun m => pl.inc c m)
  rw [i12, card_singleton, pl.card_through, pl.card_through] at u1
  rw [i3, card_pair t.h23, pl.card_through] at u2
  have e1 : (univ.filter fun m => pl.inc d₁ m ∨ pl.inc d₂ m ∨ pl.inc c m) =
      ((univ.filter fun m => pl.inc d₁ m) ∪ (univ.filter fun m => pl.inc d₂ m)) ∪
        (univ.filter fun m => pl.inc c m) := by
    rw [← filter_or, ← filter_or]
    exact filter_congr fun _ _ => by tauto
  have hsplit := card_filter_add_card_filter_not (s := (univ : Finset L))
    (p := fun m => pl.inc d₁ m ∨ pl.inc d₂ m ∨ pl.inc c m)
  rw [card_univ, show Fintype.card L = 703 by rw [pl.card_lines]; norm_num, e1] at hsplit
  have e : (univ.filter fun m => IsGenL H m) =
      univ.filter fun m => ¬ (pl.inc d₁ m ∨ pl.inc d₂ m ∨ pl.inc c m) :=
    filter_congr fun m _ => by rw [t.genL_iff m]; tauto
  rw [e]
  omega

lemma sides_eq (t : Tri H c d₁ d₂ a s₂ s₃) :
    (univ.filter fun m => IsSideL H m) = {a, s₂, s₃} := by
  ext m
  simp only [mem_filter, mem_univ, true_and, mem_insert, mem_singleton, t.side_iff]

lemma card_sides3 (t : Tri H c d₁ d₂ a s₂ s₃) : (univ.filter fun m => IsSideL H m).card = 3 := by
  rw [t.sides_eq, card_insert_of_notMem (by simp [t.ha2, t.ha3]), card_pair t.h23]

lemma vertices_eq (t : Tri H c d₁ d₂ a s₂ s₃) :
    (univ.filter fun x => IsVertex H x) = {c, d₁, d₂} := by
  ext x
  simp only [mem_filter, mem_univ, true_and, mem_insert, mem_singleton, t.hV]

lemma card_vertices (t : Tri H c d₁ d₂ a s₂ s₃) :
    (univ.filter fun x => IsVertex H x).card = 3 := by
  rw [t.vertices_eq, card_insert_of_notMem (by simp [t.hcd1, t.hcd2]), card_pair t.hd]

/-- `75` pencil lines (through a vertex, not a side). -/
lemma card_pencil (t : Tri H c d₁ d₂ a s₂ s₃) :
    (univ.filter fun m => ¬ IsGenL H m ∧ ¬ IsSideL H m).card = 75 := by
  have h1 := card_filter_add_card_filter_not (s := (univ : Finset L)) (p := fun m => IsGenL H m)
  have h2 := card_filter_add_card_filter_not (s := (univ.filter fun m => ¬ IsGenL H m))
    (p := fun m => IsSideL H m)
  rw [card_univ, show Fintype.card L = 703 by rw [pl.card_lines]; norm_num, t.card_genL] at h1
  rw [filter_filter, filter_filter] at h2
  have e : (univ.filter fun m => ¬ IsGenL H m ∧ IsSideL H m) = univ.filter fun m => IsSideL H m :=
    filter_congr fun m _ => ⟨fun h => h.2, fun h => ⟨t.side_not_gen h, h⟩⟩
  rw [e, t.card_sides3] at h2
  omega

/-- `75` side points (on a side, not a vertex). -/
lemma card_sidePts (hC : Cigic pl) (hH : Nat.card H = 75) (t : Tri H c d₁ d₂ a s₂ s₃) :
    (univ.filter fun x => ¬ IsGeneral H x ∧ ¬ IsVertex H x).card = 75 := by
  have h1 := card_filter_add_card_filter_not (s := (univ : Finset P)) (p := fun x => IsGeneral H x)
  have h2 := card_filter_add_card_filter_not (s := (univ.filter fun x => ¬ IsGeneral H x))
    (p := fun x => IsVertex H x)
  rw [card_univ, show Fintype.card P = 703 by rw [pl.card_points]; norm_num, card_general hC hH] at h1
  rw [filter_filter, filter_filter] at h2
  have e : (univ.filter fun x => ¬ IsGeneral H x ∧ IsVertex H x) =
      univ.filter fun x => IsVertex H x :=
    filter_congr fun x _ => ⟨fun h => h.2, fun h => ⟨fun hg => general_not_vertex hC hH hg h, h⟩⟩
  rw [e, t.card_vertices] at h2
  omega

end Tri

/-! ## The action of `H` -/

section maps

variable {H : Subgroup (Collineation pl)} {g : Collineation pl}

lemma vertex_maps_iff (hg : g ∈ H) {x : P} : IsVertex H (g.toP x) ↔ IsVertex H x := by
  constructor
  · intro h
    have := rho_maps_vertex (H.inv_mem hg) h
    simpa using this
  · exact rho_maps_vertex hg

lemma general_maps_iff (hg : g ∈ H) {x : P} : IsGeneral H (g.toP x) ↔ IsGeneral H x := by
  constructor
  · intro h
    have := general_maps (H.inv_mem hg) h
    simpa using this
  · exact general_maps hg

lemma genL_maps (hg : g ∈ H) {m : L} (hm : IsGenL H m) : IsGenL H (g.toL m) := by
  intro v hv hvm
  have h1 := (vertex_maps_iff (H.inv_mem hg)).2 hv
  apply hm _ h1
  have := (g⁻¹.inc_iff v (g.toL m)).2 hvm
  simpa using this

lemma genL_maps_iff (hg : g ∈ H) {m : L} : IsGenL H (g.toL m) ↔ IsGenL H m := by
  constructor
  · intro h
    have := genL_maps (H.inv_mem hg) h
    simpa using this
  · exact genL_maps hg

lemma sideL_maps (hg : g ∈ H) {m : L} (hm : IsSideL H m) : IsSideL H (g.toL m) := by
  obtain ⟨v, w, hv, hw, hvw, hvm, hwm⟩ := hm
  exact ⟨g.toP v, g.toP w, rho_maps_vertex hg hv, rho_maps_vertex hg hw,
    fun h => hvw (g.toP.injective h), (g.inc_iff v m).2 hvm, (g.inc_iff w m).2 hwm⟩

lemma sideL_maps_iff (hg : g ∈ H) {m : L} : IsSideL H (g.toL m) ↔ IsSideL H m := by
  constructor
  · intro h
    have := sideL_maps (H.inv_mem hg) h
    simpa using this
  · exact sideL_maps hg

end maps

/-! ## `E` on the sides and pencils -/

section orbits

variable {H : Subgroup (Collineation pl)} {c d₁ d₂ : P} {a s₂ s₃ : L}
  {ι : Multiplicative G75.E5 →* Collineation pl}

lemma iota_compL (x y : G75.E5) (m : L) :
    (ι (Multiplicative.ofAdd x)).toL ((ι (Multiplicative.ofAdd y)).toL m) =
      (ι (Multiplicative.ofAdd (x + y))).toL m := by
  rw [ofAdd_add, map_mul, mul_toL, Equiv.Perm.mul_apply]

lemma iota_zeroP (x : P) : (ι (Multiplicative.ofAdd (0 : G75.E5))).toP x = x := by
  rw [ofAdd_zero, map_one]; rfl

lemma iota_zeroL (m : L) : (ι (Multiplicative.ofAdd (0 : G75.E5))).toL m = m := by
  rw [ofAdd_zero, map_one]; rfl

lemma iota_vertex (hinj : Function.Injective ι) {v : P} (hv : IsVertex H v)
    (hιH : ∀ e, ι e ∈ H) (e : G75.E5) : (ι (Multiplicative.ofAdd e)).toP v = v := by
  by_cases he : e = 0
  · subst he; exact iota_zeroP v
  · exact hv _ (hιH _) (orderOf_iota hinj he)

lemma iota_side (hinj : Function.Injective ι) (hιH : ∀ e, ι e ∈ H) {m : L}
    (hm : IsSideL H m) (e : G75.E5) : (ι (Multiplicative.ofAdd e)).toL m = m := by
  obtain ⟨v, w, hv, hw, hvw, hvm, hwm⟩ := hm
  exact fixed_line_of_fixed_points _ (iota_vertex hinj hv hιH e) (iota_vertex hinj hw hιH e) hvw
    hvm hwm

lemma iota_cancelP (hC : Cigic pl) (hH : Nat.card H = 75) (hinj : Function.Injective ι)
    (hιH : ∀ e, ι e ∈ H) {x : P} (hx : ¬ IsVertex H x) {f f' : G75.E5}
    (h : (ι (Multiplicative.ofAdd f)).toP x = (ι (Multiplicative.ofAdd f')).toP x) : f = f' := by
  have h1 : (ι (Multiplicative.ofAdd (-f' + f))).toP x = x := by
    rw [← iota_comp, h, iota_comp, neg_add_cancel, iota_zeroP]
  have := iota_free hC hH hinj hιH hx h1
  rw [neg_add_eq_zero] at this
  exact this.symm

/-- `E` acts freely on the non-side lines. -/
lemma iota_freeL (hC : Cigic pl) (hH : Nat.card H = 75) (t : Tri H c d₁ d₂ a s₂ s₃)
    (hinj : Function.Injective ι) (hιH : ∀ e, ι e ∈ H) {m : L} (hm : ¬ IsSideL H m)
    {e : G75.E5} (he : (ι (Multiplicative.ofAdd e)).toL m = m) : e = 0 := by
  by_contra he0
  set τ := ι (Multiplicative.ofAdd e)
  have hτ5 : orderOf τ = 5 := orderOf_iota hinj he0
  have hfP : τ.fixedPts = {c, d₁, d₂} := by
    ext x
    rw [mem_fixedPts, mem_insert, mem_insert, mem_singleton, ← t.hV]
    exact ⟨fun hx => isVertex_of_fixed hC hH (hιH _) hτ5 hx, fun hx => hx _ (hιH _) hτ5⟩
  have hc3 : τ.fixedLines.card = 3 := by
    rw [← τ.card_fixedPts_eq_card_fixedLines (by norm_num), hfP,
      card_insert_of_notMem (by simp [t.hcd1, t.hcd2]), card_pair t.hd]
  have hsub : ({a, s₂, s₃} : Finset L) ⊆ τ.fixedLines := by
    intro s hs
    have hside : IsSideL H s := by
      rw [t.side_iff]; simpa only [mem_insert, mem_singleton] using hs
    exact mem_fixedLines.2 (iota_side hinj hιH hside e)
  have heq := eq_of_subset_of_card_le hsub (by
    rw [hc3, card_insert_of_notMem (by simp [t.ha2, t.ha3]), card_pair t.h23])
  have hm' : m ∈ ({a, s₂, s₃} : Finset L) := by rw [heq]; exact mem_fixedLines.2 he
  apply hm
  rw [t.side_iff]
  simpa only [mem_insert, mem_singleton] using hm'

lemma iota_cancelL (hC : Cigic pl) (hH : Nat.card H = 75) (t : Tri H c d₁ d₂ a s₂ s₃)
    (hinj : Function.Injective ι) (hιH : ∀ e, ι e ∈ H) {m : L} (hm : ¬ IsSideL H m)
    {f f' : G75.E5}
    (h : (ι (Multiplicative.ofAdd f)).toL m = (ι (Multiplicative.ofAdd f')).toL m) : f = f' := by
  have h1 : (ι (Multiplicative.ofAdd (-f' + f))).toL m = m := by
    rw [← iota_compL, h, iota_compL, neg_add_cancel, iota_zeroL]
  have := iota_freeL hC hH t hinj hιH hm h1
  rw [neg_add_eq_zero] at this
  exact this.symm

/-- In type A the fixed lines of `ρ` are general. -/
lemma fixL_general (t : Tri H c d₁ d₂ a s₂ s₃) {ρ : Collineation pl} (hρH : ρ ∈ H)
    (hρ : orderOf ρ = 3) (hcyc : ∀ x, IsVertex H x → ρ.toP x ≠ x) {m : L}
    (hm : ρ.toL m = m) : IsGenL H m := by
  intro v hv hvm
  have h3 : ∀ x, ρ.toP (ρ.toP (ρ.toP x)) = x := by
    intro x
    have := congrArg (fun g : Collineation pl => g.toP x) (pow_of_orderOf hρ)
    simpa [pow_toP, pow_succ] using this
  have hv1 := rho_maps_vertex hρH hv
  have hv2 := rho_maps_vertex hρH hv1
  have hm1 : pl.inc (ρ.toP v) m := by have := (ρ.inc_iff v m).2 hvm; rwa [hm] at this
  have hm2 : pl.inc (ρ.toP (ρ.toP v)) m := by
    have := (ρ.inc_iff _ m).2 hm1; rwa [hm] at this
  have n01 : v ≠ ρ.toP v := fun h => hcyc v hv h.symm
  have n12 : ρ.toP v ≠ ρ.toP (ρ.toP v) := fun h => hcyc _ hv1 h.symm
  have n02 : v ≠ ρ.toP (ρ.toP v) := by
    intro h
    apply hcyc v hv
    have := h3 v
    rw [← h] at this
    exact this
  exact t.three hv hv1 hv2 n01 n02 n12 hvm hm1 hm2

lemma nd1s3 (t : Tri H c d₁ d₂ a s₂ s₃) : ¬ pl.inc d₁ s₃ := fun h =>
  t.ha3 (line_unique t.hd t.hd1 t.hd2 h t.hd23)

lemma nd2s2 (t : Tri H c d₁ d₂ a s₂ s₃) : ¬ pl.inc d₂ s₂ := fun h =>
  t.ha2 (line_unique t.hd t.hd1 t.hd2 t.hd12 h)

/-- The `E`-orbit of a side point is the set of non-vertex points of its side. -/
lemma side_orbit (hC : Cigic pl) (hH : Nat.card H = 75) (t : Tri H c d₁ d₂ a s₂ s₃)
    (hinj : Function.Injective ι) (hιH : ∀ e, ι e ∈ H) {s : L} {w w' : P} (hw : IsVertex H w)
    (hw' : IsVertex H w') (hww : w ≠ w') (hws : pl.inc w s) (hw's : pl.inc w' s) {x : P}
    (hxs : pl.inc x s) (hxv : ¬ IsVertex H x) {z : P} (hzs : pl.inc z s) (hzv : ¬ IsVertex H z) :
    ∃ f, (ι (Multiplicative.ofAdd f)).toP x = z := by
  have hside : IsSideL H s := ⟨w, w', hw, hw', hww, hws, hw's⟩
  set NV := (univ.filter fun y => pl.inc y s).filter fun y => ¬ IsVertex H y with hNVd
  have hV2 : (univ.filter fun y => pl.inc y s).filter (fun y => IsVertex H y) = {w, w'} := by
    ext y
    simp only [mem_filter, mem_univ, true_and, mem_insert, mem_singleton]
    constructor
    · rintro ⟨hys, hyv⟩
      by_contra hne
      push Not at hne
      exact t.three hyv hw hw' hne.1 hne.2 hww hys hws hw's
    · rintro (rfl | rfl)
      · exact ⟨hws, hw⟩
      · exact ⟨hw's, hw'⟩
  have hNV : NV.card = 25 := by
    have := card_filter_add_card_filter_not (s := univ.filter fun y => pl.inc y s)
      (p := fun y => IsVertex H y)
    rw [hV2, card_pair hww, pl.card_on_line, ← hNVd] at this
    omega
  set O := univ.image fun f : G75.E5 => (ι (Multiplicative.ofAdd f)).toP x
  have hO : O.card = 25 := by
    rw [card_image_of_injective _ fun f f' h => iota_cancelP hC hH hinj hιH hxv h]
    rfl
  have hsub : O ⊆ NV := by
    intro y hy
    obtain ⟨f, -, rfl⟩ := mem_image.1 hy
    simp only [NV, mem_filter, mem_univ, true_and]
    refine ⟨?_, fun h => hxv ((vertex_maps_iff (hιH _)).1 h)⟩
    have := ((ι (Multiplicative.ofAdd f)).inc_iff x s).2 hxs
    rwa [iota_side hinj hιH hside f] at this
  have heq := eq_of_subset_of_card_le hsub (by rw [hO, hNV])
  have hz : z ∈ NV := by simp only [NV, mem_filter, mem_univ, true_and]; exact ⟨hzs, hzv⟩
  rw [← heq] at hz
  obtain ⟨f, -, hf⟩ := mem_image.1 hz
  exact ⟨f, hf⟩

/-- A side point and a general line: the cell has size `1`. -/
lemma side_cell (hC : Cigic pl) (hH : Nat.card H = 75) (t : Tri H c d₁ d₂ a s₂ s₃)
    (hinj : Function.Injective ι) (hιH : ∀ e, ι e ∈ H) {x : P}
    (hx : ¬ IsGeneral H x ∧ ¬ IsVertex H x) {m : L} (hm : IsGenL H m) :
    (univ.filter fun e => pl.inc ((ι (Multiplicative.ofAdd e)).toP x) m).card = 1 := by
  -- the side `s` through `x`, with its two vertices
  obtain ⟨s, w, w', hw, hw', hww, hws, hw's, hxs⟩ : ∃ s w w', IsVertex H w ∧ IsVertex H w' ∧
      w ≠ w' ∧ pl.inc w s ∧ pl.inc w' s ∧ pl.inc x s := by
    have h := hx.1
    rw [t.hG] at h
    by_cases h1 : pl.inc x a
    · exact ⟨a, d₁, d₂, t.vd1, t.vd2, t.hd, t.hd1, t.hd2, h1⟩
    by_cases h2 : pl.inc x s₂
    · exact ⟨s₂, c, d₁, t.vc, t.vd1, t.hcd1, t.hc2, t.hd12, h2⟩
    have h3 : pl.inc x s₃ := by by_contra h3; exact h ⟨h1, h2, h3⟩
    exact ⟨s₃, c, d₂, t.vc, t.vd2, t.hcd2, t.hc3, t.hd23, h3⟩
  have hside : IsSideL H s := ⟨w, w', hw, hw', hww, hws, hw's⟩
  have hms : s ≠ m := fun h => hm w hw (h ▸ hws)
  obtain ⟨z, ⟨hzs, hzm⟩, -⟩ := pl.point_on s m hms
  have hzv : ¬ IsVertex H z := fun h => hm z h hzm
  obtain ⟨f, hf⟩ := side_orbit hC hH t hinj hιH hw hw' hww hws hw's hxs hx.2 hzs hzv
  rw [card_eq_one]
  refine ⟨f, ?_⟩
  ext e
  simp only [mem_filter, mem_univ, true_and, mem_singleton]
  constructor
  · intro he
    have hes : pl.inc ((ι (Multiplicative.ofAdd e)).toP x) s := by
      have := ((ι (Multiplicative.ofAdd e)).inc_iff x s).2 hxs
      rwa [iota_side hinj hιH hside e] at this
    have := point_unique hms hzs hzm hes he
    exact iota_cancelP hC hH hinj hιH hx.2 (this.trans hf.symm)
  · rintro rfl; rw [hf]; exact hzm

/-- A pencil line and a general point: the cell has size `1`. -/
lemma pencil_cell (hC : Cigic pl) (hH : Nat.card H = 75) (t : Tri H c d₁ d₂ a s₂ s₃)
    (hinj : Function.Injective ι) (hιH : ∀ e, ι e ∈ H) {m : L}
    (hm : ¬ IsGenL H m ∧ ¬ IsSideL H m) {x : P} (hx : IsGeneral H x) :
    (univ.filter fun e => pl.inc ((ι (Multiplicative.ofAdd e)).toP x) m).card = 1 := by
  obtain ⟨w, hw, hwm⟩ : ∃ w, IsVertex H w ∧ pl.inc w m := by
    by_contra h
    push Not at h
    exact hm.1 fun v hv hvm => h v hv hvm
  set NS := (univ.filter fun l => pl.inc w l).filter fun l => ¬ IsSideL H l with hNSd
  have hS2 : ((univ.filter fun l => pl.inc w l).filter fun l => IsSideL H l).card = 2 := by
    have e : ((univ.filter fun l => pl.inc w l).filter fun l => IsSideL H l) =
        ({a, s₂, s₃} : Finset L).filter fun l => pl.inc w l := by
      ext l
      simp only [mem_filter, mem_univ, true_and, t.side_iff, mem_insert, mem_singleton]
      tauto
    rw [e]
    rcases (t.hV w).1 hw with rfl | rfl | rfl
    · rw [filter_insert, if_neg t.hca, filter_insert, if_pos t.hc2, filter_singleton,
        if_pos t.hc3, card_pair t.h23]
    · rw [filter_insert, if_pos t.hd1, filter_insert, if_pos t.hd12, filter_singleton,
        if_neg (nd1s3 t), card_insert_of_notMem (by simp [t.ha2]), card_insert_of_notMem
        (by simp), card_empty]
    · rw [filter_insert, if_pos t.hd2, filter_insert, if_neg (nd2s2 t), filter_singleton,
        if_pos t.hd23, card_pair t.ha3]
  have hNS : NS.card = 25 := by
    have := card_filter_add_card_filter_not (s := univ.filter fun l => pl.inc w l)
      (p := fun l => IsSideL H l)
    rw [hS2, pl.card_through, ← hNSd] at this
    omega
  set O := univ.image fun f : G75.E5 => (ι (Multiplicative.ofAdd f)).toL m
  have hO : O.card = 25 := by
    rw [card_image_of_injective _ fun f f' h => iota_cancelL hC hH t hinj hιH hm.2 h]
    rfl
  have hsub : O ⊆ NS := by
    intro l hl
    obtain ⟨f, -, rfl⟩ := mem_image.1 hl
    simp only [NS, mem_filter, mem_univ, true_and]
    refine ⟨?_, fun h => hm.2 ((sideL_maps_iff (hιH _)).1 h)⟩
    have := ((ι (Multiplicative.ofAdd f)).inc_iff w m).2 hwm
    rwa [iota_vertex hinj hw hιH f] at this
  have heq := eq_of_subset_of_card_le hsub (by rw [hO, hNS])
  have hxw : x ≠ w := fun h => general_not_vertex hC hH hx (h ▸ hw)
  obtain ⟨l, ⟨hxl, hwl⟩, -⟩ := pl.line_through x w hxw
  have hlside : ¬ IsSideL H l := by
    intro hl
    rw [t.side_iff] at hl
    have := (t.hG x).1 hx
    rcases hl with rfl | rfl | rfl
    · exact this.1 hxl
    · exact this.2.1 hxl
    · exact this.2.2 hxl
  have hl : l ∈ NS := by simp only [NS, mem_filter, mem_univ, true_and]; exact ⟨hwl, hlside⟩
  rw [← heq] at hl
  obtain ⟨f, -, hf⟩ := mem_image.1 hl
  rw [card_eq_one]
  refine ⟨-f, ?_⟩
  ext e
  simp only [mem_filter, mem_univ, true_and, mem_singleton]
  have key : pl.inc ((ι (Multiplicative.ofAdd e)).toP x) m ↔
      pl.inc x ((ι (Multiplicative.ofAdd (-e))).toL m) := by
    rw [← (ι (Multiplicative.ofAdd e)).inc_iff x, iota_compL, add_neg_cancel, iota_zeroL]
  rw [key]
  constructor
  · intro he
    have hw' : pl.inc w ((ι (Multiplicative.ofAdd (-e))).toL m) := by
      have := ((ι (Multiplicative.ofAdd (-e))).inc_iff w m).2 hwm
      rwa [iota_vertex hinj hw hιH] at this
    have h1 := line_unique hxw he hw' hxl hwl
    have h2 := iota_cancelL hC hH t hinj hιH hm.2 (h1.trans hf.symm)
    rw [← h2, neg_neg]
  · rintro rfl
    rw [neg_neg, hf]
    exact hxl

end orbits

/-! ## The representatives and the conditions of `G75.Setup.CondsF` -/

lemma subplane_card_through {n : ℕ} {P' L' : Type*} [Fintype P'] [Fintype L']
    {pl' : ProjectivePlane P' L' n} {S : Finset P'} {T : Finset L'} {m : ℕ}
    (hS : IsSubplane pl' S T m) {x : P'} (hx : x ∈ S) :
    (T.filter fun ℓ => pl'.inc x ℓ).card = m + 1 := by
  obtain ⟨sub, hinc⟩ := hS
  calc (T.filter fun ℓ => pl'.inc x ℓ).card
      = ((univ.filter fun ℓ : {ℓ // ℓ ∈ T} => sub.inc ⟨x, hx⟩ ℓ).map
          (Function.Embedding.subtype _)).card := by
        congr 1
        ext ℓ
        simp only [mem_filter, mem_map, mem_univ, true_and, Function.Embedding.coe_subtype, hinc]
        constructor
        · rintro ⟨hl, hi⟩; exact ⟨⟨ℓ, hl⟩, hi, rfl⟩
        · rintro ⟨y, hy, rfl⟩; exact ⟨y.2, hy⟩
    _ = m + 1 := by rw [card_map]; exact sub.card_through _

/-- `α` as a permutation of `E`. -/
def alphaPerm {α : G75.E5 →+ G75.E5} (hα : G75.IsFpf3 α) : Equiv.Perm G75.E5 where
  toFun := α
  invFun e := α (α e)
  left_inv e := hα.1 e
  right_inv e := hα.1 e

lemma alphaPerm_pow {α : G75.E5 →+ G75.E5} (hα : G75.IsFpf3 α) : alphaPerm hα ^ (3 ^ 1) = 1 := by
  refine Equiv.ext fun e => ?_
  rw [show (3 : ℕ) ^ 1 = 2 + 1 from rfl, pow_succ, pow_two, Equiv.Perm.mul_apply,
    Equiv.Perm.mul_apply, Equiv.Perm.one_apply]
  exact hα.1 e

/-- **Lemma 6.1, the representatives (`Reduction75''` holds).** For `H` of order `75`, `ρ` of
type A7, and `ι`, `α` as in `exists_iota_alpha`, there are `ρ`-equivariant representatives of
the `28 + 28` regular orbits satisfying all conditions of `G75.Setup.CondsF`. -/
theorem reduction75''_holds (hC : Cigic pl) : Reduction75'' pl := by
  intro H hH ρ hρH hρ hA7 ι α hinj hιH hHι hα hconj
  obtain ⟨c, d₁, d₂, a, s₂, s₃, t⟩ := exists_tri hC hH
  have hcyc : ∀ x, IsVertex H x → ρ.toP x ≠ x := by
    rcases rho_vertices hC hH hρH hρ with hB | hc
    · exfalso
      obtain ⟨x, hx, hρx⟩ := hA7.2
      exact hρx (hB x hx)
    · exact hc
  obtain ⟨T, hT⟩ := hA7.1
  have hr3P : ρ.toP ^ 3 = 1 := toP_pow_eq_one (pow_of_orderOf hρ)
  have hr3L : ρ.toL ^ 3 = 1 := by rw [← pow_toL, pow_of_orderOf hρ]; rfl
  have conjL : ∀ (e : G75.E5) (m : L), ρ.toL ((ι (Multiplicative.ofAdd e)).toL m) =
      (ι (Multiplicative.ofAdd (α e))).toL (ρ.toL m) := by
    intro e m
    have h2 : ρ * ι (Multiplicative.ofAdd e) = ι (Multiplicative.ofAdd (α e)) * ρ := by
      rw [← hconj e]; group
    have := congrArg (fun g : Collineation pl => g.toL m) h2
    simpa only [mul_toL, Equiv.Perm.mul_apply] using this
  -- the four invariant sets
  set φP : G75.E5 → Equiv.Perm P := fun e => (ι (Multiplicative.ofAdd e)).toP
  set φL : G75.E5 → Equiv.Perm L := fun e => (ι (Multiplicative.ofAdd e)).toL
  have addP : ∀ e f x, φP (e + f) x = φP e (φP f x) := fun e f x => (iota_comp e f x).symm
  have addL : ∀ e f m, φL (e + f) m = φL e (φL f m) := fun e f m => (iota_compL e f m).symm
  have tP : G75.TSet φP ρ.toP α (univ.filter fun x => IsGeneral H x) :=
    { add := addP, zero := iota_zeroP, r3 := hr3P, conj := fun e x => rho_iota hconj e x,
      fpf := hα
      memφ := fun x hx e => mem_filter.2 ⟨mem_univ _, general_maps (hιH _) (mem_filter.1 hx).2⟩
      memr := fun x hx => mem_filter.2 ⟨mem_univ _, general_maps hρH (mem_filter.1 hx).2⟩
      free := fun x hx e he =>
        iota_free hC hH hinj hιH (general_not_vertex hC hH (mem_filter.1 hx).2) he }
  have tL : G75.TSet φL ρ.toL α (univ.filter fun m => IsGenL H m) :=
    { add := addL, zero := iota_zeroL, r3 := hr3L, conj := conjL, fpf := hα
      memφ := fun m hm e => mem_filter.2 ⟨mem_univ _, genL_maps (hιH _) (mem_filter.1 hm).2⟩
      memr := fun m hm => mem_filter.2 ⟨mem_univ _, genL_maps hρH (mem_filter.1 hm).2⟩
      free := fun m hm e he => iota_freeL hC hH t hinj hιH
        (fun hs => t.side_not_gen hs (mem_filter.1 hm).2) he }
  have tS : G75.TSet φP ρ.toP α (univ.filter fun x => ¬ IsGeneral H x ∧ ¬ IsVertex H x) :=
    { add := addP, zero := iota_zeroP, r3 := hr3P, conj := fun e x => rho_iota hconj e x,
      fpf := hα
      memφ := fun x hx e => by
        have h := (mem_filter.1 hx).2
        exact mem_filter.2 ⟨mem_univ _, fun hg => h.1 ((general_maps_iff (hιH _)).1 hg),
          fun hv => h.2 ((vertex_maps_iff (hιH _)).1 hv)⟩
      memr := fun x hx => by
        have h := (mem_filter.1 hx).2
        exact mem_filter.2 ⟨mem_univ _, fun hg => h.1 ((general_maps_iff hρH).1 hg),
          fun hv => h.2 ((vertex_maps_iff hρH).1 hv)⟩
      free := fun x hx e he => iota_free hC hH hinj hιH (mem_filter.1 hx).2.2 he }
  have tN : G75.TSet φL ρ.toL α (univ.filter fun m => ¬ IsGenL H m ∧ ¬ IsSideL H m) :=
    { add := addL, zero := iota_zeroL, r3 := hr3L, conj := conjL, fpf := hα
      memφ := fun m hm e => by
        have h := (mem_filter.1 hm).2
        exact mem_filter.2 ⟨mem_univ _, fun hg => h.1 ((genL_maps_iff (hιH _)).1 hg),
          fun hs => h.2 ((sideL_maps_iff (hιH _)).1 hs)⟩
      memr := fun m hm => by
        have h := (mem_filter.1 hm).2
        exact mem_filter.2 ⟨mem_univ _, fun hg => h.1 ((genL_maps_iff hρH).1 hg),
          fun hs => h.2 ((sideL_maps_iff hρH).1 hs)⟩
      free := fun m hm e he => iota_freeL hC hH t hinj hιH (mem_filter.1 hm).2.2 he }
  -- the fixed points and fixed lines of `ρ`
  have hP7 : Fintype.card {x // x ∈ ρ.fixedPts} = 7 := by rw [Fintype.card_coe]; exact fano_card hT
  have hL7 : Fintype.card {m // m ∈ ρ.fixedLines} = 7 := by
    rw [Fintype.card_coe, ← ρ.card_fixedPts_eq_card_fixedLines (by norm_num)]; exact fano_card hT
  set eP := Fintype.equivFinOfCardEq hP7
  set eL := Fintype.equivFinOfCardEq hL7
  set enP : Fin 7 → P := fun i => (eP.symm i).1
  set enL : Fin 7 → L := fun i => (eL.symm i).1
  have enP_fix : ∀ i, enP i ∈ ρ.fixedPts := fun i => (eP.symm i).2
  have enL_fix : ∀ i, enL i ∈ ρ.fixedLines := fun i => (eL.symm i).2
  have enP_inj : Function.Injective enP := fun i j h => eP.symm.injective (Subtype.ext h)
  have enL_inj : Function.Injective enL := fun i j h => eL.symm.injective (Subtype.ext h)
  have henP : ∀ x, (x ∈ univ.filter (fun x => IsGeneral H x) ∧ ρ.toP x = x) ↔
      ∃ i, enP i = x := by
    intro x
    constructor
    · rintro ⟨-, hx⟩
      exact ⟨eP ⟨x, mem_fixedPts.2 hx⟩, by simp [enP]⟩
    · rintro ⟨i, rfl⟩
      have := mem_fixedPts.1 (enP_fix i)
      exact ⟨mem_filter.2 ⟨mem_univ _, fixed_general_of_cyclic hC hH hρH hρ hcyc this⟩, this⟩
  have henL : ∀ m, (m ∈ univ.filter (fun m => IsGenL H m) ∧ ρ.toL m = m) ↔
      ∃ i, enL i = m := by
    intro m
    constructor
    · rintro ⟨-, hm⟩
      exact ⟨eL ⟨m, mem_fixedLines.2 hm⟩, by simp [enL]⟩
    · rintro ⟨i, rfl⟩
      have := mem_fixedLines.1 (enL_fix i)
      exact ⟨mem_filter.2 ⟨mem_univ _, fixL_general t hρH hρ hcyc this⟩, this⟩
  -- the representatives
  obtain ⟨gP, gPX, gProt, gPen, gPuniq, gPcov⟩ :=
    tP.exists_transversal (card_general hC hH) enP henP enP_inj
  obtain ⟨gL, gLX, gLrot, gLen, gLuniq, gLcov⟩ :=
    tL.exists_transversal t.card_genL enL henL enL_inj
  obtain ⟨y0, hy0⟩ := Finset.card_pos.1 (by rw [t.card_sidePts hC hH]; norm_num :
    0 < (univ.filter fun x => ¬ IsGeneral H x ∧ ¬ IsVertex H x).card)
  obtain ⟨m0, hm0⟩ := Finset.card_pos.1 (by rw [t.card_pencil]; norm_num :
    0 < (univ.filter fun m => ¬ IsGenL H m ∧ ¬ IsSideL H m).card)
  obtain ⟨yCov, yUniq⟩ := tS.exists_cycle (t.card_sidePts hC hH) (fun x hx hρx =>
    (mem_filter.1 hx).2.1 (fixed_general_of_cyclic hC hH hρH hρ hcyc hρx)) hy0
  obtain ⟨mCov, mUniq⟩ := tN.exists_cycle t.card_pencil (fun m hm hρm =>
    (mem_filter.1 hm).2.1 (fixL_general t hρH hρ hcyc hρm)) hm0
  have hyS : ∀ (f : G75.E5) (k : ZMod 3),
      φP f ((ρ.toP ^ k.val) y0) ∈ univ.filter fun x => ¬ IsGeneral H x ∧ ¬ IsVertex H x :=
    fun f k => tS.memφ _ (tS.memrpow hy0 _) _
  have hmN : ∀ (f : G75.E5) (k : ZMod 3),
      φL f ((ρ.toL ^ k.val) m0) ∈ univ.filter fun m => ¬ IsGenL H m ∧ ¬ IsSideL H m :=
    fun f k => tN.memφ _ (tN.memrpow hm0 _) _
  let p : G75.Orb → P := Sum.elim gP fun k => (ρ.toP ^ k.val) y0
  let ℓ : G75.Orb → L := Sum.elim gL fun k => (ρ.toL ^ k.val) m0
  refine ⟨p, ℓ, ?_⟩
  -- the Fano incidence matrix of the fixed points and fixed lines
  let M : Fin 7 → Fin 7 → ℕ := fun i j => if pl.inc (enP i) (enL j) then 1 else 0
  have hfixL : ρ.fixedLines = T := fano_fixedLines hT
  refine
    { conj := hconj
      rho_p := ?_
      rho_l := ?_
      regP := ?_
      regL := ?_
      covL := ?_
      covP := ?_
      pencil := ?_
      side := ?_
      fano := ⟨M, fun i j => by simp only [M]; split_ifs <;> norm_num, ?_, ?_⟩ }
  · rintro (u | k)
    · exact gProt u
    · exact (tS.rsucc k y0).symm
  · rintro (v | k)
    · exact gLrot v
    · exact (tN.rsucc k m0).symm
  · rintro (u | k) (u' | k') f f' heq
    · obtain ⟨h1, h2⟩ := gPuniq u u' f f' heq
      exact ⟨by rw [h1], h2⟩
    · exfalso
      have h1 := tP.memφ _ (gPX u) f
      have h2 := hyS f' k'
      change φP f (gP u) = φP f' ((ρ.toP ^ k'.val) y0) at heq
      rw [heq] at h1
      exact (mem_filter.1 h2).2.1 (mem_filter.1 h1).2
    · exfalso
      have h1 := tP.memφ _ (gPX u') f'
      have h2 := hyS f k
      change φP f ((ρ.toP ^ k.val) y0) = φP f' (gP u') at heq
      rw [← heq] at h1
      exact (mem_filter.1 h2).2.1 (mem_filter.1 h1).2
    · obtain ⟨h1, h2⟩ := yUniq f f' k k' heq
      exact ⟨by rw [h1], h2⟩
  · rintro (v | k) (v' | k') f f' heq
    · obtain ⟨h1, h2⟩ := gLuniq v v' f f' heq
      exact ⟨by rw [h1], h2⟩
    · exfalso
      have h1 := tL.memφ _ (gLX v) f
      have h2 := hmN f' k'
      change φL f (gL v) = φL f' ((ρ.toL ^ k'.val) m0) at heq
      rw [heq] at h1
      exact (mem_filter.1 h2).2.1 (mem_filter.1 h1).2
    · exfalso
      have h1 := tL.memφ _ (gLX v') f'
      have h2 := hmN f k
      change φL f ((ρ.toL ^ k.val) m0) = φL f' (gL v') at heq
      rw [← heq] at h1
      exact (mem_filter.1 h2).2.1 (mem_filter.1 h1).2
    · obtain ⟨h1, h2⟩ := mUniq f f' k k' heq
      exact ⟨by rw [h1], h2⟩
  · intro u m hm
    have hgen : IsGeneral H (gP u) := (mem_filter.1 (gPX u)).2
    have hns : ¬ IsSideL H m := by
      intro hs
      rw [t.side_iff] at hs
      have := (t.hG _).1 hgen
      rcases hs with rfl | rfl | rfl
      · exact this.1 hm
      · exact this.2.1 hm
      · exact this.2.2 hm
    by_cases hg : IsGenL H m
    · obtain ⟨v, f, hf⟩ := gLcov m (mem_filter.2 ⟨mem_univ _, hg⟩)
      exact ⟨.inl v, f, hf⟩
    · obtain ⟨f, k, hf⟩ := mCov m (mem_filter.2 ⟨mem_univ _, hg, hns⟩)
      exact ⟨.inr k, f, hf⟩
  · intro v z hz
    have hgen : IsGenL H (gL v) := (mem_filter.1 (gLX v)).2
    have hnv : ¬ IsVertex H z := fun h => hgen z h hz
    by_cases hg : IsGeneral H z
    · obtain ⟨u, f, hf⟩ := gPcov z (mem_filter.2 ⟨mem_univ _, hg⟩)
      exact ⟨.inl u, f, hf⟩
    · obtain ⟨f, k, hf⟩ := yCov z (mem_filter.2 ⟨mem_univ _, hg, hnv⟩)
      exact ⟨.inr k, f, hf⟩
  · intro u k
    have h := (mem_filter.1 (hmN 0 k)).2
    rw [show φL 0 ((ρ.toL ^ k.val) m0) = (ρ.toL ^ k.val) m0 from iota_zeroL _] at h
    exact pencil_cell hC hH t hinj hιH h (mem_filter.1 (gPX u)).2
  · intro k v
    have h := (mem_filter.1 (hyS 0 k)).2
    rw [show φP 0 ((ρ.toP ^ k.val) y0) = (ρ.toP ^ k.val) y0 from iota_zeroP _] at h
    exact side_cell hC hH t hinj hιH h (mem_filter.1 (gLX v)).2
  · -- `∑_j M i j M i' j`
    intro i i'
    have hsum : ∀ F : L → ℕ, ∑ j, F (enL j) = ∑ m ∈ ρ.fixedLines, F m := by
      intro F
      rw [← Finset.sum_coe_sort ρ.fixedLines]
      exact Equiv.sum_comp eL.symm (fun m => F m.1)
    simp only [M, ite_zero_mul_ite_zero, mul_one]
    rw [hsum (fun m => if pl.inc (enP i) m ∧ pl.inc (enP i') m then 1 else 0), sum_boole,
      Nat.cast_id, hfixL]
    have hxi : enP i ∈ ρ.fixedPts := enP_fix i
    split_ifs with hii
    · subst hii
      simp only [and_self]
      exact subplane_card_through hT hxi
    · have hne : enP i ≠ enP i' := fun h => hii (enP_inj h)
      obtain ⟨l, ⟨h1, h2⟩, -⟩ := pl.line_through _ _ hne
      rw [card_eq_one]
      refine ⟨l, ?_⟩
      ext m
      simp only [mem_filter, mem_singleton]
      constructor
      · rintro ⟨-, hm1, hm2⟩; exact line_unique hne hm1 hm2 h1 h2
      · rintro rfl; exact ⟨hT.mem_T hxi (enP_fix i') hne h1 h2, h1, h2⟩
  · -- the fixed block mod `3`
    intro i j
    have hpi : p (.inl (.inl i)) = enP i := gPen i
    have hlj : ℓ (.inl (.inl j)) = enL j := gLen j
    have : Fact (Nat.Prime 3) := ⟨by norm_num⟩
    set K := (univ.filter fun e : G75.E5 =>
      pl.inc ((ι (Multiplicative.ofAdd e)).toP (enP i)) (enL j)) with hK
    have hcell : (G75.Setup.mk ι ρ p ℓ).cell (.inl (.inl i)) (.inl (.inl j)) = K := by
      simp only [G75.Setup.cell, G75.Setup.act, hpi, hlj, K]
    rw [hcell]
    have hρx : ρ.toP (enP i) = enP i := mem_fixedPts.1 (enP_fix i)
    have hρm : ρ.toL (enL j) = enL j := mem_fixedLines.1 (enL_fix j)
    have hS : ∀ e ∈ K, alphaPerm hα e ∈ K := by
      intro e he
      simp only [K, mem_filter, mem_univ, true_and] at he ⊢
      have := (ρ.inc_iff _ _).2 he
      rwa [rho_iota hconj, hρx, hρm] at this
    have hmod := perm_modEq_on (alphaPerm hα) 3 1 (alphaPerm_pow hα) K hS
    have hfK : ∀ [DecidablePred fun e => alphaPerm hα e = e],
        (K.filter fun e => alphaPerm hα e = e) =
          if pl.inc (enP i) (enL j) then {0} else ∅ := by
      intro _
      ext e
      simp only [K, mem_filter, mem_univ, true_and]
      have hfe : alphaPerm hα e = e ↔ e = 0 := by
        constructor
        · exact hα.2 e
        · rintro rfl; exact map_zero α
      rw [hfe]
      split_ifs with hinc
      · simp only [mem_singleton]
        constructor
        · exact fun h => h.2
        · rintro rfl; exact ⟨by rw [iota_zeroP]; exact hinc, rfl⟩
      · simp only [notMem_empty, iff_false, not_and]
        rintro h rfl
        rw [iota_zeroP] at h
        exact hinc h
    have hc : (K.filter fun e => alphaPerm hα e = e).card = M i j := by
      rw [hfK]; simp only [M]; split_ifs <;> simp
    unfold Nat.ModEq at hmod
    rw [hmod]
    convert Nat.mod_eq_of_lt (show M i j < 3 by simp only [M]; split_ifs <;> norm_num) using 2
    convert hc

/-! ## Theorem 1.5 with the order-75 hand hypothesis discharged -/

/-- **Remaining hand part of Theorem 1.5 (1)**, weakened: `Reduction81'` where the hand argument
may also use the proved parts of Lemma 5.1 (3), (4) (`center_eq`, `card_fano`, `card_omega`,
`omega_orbit`, `regular_points`). -/
def Reduction81'' (pl : ProjectivePlane P L 26) : Prop :=
  ∀ S : Subgroup (Collineation pl), Nat.card S = 81 → ∀ z c a, S81Frame S z c a →
    (∀ g ∈ S, (∀ h ∈ S, Commute g h) → g ∈ Subgroup.zpowers z) →
    (univ.filter fun v => v ∈ S ∧ v.IsFano).card = 18 →
    (Omega pl S c a).card = 27 →
    (∀ q ∈ Omega pl S c a, ∀ q' ∈ Omega pl S c a, ∃ h ∈ S, h.toP q = q') →
    (∀ q ∈ offPL pl c a, q ∉ Omega pl S c a → S ⊓ stab pl q = ⊥) →
    ∃ x : S81.Data, S81.OrbitEqs x ∧ S81.NEqs x ∧
      ∃ cf : Fin 8 × ZMod 3 → Fin 8 × ZMod 3 → ZMod 3 → ℕ,
        (∀ i t j d e, cf (i, t + 1) (j, d + 1) e = cf (i, t) (j, d) e) ∧
        (∀ i j d, ∑ e, cf (i, 0) (j, d) e = x.b i j d) ∧
        ∀ a a' : Fin 8 × ZMod 3, ∑ b, (∑ e, (cf a b e : ℂ) * S81.ω ^ e.val) *
          star (∑ e, (cf a' b e : ℂ) * S81.ω ^ e.val) = if a = a' then 26 else 0

theorem reduction81'_of'' (h : Reduction81'' pl) : Reduction81' pl :=
  fun S hS z c a hF => h S hS z c a hF (fun g hg hc => center_eq hF hS hg hc) (card_fano hF)
    (card_omega hF) (fun q hq q' hq' => omega_orbit hF hS hq hq') (regular_points hF).2

/-- **Theorem 1.5 under the current hypotheses**: Cigić's results, the two computations, and
the order-`81` hand hypothesis `Reduction81''`. The order-`75` hand part is proved
(`reduction75''_holds`). -/
theorem theorem_1_5''' (hC : Cigic pl) (hR81 : Reduction81'' pl) (hc81 : Computation81)
    (hc75 : Computation75) :
    (∃ a ≤ 3, Nat.card (Collineation pl) = 3 ^ a) ∨
      Nat.card (Collineation pl) = 5 ∨ Nat.card (Collineation pl) = 25 ∨
      Nat.card (Collineation pl) = 13 ∨
      (Nat.card (Collineation pl) = 15 ∧ IsCyclic (Collineation pl)) ∨
      (Nat.card (Collineation pl) = 39 ∧ ¬ ∀ x y : Collineation pl, Commute x y) ∨
      (Nat.card (Collineation pl) = 75 ∧ (¬ ∀ x y : Collineation pl, Commute x y) ∧
        ∀ ρ : Collineation pl, orderOf ρ = 3 → ¬ IsTypeA7 ⊤ ρ) :=
  theorem_1_5'' hC (reduction81'_of'' hR81) hc81 (reduction75''_holds hC) hc75

end Order26
