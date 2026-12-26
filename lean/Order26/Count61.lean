import Order26.Lemma61

/-!
# Lemma 6.1: the counts

For a collineation group `H` of order `75` with vertices `T = {c, d₁, d₂}` (`triangle`: `c` and
the line `a = d₁d₂` are the centre and axis of the elements of order `5`; `c ∉ a`), a *general*
point is one on no side of `T` (`IsGeneral`). Then:

* `card_general`: there are `625` general points;
* `general_maps`: `H` maps general points to general points; `E` acts freely on them
  (`iota_free`, `general_not_vertex`), so they form `25` regular `E`-orbits;
* `card_invariant`: for `ρ` of order `3`, the general points in `ρ`-invariant `E`-orbits are
  `25 ·` (number of general fixed points of `ρ`);
* `fixed_general_of_cyclic`: if `ρ` permutes the vertices cyclically, every fixed point of `ρ` is
  general; `card_fixed_general_B`: in type B exactly one fixed point is general;
* `lemma_6_1_counts`: type A7: `175 = 7 · 25` general points in invariant orbits and
  `450 = 6 · 3 · 25` in the others (7 fixed orbits, six `3`-cycles); types A1 and B: `25` and
  `600` (1 fixed orbit, eight `3`-cycles).
-/

open Finset
open scoped Classical

namespace Order26

variable {P L : Type*} [Fintype P] [Fintype L] {pl : ProjectivePlane P L 26}

open Collineation

/-- A general point: on no line through two vertices. -/
def IsGeneral (H : Subgroup (Collineation pl)) (x : P) : Prop :=
  ∀ v w ℓ, IsVertex H v → IsVertex H w → v ≠ w → pl.inc v ℓ → pl.inc w ℓ → ¬ pl.inc x ℓ

lemma line_unique {p q : P} (hpq : p ≠ q) {ℓ m : L} (h1 : pl.inc p ℓ) (h2 : pl.inc q ℓ)
    (h3 : pl.inc p m) (h4 : pl.inc q m) : ℓ = m := by
  obtain ⟨g, -, hu⟩ := pl.line_through p q hpq
  exact (hu ℓ ⟨h1, h2⟩).trans (hu m ⟨h3, h4⟩).symm

lemma point_unique {ℓ m : L} (h : ℓ ≠ m) {x y : P} (hx : pl.inc x ℓ) (hx' : pl.inc x m)
    (hy : pl.inc y ℓ) (hy' : pl.inc y m) : y = x := by
  obtain ⟨z, -, hu⟩ := pl.point_on ℓ m h
  exact (hu y ⟨hy, hy'⟩).trans (hu x ⟨hx, hx'⟩).symm

/-- **The triangle** `T` and its sides `a = d₁d₂`, `s₂ = c d₁`, `s₃ = c d₂`. -/
theorem triangle (hC : Cigic pl) {H : Subgroup (Collineation pl)} (hH : Nat.card H = 75) :
    ∃ (c d₁ d₂ : P) (a s₂ s₃ : L), ¬ pl.inc c a ∧ pl.inc d₁ a ∧ pl.inc d₂ a ∧ d₁ ≠ d₂ ∧
      pl.inc c s₂ ∧ pl.inc d₁ s₂ ∧ pl.inc c s₃ ∧ pl.inc d₂ s₃ ∧
      (∀ x, IsVertex H x ↔ x = c ∨ x = d₁ ∨ x = d₂) ∧
      (∀ x, IsGeneral H x ↔ ¬ pl.inc x a ∧ ¬ pl.inc x s₂ ∧ ¬ pl.inc x s₃) := by
  have : Fact (Nat.Prime 5) := ⟨by norm_num⟩
  obtain ⟨t, ht⟩ := exists_prime_orderOf_dvd_card' (G := H) 5 (by rw [hH]; norm_num)
  have ht' : orderOf (t : Collineation pl) = 5 := (Subgroup.orderOf_coe t).trans ht
  obtain ⟨K, hK, hHK⟩ := exists_K25 H hH
  have h3 := card_fixedPts_of_mem_25 hC hK (hHK _ t.2 ht') ht'
  obtain ⟨c, a, k, -, hsh⟩ := hC.order5 _ ht'
  have hk : k = 2 := by have := hsh.card; omega
  subst hk
  obtain ⟨d₁, d₂, hd, hdeq⟩ := card_eq_two.1 hsh.2.2.2
  have hd1 : d₁ ∈ (t : Collineation pl).fixedPts.filter fun x => pl.inc x a := by
    rw [hdeq]; simp
  have hd2 : d₂ ∈ (t : Collineation pl).fixedPts.filter fun x => pl.inc x a := by
    rw [hdeq]; simp
  rw [mem_filter] at hd1 hd2
  have hca := hsh.1
  have hcd1 : c ≠ d₁ := fun h => hca (h ▸ hd1.2)
  have hcd2 : c ≠ d₂ := fun h => hca (h ▸ hd2.2)
  obtain ⟨s₂, ⟨hc2, hd12⟩, -⟩ := pl.line_through c d₁ hcd1
  obtain ⟨s₃, ⟨hc3, hd23⟩, -⟩ := pl.line_through c d₂ hcd2
  have hV : ∀ x, IsVertex H x ↔ x = c ∨ x = d₁ ∨ x = d₂ := by
    intro x
    have hvx : IsVertex H x ↔ (t : Collineation pl).toP x = x :=
      ⟨fun hx => hx _ t.2 ht', fun hx => isVertex_of_fixed hC hH t.2 ht' hx⟩
    rw [hvx, ← mem_fixedPts, hsh.2.2.1, hdeq]
    simp only [mem_insert, mem_singleton]
  refine ⟨c, d₁, d₂, a, s₂, s₃, hca, hd1.2, hd2.2, hd, hc2, hd12, hc3, hd23, hV, fun x => ?_⟩
  constructor
  · intro hx
    refine ⟨hx d₁ d₂ a ((hV _).2 (by simp)) ((hV _).2 (by simp)) hd hd1.2 hd2.2,
      hx c d₁ s₂ ((hV _).2 (by simp)) ((hV _).2 (by simp)) hcd1 hc2 hd12,
      hx c d₂ s₃ ((hV _).2 (by simp)) ((hV _).2 (by simp)) hcd2 hc3 hd23⟩
  · rintro ⟨hxa, hx2, hx3⟩ v w ℓ hv hw hvw hvℓ hwℓ
    have ha1 := hd1.2
    have ha2 := hd2.2
    rcases (hV v).1 hv with rfl | rfl | rfl <;> rcases (hV w).1 hw with rfl | rfl | rfl <;>
      first
      | exact absurd rfl hvw
      | (rw [line_unique (m := a) hvw hvℓ hwℓ (by assumption) (by assumption)]; exact hxa)
      | (rw [line_unique (m := s₂) hvw hvℓ hwℓ (by assumption) (by assumption)]; exact hx2)
      | (rw [line_unique (m := s₃) hvw hvℓ hwℓ (by assumption) (by assumption)]; exact hx3)

/-- A general point is not a vertex. -/
lemma general_not_vertex (hC : Cigic pl) {H : Subgroup (Collineation pl)} (hH : Nat.card H = 75)
    {x : P} (hx : IsGeneral H x) : ¬ IsVertex H x := by
  obtain ⟨c, d₁, d₂, a, s₂, s₃, hca, hd1, hd2, hd, hc2, hd12, hc3, hd23, hV, hG⟩ := triangle hC hH
  intro hv
  have := (hG x).1 hx
  rcases (hV x).1 hv with rfl | rfl | rfl
  · exact this.2.1 hc2
  · exact this.1 hd1
  · exact this.1 hd2

/-- `H` maps general points to general points. -/
lemma general_maps {H : Subgroup (Collineation pl)} {g : Collineation pl} (hg : g ∈ H) {x : P}
    (hx : IsGeneral H x) : IsGeneral H (g.toP x) := by
  intro v w ℓ hv hw hvw hvℓ hwℓ hxℓ
  have hv' := rho_maps_vertex (H.inv_mem hg) hv
  have hw' := rho_maps_vertex (H.inv_mem hg) hw
  refine hx _ _ (g⁻¹.toL ℓ) hv' hw' (fun h => hvw (g⁻¹.toP.injective h)) ?_ ?_ ?_
  · exact (g⁻¹.inc_iff v ℓ).2 hvℓ
  · exact (g⁻¹.inc_iff w ℓ).2 hwℓ
  · have := (g⁻¹.inc_iff (g.toP x) ℓ).2 hxℓ
    simpa using this

/-- The points on the sides, counted in a set `X` containing the vertices. -/
lemma card_sides {c d₁ d₂ : P} {a s₂ s₃ : L} (hca : ¬ pl.inc c a) (hd1 : pl.inc d₁ a)
    (hd2 : pl.inc d₂ a) (hd : d₁ ≠ d₂) (hc2 : pl.inc c s₂) (hd12 : pl.inc d₁ s₂)
    (hc3 : pl.inc c s₃) (hd23 : pl.inc d₂ s₃) (X : Finset P) (hcX : c ∈ X) (hd1X : d₁ ∈ X)
    (hd2X : d₂ ∈ X) :
    (X.filter fun x => pl.inc x a ∨ pl.inc x s₂ ∨ pl.inc x s₃).card + 3 =
      (X.filter fun x => pl.inc x a).card + (X.filter fun x => pl.inc x s₂).card +
        (X.filter fun x => pl.inc x s₃).card := by
  have ha2 : a ≠ s₂ := fun h => hca (h ▸ hc2)
  have ha3 : a ≠ s₃ := fun h => hca (h ▸ hc3)
  have hcd2 : c ≠ d₂ := fun h => hca (h ▸ hd2)
  have h23 : s₂ ≠ s₃ := by
    intro h
    rw [← h] at hd23
    exact ha2 (line_unique hd hd1 hd2 hd12 hd23)
  have i12 : (X.filter fun x => pl.inc x a) ∩ (X.filter fun x => pl.inc x s₂) = {d₁} := by
    ext y
    simp only [mem_inter, mem_filter, mem_singleton]
    constructor
    · rintro ⟨⟨-, h1⟩, -, h2⟩; exact point_unique ha2 hd1 hd12 h1 h2
    · rintro rfl; exact ⟨⟨hd1X, hd1⟩, hd1X, hd12⟩
  have i3 : ((X.filter fun x => pl.inc x a) ∪ (X.filter fun x => pl.inc x s₂)) ∩
      (X.filter fun x => pl.inc x s₃) = {d₂, c} := by
    ext y
    rw [mem_inter, mem_union, mem_filter, mem_filter, mem_filter, mem_insert, mem_singleton]
    constructor
    · rintro ⟨h1 | h1, -, h2⟩
      · exact Or.inl (point_unique ha3 hd2 hd23 h1.2 h2)
      · exact Or.inr (point_unique h23 hc2 hc3 h1.2 h2)
    · rintro (rfl | rfl)
      · exact ⟨Or.inl ⟨hd2X, hd2⟩, hd2X, hd23⟩
      · exact ⟨Or.inr ⟨hcX, hc2⟩, hcX, hc3⟩
  have e1 : (X.filter fun x => pl.inc x a ∨ pl.inc x s₂ ∨ pl.inc x s₃) =
      ((X.filter fun x => pl.inc x a) ∪ (X.filter fun x => pl.inc x s₂)) ∪
        (X.filter fun x => pl.inc x s₃) := by
    rw [← filter_or, ← filter_or]
    exact filter_congr fun _ _ => by tauto
  have u1 := card_union_add_card_inter (X.filter fun x => pl.inc x a)
    (X.filter fun x => pl.inc x s₂)
  have u2 := card_union_add_card_inter ((X.filter fun x => pl.inc x a) ∪
    (X.filter fun x => pl.inc x s₂)) (X.filter fun x => pl.inc x s₃)
  rw [i12, card_singleton] at u1
  rw [i3, card_pair hcd2.symm] at u2
  rw [e1]
  omega

/-- **There are `625` general points.** -/
theorem card_general (hC : Cigic pl) {H : Subgroup (Collineation pl)} (hH : Nat.card H = 75) :
    (univ.filter fun x => IsGeneral H x).card = 625 := by
  obtain ⟨c, d₁, d₂, a, s₂, s₃, hca, hd1, hd2, hd, hc2, hd12, hc3, hd23, -, hG⟩ := triangle hC hH
  have hs := card_sides hca hd1 hd2 hd hc2 hd12 hc3 hd23 univ (mem_univ _) (mem_univ _)
    (mem_univ _)
  rw [pl.card_on_line, pl.card_on_line, pl.card_on_line] at hs
  have hsplit := card_filter_add_card_filter_not (s := (univ : Finset P))
    (p := fun x => pl.inc x a ∨ pl.inc x s₂ ∨ pl.inc x s₃)
  rw [card_univ, pl.card_points] at hsplit
  have e : (univ.filter fun x => IsGeneral H x) =
      univ.filter fun x => ¬ (pl.inc x a ∨ pl.inc x s₂ ∨ pl.inc x s₃) :=
    filter_congr fun x _ => by rw [hG x]; tauto
  rw [e]
  omega

/-- In type A (vertices moved), every fixed point of `ρ` is general. -/
theorem fixed_general_of_cyclic (hC : Cigic pl) {H : Subgroup (Collineation pl)}
    (hH : Nat.card H = 75) {ρ : Collineation pl} (hρH : ρ ∈ H) (hρ : orderOf ρ = 3)
    (hcyc : ∀ x, IsVertex H x → ρ.toP x ≠ x) {y : P} (hy : ρ.toP y = y) : IsGeneral H y := by
  obtain ⟨c, d₁, d₂, a, s₂, s₃, hca, hd1, hd2, hd, hc2, hd12, hc3, hd23, hV, -⟩ := triangle hC hH
  have hcd1 : c ≠ d₁ := fun h => hca (h ▸ hd1)
  have hcd2 : c ≠ d₂ := fun h => hca (h ▸ hd2)
  -- no line carries three distinct vertices
  have hthree : ∀ p q r ℓ, IsVertex H p → IsVertex H q → IsVertex H r → p ≠ q → p ≠ r →
      q ≠ r → pl.inc p ℓ → pl.inc q ℓ → pl.inc r ℓ → False := by
    intro p q r ℓ hp hq hr hpq hpr hqr hpℓ hqℓ hrℓ
    have hsub : ({p, q, r} : Finset P) ⊆ {c, d₁, d₂} := by
      intro x hx
      simp only [mem_insert, mem_singleton] at hx ⊢
      rcases hx with rfl | rfl | rfl
      · exact (hV _).1 hp
      · exact (hV _).1 hq
      · exact (hV _).1 hr
    have hcard : ({p, q, r} : Finset P).card = 3 := by
      rw [card_insert_of_notMem (by simp [hpq, hpr]), card_pair hqr]
    have heq := eq_of_subset_of_card_le hsub (by rw [hcard]; exact card_le_three)
    have hon : ∀ x ∈ ({c, d₁, d₂} : Finset P), pl.inc x ℓ := by
      rw [← heq]
      intro x hx
      simp only [mem_insert, mem_singleton] at hx
      rcases hx with rfl | rfl | rfl <;> assumption
    have hcℓ := hon c (by simp)
    have hla := line_unique hd (hon d₁ (by simp)) (hon d₂ (by simp)) hd1 hd2
    exact hca (hla ▸ hcℓ)
  have h3 : ∀ x, ρ.toP (ρ.toP (ρ.toP x)) = x := by
    intro x
    have := congrArg (fun g : Collineation pl => g.toP x) (pow_of_orderOf hρ)
    simpa [pow_toP, pow_succ] using this
  intro v w ℓ hv hw hvw hvℓ hwℓ hyℓ
  have hv' := rho_maps_vertex hρH hv
  have hw' := rho_maps_vertex hρH hw
  have hvℓ' : pl.inc (ρ.toP v) (ρ.toL ℓ) := (ρ.inc_iff v ℓ).2 hvℓ
  have hwℓ' : pl.inc (ρ.toP w) (ρ.toL ℓ) := (ρ.inc_iff w ℓ).2 hwℓ
  have hyℓ' : pl.inc y (ρ.toL ℓ) := by rw [← hy]; exact (ρ.inc_iff y ℓ).2 hyℓ
  have hρvw : ρ.toP v ≠ ρ.toP w := fun h => hvw (ρ.toP.injective h)
  by_cases hl : ρ.toL ℓ = ℓ
  · rw [hl] at hvℓ' hwℓ'
    have e1 : ρ.toP v = w := by
      by_contra h
      exact hthree v w (ρ.toP v) ℓ hv hw hv' hvw (hcyc v hv).symm (Ne.symm h) hvℓ hwℓ hvℓ'
    have e2 : ρ.toP w = v := by
      by_contra h
      exact hthree v w (ρ.toP w) ℓ hv hw hw' hvw (Ne.symm h) (hcyc w hw).symm hvℓ hwℓ hwℓ'
    have := h3 v
    rw [e1, e2, e1] at this
    exact hvw this.symm
  · -- two distinct sides share a vertex, which is then `y`
    have hu : (({v, w} : Finset P) ∩ {ρ.toP v, ρ.toP w}).Nonempty := by
      have hsub : ({v, w} : Finset P) ∪ {ρ.toP v, ρ.toP w} ⊆ {c, d₁, d₂} := by
        intro x hx
        simp only [mem_union, mem_insert, mem_singleton] at hx ⊢
        rcases hx with (rfl | rfl) | (rfl | rfl)
        · exact (hV _).1 hv
        · exact (hV _).1 hw
        · exact (hV _).1 hv'
        · exact (hV _).1 hw'
      have hu := card_union_add_card_inter ({v, w} : Finset P) {ρ.toP v, ρ.toP w}
      rw [card_pair hvw, card_pair hρvw] at hu
      have hle := (card_le_card hsub).trans (card_le_three (a := c) (b := d₁) (c := d₂))
      rw [← card_pos]
      omega
    obtain ⟨u, hu⟩ := hu
    simp only [mem_inter, mem_insert, mem_singleton] at hu
    have huℓ : pl.inc u ℓ := by rcases hu.1 with rfl | rfl <;> assumption
    have huℓ' : pl.inc u (ρ.toL ℓ) := by rcases hu.2 with rfl | rfl <;> assumption
    have huv : IsVertex H u := by rcases hu.1 with rfl | rfl <;> assumption
    have hyu : y = u := point_unique (Ne.symm hl) huℓ huℓ' hyℓ hyℓ'
    exact hcyc u huv (hyu ▸ hy)

/-- In type B exactly one fixed point of `ρ` is general. -/
theorem card_fixed_general_B (hC : Cigic pl) {H : Subgroup (Collineation pl)}
    (hH : Nat.card H = 75) {ρ : Collineation pl} (hF : ρ.IsFano) (hB : IsTypeB H ρ) :
    (univ.filter fun x => IsGeneral H x ∧ ρ.toP x = x).card = 1 := by
  obtain ⟨c, d₁, d₂, a, s₂, s₃, hca, hd1, hd2, hd, hc2, hd12, hc3, hd23, hV, hG⟩ := triangle hC hH
  obtain ⟨T, hT⟩ := hF
  have hcd1 : c ≠ d₁ := fun h => hca (h ▸ hd1)
  have hcd2 : c ≠ d₂ := fun h => hca (h ▸ hd2)
  have hfix : ∀ x, (x = c ∨ x = d₁ ∨ x = d₂) → x ∈ ρ.fixedPts := fun x hx =>
    mem_fixedPts.2 (hB x ((hV x).2 hx))
  have hcX := hfix c (by simp)
  have hd1X := hfix d₁ (by simp)
  have hd2X := hfix d₂ (by simp)
  have hs := card_sides hca hd1 hd2 hd hc2 hd12 hc3 hd23 ρ.fixedPts hcX hd1X hd2X
  rw [hT.card_on (hT.mem_T hd1X hd2X hd hd1 hd2), hT.card_on (hT.mem_T hcX hd1X hcd1 hc2 hd12),
    hT.card_on (hT.mem_T hcX hd2X hcd2 hc3 hd23)] at hs
  have hsplit := card_filter_add_card_filter_not (s := ρ.fixedPts)
    (p := fun x => pl.inc x a ∨ pl.inc x s₂ ∨ pl.inc x s₃)
  rw [fano_card hT] at hsplit
  have e : (univ.filter fun x => IsGeneral H x ∧ ρ.toP x = x) =
      ρ.fixedPts.filter fun x => ¬ (pl.inc x a ∨ pl.inc x s₂ ∨ pl.inc x s₃) := by
    ext x
    simp only [mem_filter, mem_univ, true_and, mem_fixedPts, hG x]
    tauto
  rw [e]
  omega

section counts

variable {ι : Multiplicative G75.E5 →* Collineation pl} {α : G75.E5 →+ G75.E5}
  {ρ : Collineation pl}

/-- **The general points in `ρ`-invariant `E`-orbits**: `25 ·` the number of general fixed
points of `ρ` (each invariant orbit contains exactly one fixed point). -/
theorem card_invariant (hC : Cigic pl) {H : Subgroup (Collineation pl)} (hH : Nat.card H = 75)
    (hρH : ρ ∈ H) (hinj : Function.Injective ι) (hιH : ∀ e, ι e ∈ H) (hα : G75.IsFpf3 α)
    (hconj : ∀ e, ρ * ι (Multiplicative.ofAdd e) * ρ⁻¹ = ι (Multiplicative.ofAdd (α e))) :
    (univ.filter fun q => IsGeneral H q ∧
        ∃ e₀, ρ.toP q = (ι (Multiplicative.ofAdd e₀)).toP q).card =
      (univ.filter fun x => IsGeneral H x ∧ ρ.toP x = x).card * 25 := by
  have h25 : Fintype.card G75.E5 = 25 := rfl
  rw [← h25, ← card_univ, ← card_product]
  symm
  refine Finset.card_bij (fun p _ => (ι (Multiplicative.ofAdd p.2)).toP p.1) ?_ ?_ ?_
  · rintro ⟨x, e⟩ hp
    simp only [mem_product, mem_filter, mem_univ, true_and, and_true] at hp ⊢
    refine ⟨general_maps (hιH _) hp.1, α e - e, ?_⟩
    rw [rho_iota hconj, hp.2, iota_comp, sub_add_cancel]
  · rintro ⟨x, e⟩ hp ⟨x', e'⟩ hp' heq
    simp only [mem_product, mem_filter, mem_univ, true_and, and_true] at hp hp' heq
    -- `x' = ι(e - e') x` is a fixed point in the orbit of `x`
    have hx' : x' = (ι (Multiplicative.ofAdd (-e' + e))).toP x := by
      rw [← iota_comp, heq, iota_comp, neg_add_cancel, ofAdd_zero, map_one]; rfl
    have hnv := general_not_vertex hC hH hp.1
    have hfix' : ρ.toP ((ι (Multiplicative.ofAdd (-e' + e))).toP x) =
        (ι (Multiplicative.ofAdd (-e' + e))).toP x := by rw [← hx']; exact hp'.2
    have h1 := fixed_orbit_unique hC hH hinj hιH hα hconj hnv hp.2 hfix'
    have h0 := iota_free hC hH hinj hιH hnv h1
    have hee : e = e' := by rw [neg_add_eq_zero] at h0; exact h0.symm
    subst hee
    rw [hx', neg_add_cancel, ofAdd_zero, map_one] at *
    rfl
  · intro q hq
    simp only [mem_filter, mem_univ, true_and] at hq
    have hnv := general_not_vertex hC hH hq.1
    obtain ⟨e, he, -⟩ := (orbit_invariant_iff hC hH hinj hιH hα hconj hnv).1 hq.2
    refine ⟨((ι (Multiplicative.ofAdd e)).toP q, -e), ?_, ?_⟩
    · simp only [mem_product, mem_filter, mem_univ, true_and, and_true]
      exact ⟨general_maps (hιH _) hq.1, he⟩
    · simp only
      rw [iota_comp, neg_add_cancel, ofAdd_zero, map_one]; rfl

/-- **Lemma 6.1, counts.** Among the `625` general points (`25` regular `E`-orbits), those in
`ρ`-invariant orbits number `175` in type A7 (`7` invariant orbits, the other `18` in six
`3`-cycles) and `25` in types A1 and B (one invariant orbit, eight `3`-cycles). -/
theorem lemma_6_1_counts (hC : Cigic pl) {H : Subgroup (Collineation pl)} (hH : Nat.card H = 75)
    (hρH : ρ ∈ H) (hρ : orderOf ρ = 3) (hinj : Function.Injective ι) (hιH : ∀ e, ι e ∈ H)
    (hα : G75.IsFpf3 α)
    (hconj : ∀ e, ρ * ι (Multiplicative.ofAdd e) * ρ⁻¹ = ι (Multiplicative.ofAdd (α e))) :
    let inv := (univ.filter fun q => IsGeneral H q ∧
        ∃ e₀, ρ.toP q = (ι (Multiplicative.ofAdd e₀)).toP q).card
    let non := (univ.filter fun q => IsGeneral H q ∧
        ¬ ∃ e₀, ρ.toP q = (ι (Multiplicative.ofAdd e₀)).toP q).card
    (IsTypeA7 H ρ → inv = 175 ∧ non = 450) ∧ (IsTypeA1 H ρ → inv = 25 ∧ non = 600) ∧
      (IsTypeB H ρ → inv = 25 ∧ non = 600) := by
  intro inv non
  have hsum : inv + non = 625 := by
    rw [← card_general hC hH]
    have := card_filter_add_card_filter_not
      (s := univ.filter fun q => IsGeneral H q)
      (p := fun q => ∃ e₀, ρ.toP q = (ι (Multiplicative.ofAdd e₀)).toP q)
    rw [filter_filter, filter_filter] at this
    exact this
  have hinv := card_invariant hC hH hρH hinj hιH hα hconj
  have hcyc : (∃ x, IsVertex H x ∧ ρ.toP x ≠ x) → ∀ x, IsVertex H x → ρ.toP x ≠ x := by
    intro hA x hx
    rcases rho_vertices hC hH hρH hρ with hB | hc
    · obtain ⟨y, hy, hy'⟩ := hA; exact absurd (hB y hy) hy'
    · exact hc x hx
  have hgen : (∃ x, IsVertex H x ∧ ρ.toP x ≠ x) →
      (univ.filter fun x => IsGeneral H x ∧ ρ.toP x = x) = ρ.fixedPts := by
    intro hA
    ext x
    simp only [mem_filter, mem_univ, true_and, mem_fixedPts]
    exact ⟨fun h => h.2, fun h => ⟨fixed_general_of_cyclic hC hH hρH hρ (hcyc hA) h, h⟩⟩
  refine ⟨fun ⟨⟨T, hT⟩, hA⟩ => ?_, fun ⟨⟨c, a, _, hfP, _⟩, hA⟩ => ?_, fun hB => ?_⟩
  · have : inv = 175 := by
      show (univ.filter fun q => IsGeneral H q ∧
        ∃ e₀, ρ.toP q = (ι (Multiplicative.ofAdd e₀)).toP q).card = 175
      rw [hinv, hgen hA, fano_card hT]
    exact ⟨this, by omega⟩
  · have : inv = 25 := by
      show (univ.filter fun q => IsGeneral H q ∧
        ∃ e₀, ρ.toP q = (ι (Multiplicative.ofAdd e₀)).toP q).card = 25
      rw [hinv, hgen hA, hfP, card_singleton]
    exact ⟨this, by omega⟩
  · have hF : ρ.IsFano := by
      rcases hC.order3 ρ hρ with h | h
      · exact absurd hB (not_antiflag_typeB hC H hH h)
      · exact h
    have : inv = 25 := by
      show (univ.filter fun q => IsGeneral H q ∧
        ∃ e₀, ρ.toP q = (ι (Multiplicative.ofAdd e₀)).toP q).card = 25
      rw [hinv, card_fixed_general_B hC hH hF hB]
    exact ⟨this, by omega⟩

end counts

end Order26
