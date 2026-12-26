import Order26.Order
import Order26.Geom75
import Order26.Circulant

/-!
# Theorem 1.5 (computer-assisted): the logical skeleton

Theorem 1.5 of the paper: (1) a projective plane of order `26` has no collineation group of order
`81`; (2) in a collineation group `H` of order `75`, no element of order `3` is of type A7.
Consequently `|G| ∈ {1, 3, 5, 9, 13, 15, 25, 27, 39, 75}`.

The proof has a hand part (the reduction to a finite problem, Sections 4–6) and a computer part
(the exhaustive searches). Here both are explicit hypotheses, each a `Prop`:

| Hypothesis | Content | Paper |
|---|---|---|
| `Reduction81 pl` | a group of order `81` gives the orbit matrix, an `N`-matrix and integers `c_ij(d, e)` whose `24 × 24` matrix `𝐗` satisfies `𝐗 𝐗^* = 26 I` | Lemmas 5.1, 5.2, set-up of 5.3/5.4 (by hand) |
| `Computation81` | the system `S81.System` has no solution | Computations 1–3, with the reduction to one `N`-matrix per class |
| `Reduction75 pl` | an element of type A7 gives the geometric set-up `G75.Setup.Conds` | Section 6 before Lemma 6.2: Lemma 6.1, `𝒜` (by hand) |
| `Computation75` | the joint problem `G75.Joint alpha0` has no solution | Searches 1 and 2 (`zj`, CP-SAT) over the `1416` matrices `𝒜` |

Proved here: Theorem 1.5 from these hypotheses and Theorem 1.4 (`theorem_1_4`, which uses Cigić's
results `hC`); the step from `𝐗 𝐗^* = 26 I` to the `Φ`-lift condition (Lemma 5.4,
`Circulant.lift_iff`); for part (2), Lemma 6.2 for the set-up (`G75.Setup.row_eq`, `col_eq`), the
equivariance of the cells, the folding (6.1)/(6.2) (`G75.joint_of_full`), the passage from any `α`
to the `α₀` of the programs (`G75.joint_alpha0`, Lemma 6.3 (ii)); and that an antiflag element
cannot fix the three vertices (`not_antiflag_typeB`, part of Lemma 6.1), so that part (2) gives
"type B or A1" (`theorem_1_5_2_types`). Lemma 5.3 is proved for any group of collineations in
`Order26/Unitary.lean`, and Lemma 6.2 for any group of collineations in `Order26/GroupRing.lean`.
-/

open Finset
open scoped Classical

namespace Order26

variable {P L : Type*} [Fintype P] [Fintype L] {pl : ProjectivePlane P L 26}

open Collineation

/-! ## Types of elements of order 3 in a group of order 75 -/

/-- A point fixed by every element of order `5` of `H` (for `|H| = 75`: a vertex of the triangle
`T` of Theorem 3.3 (1)). -/
def IsVertex (H : Subgroup (Collineation pl)) (x : P) : Prop :=
  ∀ τ ∈ H, orderOf τ = 5 → τ.toP x = x

/-- **Type A7** (Lemma 6.1): a Fano element that does not fix the vertices of `T`. -/
def IsTypeA7 (H : Subgroup (Collineation pl)) (ρ : Collineation pl) : Prop :=
  ρ.IsFano ∧ ∃ x, IsVertex H x ∧ ρ.toP x ≠ x

/-- **Type B**: fixes the vertices of `T` (then it is a Fano element, Lemma 6.1). -/
def IsTypeB (H : Subgroup (Collineation pl)) (ρ : Collineation pl) : Prop :=
  ∀ x, IsVertex H x → ρ.toP x = x

/-- **Type A1**: an antiflag element that does not fix the vertices of `T`. -/
def IsTypeA1 (H : Subgroup (Collineation pl)) (ρ : Collineation pl) : Prop :=
  ρ.IsAntiflag ∧ ∃ x, IsVertex H x ∧ ρ.toP x ≠ x

/-! ## The hypotheses -/

/-- `x_ij(d) = ∑_e c_ij(d, e) ω^e` (Lemma 5.4). -/
noncomputable def S81.xOf (x : S81.Data) (i j : Fin 8) (d : ZMod 3) : ℂ :=
  ∑ e, (x.cl i j d e : ℂ) * S81.ω ^ e.val

/-- **Hand part of Theorem 1.5 (1)** (Lemmas 5.1, 5.2 and the set-up of Lemmas 5.3, 5.4; proved
in the paper under Cigić's results, not formalised): every collineation group of order `81` gives
the orbit matrix of `S` (Section 5.1), an `N`-matrix (Lemma 5.2), and non-negative integers
`c_ij(d, e)` with `∑_e c_ij(d, e) = b_ij(d)` such that the `24 × 24` block-circulant matrix `𝐗`
with entries `x_ij(d - t)` satisfies `𝐗 𝐗^* = 26 I`. The last condition is the output of
Lemma 5.3, which is proved for any group of collineations in `Order26/Unitary.lean`
(`Unitary.lemma_5_3_star`); what is not formalised is that the plane's `𝐗` has this form. The
passage to `U_s U_s^* = 26 I` (Lemma 5.4) is proved (`Circulant.lift_iff`). -/
def Reduction81 (pl : ProjectivePlane P L 26) : Prop :=
  ∀ S : Subgroup (Collineation pl), Nat.card S = 81 → ∃ x : S81.Data,
    S81.OrbitEqs x ∧ S81.NEqs x ∧ (∀ i j d, ∑ e, x.cl i j d e = x.b i j d) ∧
    ∀ a a' : Fin 8 × ZMod 3, ∑ b, Circulant.bigX (S81.xOf x) a b *
      star (Circulant.bigX (S81.xOf x) a' b) = if a = a' then 26 else 0

/-- **Computer part of Theorem 1.5 (1)** (Computations 1–3): the finite system of Section 5 has no
solution. -/
def Computation81 : Prop := ∀ x : S81.Data, ¬ S81.System x

/-- **Hand part of Theorem 1.5 (2)** (Section 6 up to Lemma 6.2; proved in the paper under
Cigić's results, not formalised): an element `ρ` of order `3` of type A7 in a collineation group of
order `75` gives the geometric set-up of Section 6 (`G75.Setup`, `G75.Setup.Conds`): an
identification `ι` of `E` with `ℤ₅²` with `ρ ι(e) ρ⁻¹ = ι(α e)` for a fixed-point-free `α` of order
`3`, `ρ`-equivariant representatives of the `28 + 28` regular orbits (Lemma 6.1), regularity and
covering, the conditions on the matrix `𝒜` (Section 6.3) and the cell sizes `1` for pencils and
sides. From this, Lemma 6.2 (`G75.Setup.row_eq`, `G75.Setup.col_eq`), the equivariance of the
cells, the folding (6.1)/(6.2) (`G75.joint_of_full`) and the passage to `α₀` (`G75.joint_alpha0`)
are proved. -/
def Reduction75 (pl : ProjectivePlane P L 26) : Prop :=
  ∀ H : Subgroup (Collineation pl), Nat.card H = 75 → ∀ ρ ∈ H, orderOf ρ = 3 → IsTypeA7 H ρ →
    ∃ α : G75.E5 →+ G75.E5, G75.IsFpf3 α ∧ ∃ S : G75.Setup pl, S.ρ = ρ ∧ S.Conds α

/-- **Computer part of Theorem 1.5 (2)** (Searches 1 and 2): the joint problem for
`α₀(x, y) = (y, -x - y)` has no solution, for any of the matrices `𝒜`. -/
def Computation75 : Prop := ∀ x : G75.Data, ¬ G75.Joint G75.alpha0 x

/-! ## Theorem 1.5 -/

/-- **Theorem 1.5 (1).** No collineation group of order `81`. -/
theorem theorem_1_5_1 (hR : Reduction81 pl) (hc : Computation81)
    (S : Subgroup (Collineation pl)) : Nat.card S ≠ 81 := by
  intro hS
  obtain ⟨x, h1, h2, h3, h4⟩ := hR S hS
  exact hc x ⟨h1, h2, h3, (Circulant.lift_iff x).2 h4⟩

/-- **Theorem 1.5 (2).** In a collineation group of order `75`, no element of order `3` is of
type A7. -/
theorem theorem_1_5_2 (hR : Reduction75 pl) (hc : Computation75)
    (H : Subgroup (Collineation pl)) (hH : Nat.card H = 75) {ρ : Collineation pl} (hρH : ρ ∈ H)
    (hρ : orderOf ρ = 3) : ¬ IsTypeA7 H ρ := by
  intro hA7
  obtain ⟨α, hα, S, -, hS⟩ := hR H hH ρ hρH hρ hA7
  have hF := S.fullConds_of_setup rfl α hα hS
  obtain ⟨z, hz⟩ := G75.joint_alpha0 α hα _ (G75.joint_of_full α hα _ hF)
  exact hc z hz

/-! ## The vertices (part of Lemma 6.1) -/

/-- In a group of order `75`, the elements of order `5` lie in one subgroup of order `25` (the
normal Sylow `5`-subgroup). -/
lemma exists_K25 (H : Subgroup (Collineation pl)) (hH : Nat.card H = 75) :
    ∃ K : Subgroup (Collineation pl), Nat.card K = 25 ∧ ∀ τ ∈ H, orderOf τ = 5 → τ ∈ K := by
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
  refine ⟨(Q : Subgroup H).map H.subtype, ?_, ?_⟩
  · rw [Subgroup.card_map_of_injective H.subtype_injective, hQ]; norm_num
  · intro τ hτH hτ
    let t : H := ⟨τ, hτH⟩
    have ht : orderOf t = 5 := by rw [← Subgroup.orderOf_coe]; exact hτ
    have hp : IsPGroup 5 (Subgroup.zpowers t) :=
      IsPGroup.of_card (n := 1) (by rw [Nat.card_zpowers, ht, pow_one])
    obtain ⟨Q', hQ'⟩ := hp.exists_le_sylow
    have hQQ : Q' = Q := Subsingleton.elim _ _
    subst hQQ
    exact ⟨t, hQ' (Subgroup.mem_zpowers t), rfl⟩

/-- In a subgroup of order `25`, all elements of order `5` have the same three fixed points
(Theorem 3.3 (1), (2)). -/
lemma fixedPts_eq_of_mem_25 (hC : Cigic pl) {K : Subgroup (Collineation pl)} (hK : Nat.card K = 25) :
    ∃ F : Finset P, F.card = 3 ∧ ∀ z ∈ K, orderOf z = 5 → z.fixedPts = F := by
  by_cases hcyc : ∃ g ∈ K, orderOf g = 25
  · obtain ⟨g, hgK, hg⟩ := hcyc
    refine ⟨(g ^ 5).fixedPts, card_fixedPts_pow_five hC hg, fun z hzK hz => ?_⟩
    have hle : Subgroup.zpowers g ≤ K := Subgroup.zpowers_le.2 hgK
    have heq := Subgroup.eq_of_le_of_card_ge hle (by rw [Nat.card_zpowers, hg, hK])
    have hz' : z ∈ Subgroup.zpowers g := by rw [heq]; exact hzK
    obtain ⟨i, hi, rfl⟩ := Finset.mem_image.1 (mem_zpowers_iff_mem_range_orderOf.mp hz')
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
    have : Fact (Nat.Prime 5) := ⟨by norm_num⟩
    obtain ⟨z0, hz0⟩ := exists_prime_orderOf_dvd_card' (G := K) 5 (by rw [hK]; norm_num)
    have hz0' : orderOf (z0 : Collineation pl) = 5 := (Subgroup.orderOf_coe z0).trans hz0
    have hne : ∀ z : Collineation pl, orderOf z = 5 → z ≠ 1 := by
      rintro z hz rfl; rw [orderOf_one] at hz; norm_num at hz
    refine ⟨fixAll K, ?_, fun z hzK hz => (theorem_3_3_1 hC K hK hK5 hzK (hne z hz)).1⟩
    rw [← (theorem_3_3_1 hC K hK hK5 z0.2 (hne _ hz0')).1]
    exact (theorem_3_3_1 hC K hK hK5 z0.2 (hne _ hz0')).2

/-- **The vertices** (Lemma 6.1, first step): in a collineation group of order `75`, the points
fixed by all elements of order `5` are exactly the three fixed points of any one of them. -/
theorem vertices (hC : Cigic pl) (H : Subgroup (Collineation pl)) (hH : Nat.card H = 75) :
    ∃ F : Finset P, F.card = 3 ∧ ∀ x, IsVertex H x ↔ x ∈ F := by
  obtain ⟨K, hK, hHK⟩ := exists_K25 H hH
  obtain ⟨F, hF3, hF⟩ := fixedPts_eq_of_mem_25 hC hK
  have : Fact (Nat.Prime 5) := ⟨by norm_num⟩
  obtain ⟨t, ht⟩ := exists_prime_orderOf_dvd_card' (G := H) 5 (by rw [hH]; norm_num)
  have ht' : orderOf (t : Collineation pl) = 5 := (Subgroup.orderOf_coe t).trans ht
  refine ⟨F, hF3, fun x => ⟨fun hx => ?_, fun hx τ hτH hτ => ?_⟩⟩
  · rw [← hF _ (hHK _ t.2 ht') ht', mem_fixedPts]
    exact hx _ t.2 ht'
  · rw [← mem_fixedPts, hF _ (hHK _ hτH hτ) hτ]
    exact hx

/-- An antiflag element does not fix the three vertices (Lemma 6.1). -/
theorem not_antiflag_typeB (hC : Cigic pl) (H : Subgroup (Collineation pl)) (hH : Nat.card H = 75)
    {ρ : Collineation pl} (hρ : ρ.IsAntiflag) : ¬ IsTypeB H ρ := by
  intro hB
  obtain ⟨F, hF3, hF⟩ := vertices hC H hH
  obtain ⟨c, a, -, hfP, -⟩ := hρ
  have hsub : F ⊆ ρ.fixedPts := fun x hx => mem_fixedPts.2 (hB x ((hF x).2 hx))
  rw [hfP] at hsub
  have := Finset.card_le_card hsub
  rw [hF3, Finset.card_singleton] at this
  norm_num at this

/-- **Theorem 1.5 (2), as stated in the paper**: every element of order `3` of a collineation
group of order `75` is of type B (a Fano element fixing the vertices) or of type A1. -/
theorem theorem_1_5_2_types (hC : Cigic pl) (hR : Reduction75 pl) (hc : Computation75)
    (H : Subgroup (Collineation pl)) (hH : Nat.card H = 75) {ρ : Collineation pl} (hρH : ρ ∈ H)
    (hρ : orderOf ρ = 3) : (ρ.IsFano ∧ IsTypeB H ρ) ∨ IsTypeA1 H ρ := by
  have hn := theorem_1_5_2 hR hc H hH hρH hρ
  by_cases hB : IsTypeB H ρ
  · rcases hC.order3 ρ hρ with h | h
    · exact absurd hB (not_antiflag_typeB hC H hH h)
    · exact Or.inl ⟨h, hB⟩
  · have hx : ∃ x, IsVertex H x ∧ ρ.toP x ≠ x := by
      by_contra h
      push_neg at h
      exact hB h
    rcases hC.order3 ρ hρ with h | h
    · exact Or.inr ⟨h, hx⟩
    · exact absurd ⟨h, hx⟩ hn

/-- **Theorem 1.5, last statement**: `G` is a `3`-group of order at most `27`, or has order `5`,
`25` or `13`, or is cyclic of order `15`, or is non-abelian of order `39`, or is non-abelian of
order `75` with no element of type A7. -/
theorem theorem_1_5 (hC : Cigic pl) (hR81 : Reduction81 pl) (hc81 : Computation81)
    (hR75 : Reduction75 pl) (hc75 : Computation75) :
    (∃ a ≤ 3, Nat.card (Collineation pl) = 3 ^ a) ∨
      Nat.card (Collineation pl) = 5 ∨ Nat.card (Collineation pl) = 25 ∨
      Nat.card (Collineation pl) = 13 ∨
      (Nat.card (Collineation pl) = 15 ∧ IsCyclic (Collineation pl)) ∨
      (Nat.card (Collineation pl) = 39 ∧ ¬ ∀ x y : Collineation pl, Commute x y) ∨
      (Nat.card (Collineation pl) = 75 ∧ (¬ ∀ x y : Collineation pl, Commute x y) ∧
        ∀ ρ : Collineation pl, orderOf ρ = 3 → ¬ IsTypeA7 ⊤ ρ) := by
  have h81 : Nat.card (Collineation pl) ≠ 81 := by
    have := theorem_1_5_1 hR81 hc81 ⊤
    rwa [Subgroup.card_top] at this
  rcases theorem_1_4 hC with ⟨a, ha, h⟩ | h | h | h | h | h | ⟨h, hna⟩
  · refine Or.inl ⟨a, ?_, h⟩
    by_contra ha3
    have : a = 4 := by omega
    subst this
    exact h81 (by rw [h]; norm_num)
  · exact Or.inr (Or.inl h)
  · exact Or.inr (Or.inr (Or.inl h))
  · exact Or.inr (Or.inr (Or.inr (Or.inl h)))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h))))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h)))))
  · refine Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨h, hna, ?_⟩)))))
    intro ρ hρ
    exact theorem_1_5_2 hR75 hc75 ⊤ (by rw [Subgroup.card_top, h]) (Subgroup.mem_top ρ) hρ

/-- **Theorem 1.5, the list of orders**: `|G| ∈ {1, 3, 5, 9, 13, 15, 25, 27, 39, 75}`. -/
theorem theorem_1_5_card (hC : Cigic pl) (hR81 : Reduction81 pl) (hc81 : Computation81) :
    Nat.card (Collineation pl) ∈ ({1, 3, 5, 9, 13, 15, 25, 27, 39, 75} : Finset ℕ) := by
  have h81 : Nat.card (Collineation pl) ≠ 81 := by
    have := theorem_1_5_1 hR81 hc81 ⊤
    rwa [Subgroup.card_top] at this
  have h := theorem_1_4_card hC
  simp only [Finset.mem_insert, Finset.mem_singleton] at h ⊢
  omega

end Order26
