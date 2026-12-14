import Order26.Flag

/-!
# The centraliser of a collineation of order `p` (copied from `projective-planes-order-2p-collineations`)

Copied from `Order2p/Centralizer.lean` with one change: Hughes' rational condition (H2) and the
number theory deriving Theorem 1.3 of that repository from it are replaced by the hypothesis
`SemiElationCondition pl p` (every collineation of order `p` is a semi-elation), which here comes
from Cigić's list of types (`Order26.Cigic`). (H1) is the hypothesis `hOdd`.

Let `pl` be a projective plane of order `n = 2p`, `p` prime, with collineation group `G`, and
`σ ∈ G` of order `p`. Results:

* `centralizer_eq_zpowers`: `C_G(σ) = ⟨σ⟩`;
* `card_sylow_eq`, `not_sq_dvd_card`: the Sylow `p`-subgroups have order `p`, so `p² ∤ |G|`;
* `card_normalizer_dvd`: `|N_G(⟨σ⟩)|` divides `p (p - 1) / 4` (for `p ≡ 1 mod 4`).
-/

open Finset
open scoped Classical

namespace Order26

/-! ## Orbits of a permutation of prime order -/

section orbit

variable {α : Type*} (g : Equiv.Perm α) (p : ℕ) [hp : Fact p.Prime]

/-- The orbit of `s` under `⟨g⟩` (for `g ^ p = 1`). -/
noncomputable def orb [Fintype α] (s : α) : Finset α := univ.image fun k : ZMod p => zact g k s

variable {g p}

lemma zact_natCast (hg : g ^ p = 1) (m : ℕ) : zact g (m : ZMod p) = g ^ m := by
  simp only [zact, ZMod.val_natCast]
  exact pow_mod_eq_of_pow_eq_one hg m

lemma mem_orb [Fintype α] (hg : g ^ p = 1) {s z : α} : z ∈ orb g p s ↔ ∃ m : ℕ, (g ^ m) s = z := by
  simp only [orb, mem_image, mem_univ, true_and]
  constructor
  · rintro ⟨k, rfl⟩
    exact ⟨k.val, rfl⟩
  · rintro ⟨m, rfl⟩
    exact ⟨m, by rw [zact_natCast hg]⟩

lemma self_mem_orb [Fintype α] (hg : g ^ p = 1) (s : α) : s ∈ orb g p s :=
  (mem_orb hg).mpr ⟨0, rfl⟩

lemma card_orb [Fintype α] (hg : g ^ p = 1) {s : α} (hs : g s ≠ s) : (orb g p s).card = p := by
  have hinj : Function.Injective (fun m : ZMod p => zact g m s) := by
    intro m m' h
    simp only at h
    have h2 : zact g (-m' + m) s = s := by
      rw [zact_add g hg, Equiv.Perm.mul_apply, h, ← Equiv.Perm.mul_apply, ← zact_add g hg,
        neg_add_cancel, zact_zero]; rfl
    have := zact_free g p hg hs h2
    linear_combination this
  rw [orb, card_image_of_injective _ hinj, card_univ, ZMod.card]

lemma dvd_of_pow_apply [Fintype α] (hg : g ^ p = 1) {s : α} (hs : g s ≠ s) {m : ℕ}
    (h : (g ^ m) s = s) : p ∣ m := by
  have := zact_free g p hg hs (m := (m : ZMod p)) (by rw [zact_natCast hg]; exact h)
  exact (ZMod.natCast_eq_zero_iff m p).mp this

lemma pow_inv_apply (hg : g ^ p = 1) (m : ℕ) (y : α) : (g ^ ((p - 1) * m)) ((g ^ m) y) = y := by
  have e : (p - 1) * m + m = p * m := by
    have h1 := hp.out.one_le
    calc (p - 1) * m + m = (p - 1 + 1) * m := by ring
      _ = p * m := by rw [Nat.sub_add_cancel h1]
  rw [← Equiv.Perm.mul_apply, ← pow_add, e, pow_mul, hg, one_pow]
  rfl

lemma orb_subset [Fintype α] (hg : g ^ p = 1) {S : Finset α} (hS : ∀ z ∈ S, g z ∈ S) {s : α}
    (hs : s ∈ S) : orb g p s ⊆ S := by
  intro z hz
  obtain ⟨m, rfl⟩ := (mem_orb hg).mp hz
  exact pow_mem_of_inv g hS hs m

lemma commute_pow_apply {a : Equiv.Perm α} (h : Commute a g) (m : ℕ) (z : α) :
    a ((g ^ m) z) = (g ^ m) (a z) := by
  have := congrArg (fun f : Equiv.Perm α => f z) (h.pow_right m).eq
  simpa only [Equiv.Perm.mul_apply] using this

end orbit

/-! ## Geometry: a collineation fixing a line pointwise -/

variable {P L : Type*} [Fintype P] [Fintype L] {n : ℕ} {pl : ProjectivePlane P L n}

namespace Collineation

lemma toP_commute {c σ : Collineation pl} (h : Commute c σ) : Commute c.toP σ.toP :=
  congrArg Collineation.toP h.eq

lemma toL_commute {c σ : Collineation pl} (h : Commute c σ) : Commute c.toL σ.toL :=
  congrArg Collineation.toL h.eq

/-- A collineation fixing a line `a` pointwise and two points off `a` is the identity. -/
theorem eq_one_of_fix_line_two (hn : 2 ≤ n) {τ : Collineation pl} {a : L}
    (ha : ∀ x, pl.inc x a → τ.toP x = x) {Q₁ Q₂ : P} (hQ : Q₁ ≠ Q₂) (h₁ : ¬ pl.inc Q₁ a)
    (h₂ : ¬ pl.inc Q₂ a) (hf₁ : τ.toP Q₁ = Q₁) (hf₂ : τ.toP Q₂ = Q₂) : τ = 1 := by
  -- every line through a fixed point off `a` is fixed
  have hA : ∀ Q, ¬ pl.inc Q a → τ.toP Q = Q → ∀ ℓ, pl.inc Q ℓ → τ.toL ℓ = ℓ := by
    intro Q hQa hQf ℓ hQℓ
    have hℓa : ℓ ≠ a := fun h => hQa (h ▸ hQℓ)
    obtain ⟨z, ⟨hzℓ, hza⟩, -⟩ := pl.point_on ℓ a hℓa
    have hzQ : z ≠ Q := fun h => hQa (h ▸ hza)
    exact τ.fixed_line_of_fixed_points (ha z hza) hQf hzQ hzℓ hQℓ
  obtain ⟨k, ⟨hk₁, hk₂⟩, -⟩ := pl.line_through Q₁ Q₂ hQ
  -- points off the line `k = Q₁Q₂`
  have hB : ∀ X, ¬ pl.inc X k → τ.toP X = X := by
    intro X hXk
    have hX1 : X ≠ Q₁ := fun h => hXk (h ▸ hk₁)
    have hX2 : X ≠ Q₂ := fun h => hXk (h ▸ hk₂)
    obtain ⟨m₁, ⟨hXm₁, hQm₁⟩, -⟩ := pl.line_through X Q₁ hX1
    obtain ⟨m₂, ⟨hXm₂, hQm₂⟩, -⟩ := pl.line_through X Q₂ hX2
    have hm : m₁ ≠ m₂ := by
      intro h
      rw [← h] at hQm₂
      have : m₁ = k := pl.eq_of_inc_inc hQ hQm₁ hQm₂ hk₁ hk₂
      exact hXk (this ▸ hXm₁)
    exact τ.fixed_point_of_fixed_lines (hA _ h₁ hf₁ _ hQm₁) (hA _ h₂ hf₂ _ hQm₂) hm hXm₁ hXm₂
  apply eq_one_of_toP_eq_one (by omega)
  refine Equiv.ext fun X => ?_
  show τ.toP X = X
  by_cases hXk : pl.inc X k
  · obtain ⟨Y, hYa, hYk⟩ := pl.exists_point_off hn a k
    have hYf := hB Y hYk
    have hXY : X ≠ Y := fun h => hYk (h ▸ hXk)
    obtain ⟨m, ⟨hXm, hYm⟩, -⟩ := pl.line_through X Y hXY
    have hmk : m ≠ k := fun h => hYk (h ▸ hYm)
    exact τ.fixed_point_of_fixed_lines (hA _ hYa hYf _ hYm) (hA _ h₁ hf₁ _ hk₁) hmk hXm hXk
  · exact hB X hXk

lemma fixed_iff {σ : Collineation pl} {P₀ : P} (h : σ.fixedPts = {P₀}) (z : P) :
    σ.toP z = z ↔ z = P₀ := by
  have := congrArg (z ∈ ·) h
  simpa [fixedPts] using this

lemma fixedL_iff {σ : Collineation pl} {L₀ : L} (h : σ.fixedLines = {L₀}) (ℓ : L) :
    σ.toL ℓ = ℓ ↔ ℓ = L₀ := by
  have := congrArg (ℓ ∈ ·) h
  simpa [fixedLines] using this

/-- An element commuting with `σ` fixes the unique fixed point of `σ`. -/
lemma comm_fix_pt {σ c : Collineation pl} {P₀ : P} (h : σ.fixedPts = {P₀}) (hc : Commute c σ) :
    c.toP P₀ = P₀ := by
  refine (fixed_iff h _).mp ?_
  have := congrArg (fun f : Equiv.Perm P => f P₀) (toP_commute hc).eq
  simp only [Equiv.Perm.mul_apply] at this
  rw [← this, (fixed_iff h P₀).mpr rfl]

/-- An element commuting with `σ` fixes the unique fixed line of `σ`. -/
lemma comm_fix_line {σ c : Collineation pl} {L₀ : L} (h : σ.fixedLines = {L₀})
    (hc : Commute c σ) : c.toL L₀ = L₀ := by
  refine (fixedL_iff h _).mp ?_
  have := congrArg (fun f : Equiv.Perm L => f L₀) (toL_commute hc).eq
  simp only [Equiv.Perm.mul_apply] at this
  rw [← this, (fixedL_iff h L₀).mpr rfl]

lemma inc_fixed_line {c : Collineation pl} {L₀ : L} (h : c.toL L₀ = L₀) (z : P) :
    pl.inc (c.toP z) L₀ ↔ pl.inc z L₀ := by
  have := c.inc_iff z L₀
  rwa [h] at this

end Collineation

/-! ## Semi-elations -/

/-- Every collineation of order `p` is a semi-elation: its fixed points and fixed lines are a single
flag. -/
def SemiElationCondition (pl : ProjectivePlane P L n) (p : ℕ) : Prop :=
  ∀ τ : Collineation pl, τ ^ p = 1 → τ ≠ 1 →
    ∃ (c : P) (a : L), pl.inc c a ∧ τ.fixedPts = {c} ∧ τ.fixedLines = {a}

/-! ## The centraliser -/

section cent

variable {p : ℕ} [hp : Fact p.Prime]

open Collineation

/-- The points of `L₀` other than `P₀`. -/
noncomputable def lineMinus (pl : ProjectivePlane P L n) (P₀ : P) (L₀ : L) : Finset P :=
  (univ.filter fun z => pl.inc z L₀).erase P₀

lemma mem_lineMinus {P₀ z : P} {L₀ : L} : z ∈ lineMinus pl P₀ L₀ ↔ pl.inc z L₀ ∧ z ≠ P₀ := by
  simp [lineMinus, and_comm]

omit hp in
lemma card_lineMinus (hn : n = 2 * p) {P₀ : P} {L₀ : L} (h : pl.inc P₀ L₀) :
    (lineMinus pl P₀ L₀).card = 2 * p := by
  rw [lineMinus, card_erase_of_mem (by simpa using h), pl.card_on_line]
  omega

/-- An element commuting with `σ` maps `L₀ ∖ {P₀}` into itself. -/
lemma comm_mapsTo {σ c : Collineation pl} {P₀ : P} {L₀ : L} (hfP : σ.fixedPts = {P₀})
    (hfL : σ.fixedLines = {L₀}) (hc : Commute c σ) {z : P} (hz : z ∈ lineMinus pl P₀ L₀) :
    c.toP z ∈ lineMinus pl P₀ L₀ := by
  rw [mem_lineMinus] at hz ⊢
  refine ⟨(inc_fixed_line (comm_fix_line hfL hc) z).mpr hz.1, fun h => hz.2 ?_⟩
  rw [← comm_fix_pt hfP hc] at h
  exact c.toP.injective h

/-- **Key step.** A non-trivial `τ` of prime order commuting with `σ` fixes no point `x ≠ P₀`
of `L₀`. -/
theorem key_prime (hn : n = 2 * p) (hOdd : Odd (Nat.card (Collineation pl)))
    (hH : SemiElationCondition pl p) {σ : Collineation pl} (hσp : σ ^ p = 1) {P₀ : P} {L₀ : L}
    (hPL : pl.inc P₀ L₀) (hfP : σ.fixedPts = {P₀}) (hfL : σ.fixedLines = {L₀}) {x : P}
    (hx : x ∈ lineMinus pl P₀ L₀) {τ : Collineation pl} (hτσ : Commute τ σ)
    (hτx : τ.toP x = x) {r : ℕ} (hr : r.Prime) (hτr : τ ^ r = 1) (hτ1 : τ ≠ 1) : False := by
  have hτP := comm_fix_pt hfP hτσ
  have hxP : x ≠ P₀ := (mem_lineMinus.mp hx).2
  by_cases hrp : r = p
  · -- `τ` has order `p` and fixes `P₀` and `x`
    subst hrp
    obtain ⟨c₀, a₀, -, hc₀, -⟩ := hH τ hτr hτ1
    have h1 := (fixed_iff hc₀ x).mp hτx
    have h2 := (fixed_iff hc₀ P₀).mp hτP
    exact hxP (h1.trans h2.symm)
  set g := σ.toP with hgdef
  have hg : g ^ p = 1 := by rw [hgdef, ← pow_toP, hσp]; rfl
  have hτr' : τ.toP ^ r = 1 := by rw [← pow_toP, hτr]; rfl
  set S := lineMinus pl P₀ L₀ with hSdef
  have hgS : ∀ z ∈ S, g z ∈ S := fun z hz => comm_mapsTo hfP hfL (Commute.refl σ) hz
  have hmoved : ∀ z ∈ S, g z ≠ z := fun z hz h =>
    (mem_lineMinus.mp hz).2 ((fixed_iff hfP z).mp h)
  have hgc := toP_commute hτσ
  have hcardS : S.card = 2 * p := card_lineMinus hn hPL
  -- `τ` fixes every point of `L₀`
  have hfixS : ∀ y ∈ S, τ.toP y = y := by
    intro y hy
    by_cases hyO : y ∈ orb g p x
    · obtain ⟨m, rfl⟩ := (mem_orb hg).mp hyO
      rw [commute_pow_apply hgc, hτx]
    -- the orbit of `y` is the rest of `S`
    have hdisj : Disjoint (orb g p x) (orb g p y) := by
      rw [Finset.disjoint_left]
      intro z hz1 hz2
      obtain ⟨i, rfl⟩ := (mem_orb hg).mp hz1
      obtain ⟨j, hj⟩ := (mem_orb hg).mp hz2
      apply hyO
      rw [mem_orb hg]
      refine ⟨(p - 1) * j + i, ?_⟩
      rw [pow_add, Equiv.Perm.mul_apply, ← hj, pow_inv_apply hg]
    have hunion : orb g p x ∪ orb g p y = S := by
      apply Finset.eq_of_subset_of_card_le
      · exact Finset.union_subset (orb_subset hg hgS hx) (orb_subset hg hgS hy)
      · rw [Finset.card_union_of_disjoint hdisj, card_orb hg (hmoved x hx),
          card_orb hg (hmoved y hy), hcardS]
        omega
    have hτy : τ.toP y ∈ orb g p y := by
      have h1 : τ.toP y ∈ S := comm_mapsTo hfP hfL hτσ hy
      rw [← hunion, Finset.mem_union] at h1
      refine h1.resolve_left fun h => hyO ?_
      obtain ⟨i, hi⟩ := (mem_orb hg).mp h
      rw [← hτx, ← commute_pow_apply hgc] at hi
      rw [mem_orb hg]
      exact ⟨i, τ.toP.injective hi⟩
    obtain ⟨j, hj⟩ := (mem_orb hg).mp hτy
    have hpow : ∀ k : ℕ, (τ.toP ^ k) y = (g ^ (j * k)) y := by
      intro k
      induction k with
      | zero => simp
      | succ k ih =>
        rw [pow_succ', Equiv.Perm.mul_apply, ih, commute_pow_apply hgc, ← hj,
          ← Equiv.Perm.mul_apply, ← pow_add, mul_add, mul_one]
    have hr' := hpow r
    rw [hτr'] at hr'
    have hdvd := dvd_of_pow_apply hg (hmoved y hy) hr'.symm
    have hpj : p ∣ j := by
      rcases (Nat.Prime.dvd_mul hp.out).mp hdvd with h | h
      · exact h
      · exact absurd ((Nat.prime_dvd_prime_iff_eq hp.out hr).mp h).symm hrp
    obtain ⟨t, rfl⟩ := hpj
    rw [← hj, pow_mul, hg, one_pow]
    rfl
  have hfixL : ∀ z, pl.inc z L₀ → τ.toP z = z := by
    intro z hz
    by_cases hzP : z = P₀
    · rw [hzP]; exact hτP
    · exact hfixS z (mem_lineMinus.mpr ⟨hz, hzP⟩)
  have hσL : σ.toL L₀ = L₀ := (fixedL_iff hfL L₀).mpr rfl
  by_cases hQ : ∃ Q, ¬ pl.inc Q L₀ ∧ τ.toP Q = Q
  · -- a fixed point `Q` off `L₀` gives a second one, `σ Q`
    obtain ⟨Q, hQL, hQf⟩ := hQ
    have hQP : Q ≠ P₀ := fun h => hQL (h ▸ hPL)
    have hσQ : σ.toP Q ≠ Q := fun h => hQP ((fixed_iff hfP Q).mp h)
    have hσQL : ¬ pl.inc (σ.toP Q) L₀ := by rwa [inc_fixed_line hσL]
    have hτσQ : τ.toP (σ.toP Q) = σ.toP Q := by
      have := commute_pow_apply hgc 1 Q
      rwa [pow_one, hQf] at this
    exact hτ1 (eq_one_of_fix_line_two (by have := hp.out.two_le; omega) hfixL (Ne.symm hσQ) hQL hσQL hQf hτσQ)
  · -- `τ` fixes exactly the `2p + 1` points of `L₀`, so `r ∣ 4p²`
    push Not at hQ
    have hfix : τ.fixedPts = univ.filter fun z => pl.inc z L₀ := by
      ext z
      simp only [Collineation.fixedPts, mem_filter, mem_univ, true_and]
      exact ⟨fun h => by_contra fun hz => hQ z hz h, hfixL z⟩
    have := Fact.mk hr
    have hmod := τ.card_fixedPts_modEq r hτr'
    rw [hfix, pl.card_on_line, pl.card_points] at hmod
    have hdvd : r ∣ (2 * p) * (2 * p) := by
      have := (Nat.modEq_iff_dvd' (by omega)).mp hmod.symm
      rw [hn] at this
      convert this using 1
      rw [add_assoc, Nat.add_sub_cancel, sq]
    have hr2p : r ∣ 2 * p := by
      rcases hr.dvd_mul.mp hdvd with h | h <;> exact h
    rcases hr.dvd_mul.mp hr2p with h | h
    · have hr2 : r = 2 := (Nat.prime_dvd_prime_iff_eq hr Nat.prime_two).mp h
      have hord : orderOf τ = 2 := hr2 ▸ orderOf_eq_prime hτr hτ1
      have := hOdd.of_dvd_nat (hord ▸ orderOf_dvd_natCard τ)
      exact (Nat.not_even_iff_odd.mpr this) even_two
    · exact hrp ((Nat.prime_dvd_prime_iff_eq hr hp.out).mp h)

/-- **Step 1.** An element commuting with `σ` maps `x ∈ L₀ ∖ {P₀}` into the `σ`-orbit of `x`.
This uses (H1): otherwise it would interchange the two `σ`-orbits on `L₀ ∖ {P₀}`. -/
theorem comm_mem_orb (hn : n = 2 * p) (hOdd : Odd (Nat.card (Collineation pl)))
    {σ : Collineation pl} (hσp : σ ^ p = 1) {P₀ : P} {L₀ : L} (hPL : pl.inc P₀ L₀)
    (hfP : σ.fixedPts = {P₀}) (hfL : σ.fixedLines = {L₀}) {x : P}
    (hx : x ∈ lineMinus pl P₀ L₀) {c : Collineation pl} (hc : Commute c σ) :
    c.toP x ∈ orb σ.toP p x := by
  set g := σ.toP with hgdef
  have hg : g ^ p = 1 := by rw [hgdef, ← pow_toP, hσp]; rfl
  set S := lineMinus pl P₀ L₀ with hSdef
  have hgS : ∀ z ∈ S, g z ∈ S := fun z hz => comm_mapsTo hfP hfL (Commute.refl σ) hz
  have hmoved : ∀ z ∈ S, g z ≠ z := fun z hz h =>
    (mem_lineMinus.mp hz).2 ((fixed_iff hfP z).mp h)
  have hgc := toP_commute hc
  have hcardS : S.card = 2 * p := card_lineMinus hn hPL
  set O := orb g p x with hOdef
  have hOS : O ⊆ S := orb_subset hg hgS hx
  have hcardO : O.card = p := card_orb hg (hmoved x hx)
  by_contra hcx
  -- `c` maps the orbit `O` of `x` off `O`, and the rest of `S` into `O`
  have hA1 : ∀ z ∈ O, c.toP z ∉ O := by
    intro z hz hcz
    obtain ⟨m, rfl⟩ := (mem_orb hg).mp hz
    obtain ⟨i, hi⟩ := (mem_orb hg).mp hcz
    apply hcx
    rw [mem_orb hg]
    refine ⟨(p - 1) * m + i, ?_⟩
    rw [pow_add, Equiv.Perm.mul_apply, hi, commute_pow_apply hgc, pow_inv_apply hg]
  have hA2 : ∀ z ∈ S, z ∉ O → c.toP z ∈ O := by
    intro z hzS hzO
    by_contra hcz
    have hmaps : Set.MapsTo c.toP (insert z O : Finset P) (S \ O : Finset P) := by
      intro w hw
      have hw' : w ∈ insert z O := hw
      apply Finset.mem_coe.mpr
      rw [Finset.mem_sdiff]
      rcases Finset.mem_insert.mp hw' with rfl | hw''
      · exact ⟨comm_mapsTo hfP hfL hc hzS, hcz⟩
      · exact ⟨comm_mapsTo hfP hfL hc (hOS hw''), hA1 w hw''⟩
    have hle := Finset.card_le_card_of_injOn c.toP hmaps c.toP.injective.injOn
    rw [Finset.card_insert_of_notMem hzO, Finset.card_sdiff_of_subset hOS, hcardS,
      hcardO] at hle
    omega
  -- so `cᵐ x ∈ O` exactly for even `m`
  have hpar : ∀ m : ℕ, (c.toP ^ m) x ∈ S ∧ ((c.toP ^ m) x ∈ O ↔ Even m) := by
    intro m
    induction m with
    | zero => exact ⟨hx, by simpa using self_mem_orb hg x⟩
    | succ m ih =>
      rw [pow_succ', Equiv.Perm.mul_apply]
      refine ⟨comm_mapsTo hfP hfL hc ih.1, ?_⟩
      rw [Nat.even_add_one]
      by_cases hm : Even m
      · have := hA1 _ (ih.2.mpr hm)
        simp [this, hm]
      · have := hA2 _ ih.1 (fun h => hm (ih.2.mp h))
        simp [this, hm]
  have h1 := (hpar (Nat.card (Collineation pl))).2
  rw [← pow_toP, pow_card_eq_one', one_toP] at h1
  exact (Nat.not_even_iff_odd.mpr hOdd) (h1.mp (self_mem_orb hg x))

/-- An element commuting with `σ` and fixing a point `x ≠ P₀` of `L₀` is trivial. -/
theorem eq_one_of_comm_fix (hn : n = 2 * p)
    (hOdd : Odd (Nat.card (Collineation pl))) (hH : SemiElationCondition pl p) {σ : Collineation pl}
    (hσp : σ ^ p = 1) {P₀ : P} {L₀ : L} (hPL : pl.inc P₀ L₀) (hfP : σ.fixedPts = {P₀})
    (hfL : σ.fixedLines = {L₀}) {x : P} (hx : x ∈ lineMinus pl P₀ L₀) {d : Collineation pl}
    (hd : Commute d σ) (hdx : d.toP x = x) : d = 1 := by
  by_contra hd1
  have h0 : orderOf d ≠ 0 := (orderOf_pos d).ne'
  have h1 : orderOf d ≠ 1 := fun h => hd1 (orderOf_eq_one_iff.mp h)
  have hr : (orderOf d).minFac.Prime := Nat.minFac_prime h1
  have hτ := orderOf_pow_orderOf_div h0 (Nat.minFac_dvd (orderOf d))
  refine key_prime hn hOdd hH hσp hPL hfP hfL hx
    (hd.pow_left (orderOf d / (orderOf d).minFac)) ?_ hr ?_ ?_
  · rw [pow_toP]
    exact Equiv.Perm.pow_apply_eq_self_of_apply_eq_self hdx _
  · have := pow_orderOf_eq_one (d ^ (orderOf d / (orderOf d).minFac))
    rwa [hτ] at this
  · intro h
    rw [h, orderOf_one] at hτ
    exact hr.one_lt.ne hτ

/-- An element of order `p` with `p ≡ 5 (mod 8)` is a semi-elation (Theorem 1.3, from (H2)). -/
theorem semi_elation_of_orderOf (hH : SemiElationCondition pl p)
    {σ : Collineation pl} (hσ : orderOf σ = p) :
    ∃ (c : P) (a : L), pl.inc c a ∧ σ.fixedPts = {c} ∧ σ.fixedLines = {a} := by
  have hσp : σ ^ p = 1 := hσ ▸ pow_orderOf_eq_one σ
  have hσ1 : σ ≠ 1 := by
    rintro rfl
    rw [orderOf_one] at hσ
    exact hp.out.one_lt.ne hσ
  exact hH σ hσp hσ1

/-- **Theorem 1.4, first part.** `C_G(σ) = ⟨σ⟩`, assuming (H1) `hOdd` and (H2) `hH`. -/
theorem centralizer_eq_zpowers (hn : n = 2 * p)
    (hOdd : Odd (Nat.card (Collineation pl))) (hH : SemiElationCondition pl p) {σ : Collineation pl}
    (hσ : orderOf σ = p) : Subgroup.centralizer {σ} = Subgroup.zpowers σ := by
  have hσp : σ ^ p = 1 := hσ ▸ pow_orderOf_eq_one σ
  obtain ⟨P₀, L₀, hPL, hfP, hfL⟩ := semi_elation_of_orderOf hH hσ
  have hpos : 0 < (lineMinus pl P₀ L₀).card := by
    rw [card_lineMinus hn hPL]
    have := hp.out.two_le
    omega
  obtain ⟨x, hx⟩ := Finset.card_pos.mp hpos
  apply le_antisymm
  · intro c hc
    rw [Subgroup.mem_centralizer_singleton_iff] at hc
    have hg : σ.toP ^ p = 1 := by rw [← pow_toP, hσp]; rfl
    obtain ⟨k, hk⟩ := (mem_orb hg).mp (comm_mem_orb hn hOdd hσp hPL hfP hfL hx hc)
    have hd : Commute ((σ ^ k)⁻¹ * c) σ := ((Commute.refl σ).pow_left k).inv_left.mul_left hc
    have hdx : ((σ ^ k)⁻¹ * c).toP x = x := by
      rw [mul_toP, inv_toP, pow_toP, Equiv.Perm.mul_apply, ← hk]
      exact Equiv.symm_apply_apply _ _
    have := eq_one_of_comm_fix hn hOdd hH hσp hPL hfP hfL hx hd hdx
    rw [inv_mul_eq_one] at this
    rw [← this]
    exact Subgroup.npow_mem_zpowers σ k
  · rw [Subgroup.zpowers_le, Subgroup.mem_centralizer_singleton_iff]

/-- **Theorem 1.4, second part.** The Sylow `p`-subgroups of `G` have order `p`. -/
theorem card_sylow_eq (hn : n = 2 * p)
    (hOdd : Odd (Nat.card (Collineation pl))) (hH : SemiElationCondition pl p) {σ : Collineation pl}
    (hσ : orderOf σ = p) (S : Sylow p (Collineation pl)) :
    Nat.card (S : Subgroup (Collineation pl)) = p := by
  have hcard := S.card_eq_multiplicity
  have hpG : p ∣ Nat.card (Collineation pl) := hσ ▸ orderOf_dvd_natCard σ
  have hf := hp.out.factorization_pos_of_dvd Nat.card_pos.ne' hpG
  obtain ⟨k, hk, hck⟩ := IsPGroup.card_center_eq_prime_pow hcard hf
  have hpc : p ∣ Nat.card (Subgroup.center (S : Subgroup (Collineation pl))) :=
    hck ▸ dvd_pow_self p hk.ne'
  obtain ⟨z, hz⟩ := exists_prime_orderOf_dvd_card' p hpc
  have hz' : orderOf (((z : (S : Subgroup (Collineation pl))) : Collineation pl)) = p := by
    rw [Subgroup.orderOf_coe, Subgroup.orderOf_coe, hz]
  have hle : (S : Subgroup (Collineation pl)) ≤
      Subgroup.zpowers ((z : (S : Subgroup (Collineation pl))) : Collineation pl) := by
    rw [← centralizer_eq_zpowers hn hOdd hH hz']
    intro s hs
    rw [Subgroup.mem_centralizer_singleton_iff]
    exact congrArg Subtype.val (Subgroup.mem_center_iff.mp z.2 ⟨s, hs⟩)
  have h1 := Subgroup.card_le_of_le hle
  rw [Nat.card_zpowers, hz'] at h1
  have h2 : p ∣ Nat.card (S : Subgroup (Collineation pl)) := hcard ▸ dvd_pow_self p hf.ne'
  exact le_antisymm h1 (Nat.le_of_dvd Nat.card_pos h2)

/-- **Theorem 1.4, second part.** `p² ∤ |G|`. -/
theorem not_sq_dvd_card (hn : n = 2 * p)
    (hOdd : Odd (Nat.card (Collineation pl))) (hH : SemiElationCondition pl p) {σ : Collineation pl}
    (hσ : orderOf σ = p) : ¬ p ^ 2 ∣ Nat.card (Collineation pl) := by
  intro h
  obtain ⟨S⟩ : Nonempty (Sylow p (Collineation pl)) := inferInstance
  have := S.pow_dvd_card_of_pow_dvd_card h
  rw [card_sylow_eq hn hOdd hH hσ S] at this
  have := Nat.le_of_dvd hp.out.pos this
  nlinarith [hp.out.two_le]

/-- **Theorem 1.4, third part.** `|N_G(⟨σ⟩)|` divides `p (p - 1) / 4`. -/
theorem card_normalizer_dvd (hp4 : p % 4 = 1) (hn : n = 2 * p)
    (hOdd : Odd (Nat.card (Collineation pl))) (hH : SemiElationCondition pl p) {σ : Collineation pl}
    (hσ : orderOf σ = p) :
    Nat.card (Subgroup.normalizer (Subgroup.zpowers σ : Set (Collineation pl))) ∣
      p * ((p - 1) / 4) := by
  set H := Subgroup.zpowers σ with hHdef
  have hC : Subgroup.centralizer (H : Set (Collineation pl)) = H := by
    apply le_antisymm
    · exact (Subgroup.centralizer_le (Set.singleton_subset_iff.mpr (Subgroup.mem_zpowers σ))).trans
        (centralizer_eq_zpowers hn hOdd hH hσ).le
    · intro g hg
      rw [Subgroup.mem_centralizer_iff]
      intro h hh
      obtain ⟨i, rfl⟩ := Subgroup.mem_zpowers_iff.mp hg
      obtain ⟨j, rfl⟩ := Subgroup.mem_zpowers_iff.mp hh
      exact (Commute.zpow_zpow_self σ j i).eq
  have key := Subgroup.card_dvd_of_injective _
    (QuotientGroup.kerLift_injective H.normalizerMonoidHom)
  rw [Subgroup.normalizerMonoidHom_ker, ← Subgroup.index, ← Subgroup.relIndex, hC,
    IsCyclic.card_mulAut, hHdef, Nat.card_zpowers, hσ, Nat.totient_prime hp.out] at key
  have hrel := Subgroup.relIndex_mul_card (H := H) (K := Subgroup.normalizer (H : Set _))
  rw [inf_of_le_left Subgroup.le_normalizer, hHdef, Nat.card_zpowers, hσ] at hrel
  have hodd : Odd (Nat.card (Subgroup.normalizer (H : Set (Collineation pl)))) :=
    hOdd.of_dvd_nat (Subgroup.card_subgroup_dvd_card _)
  rw [← hrel] at hodd
  have hcop := (Nat.Odd.of_mul_left hodd).coprime_two_right.pow_right 2
  have h4 : p - 1 = (p - 1) / 4 * 2 ^ 2 := by omega
  rw [h4] at key
  rw [← hrel, mul_comm]
  exact Nat.mul_dvd_mul_left p (hcop.dvd_of_dvd_mul_right key)

end cent

/-- **Corollary 1.5.** In a projective plane of order `26`, assuming (H1) and (H2), every
collineation `σ` of order `13` is a semi-elation, `C_G(σ) = ⟨σ⟩`, `13² ∤ |G|`, and
`|N_G(⟨σ⟩)|` divides `39`. -/
theorem corollary_26 {pl : ProjectivePlane P L 26} (hOdd : Odd (Nat.card (Collineation pl)))
    (hH : SemiElationCondition pl 13) {σ : Collineation pl} (hσ : orderOf σ = 13) :
    (∃ (c : P) (a : L), pl.inc c a ∧ σ.fixedPts = {c} ∧ σ.fixedLines = {a}) ∧
      Subgroup.centralizer {σ} = Subgroup.zpowers σ ∧
      ¬ 13 ^ 2 ∣ Nat.card (Collineation pl) ∧
      Nat.card (Subgroup.normalizer (Subgroup.zpowers σ : Set (Collineation pl))) ∣ 39 := by
  have : Fact (Nat.Prime 13) := ⟨by norm_num⟩
  exact ⟨semi_elation_of_orderOf hH hσ,
    centralizer_eq_zpowers (by norm_num) hOdd hH hσ,
    not_sq_dvd_card (by norm_num) hOdd hH hσ,
    card_normalizer_dvd (p := 13) (by norm_num) (by norm_num) hOdd hH hσ⟩

end Order26
