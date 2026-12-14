import Order26.Elation

/-!
# Fixed structure of a collineation of order `p` in a plane of order `2p` (Lemma 3.1, Theorem 1.3)

Throughout, `p ≥ 3` is prime, `n = 2p` and `σ` is a collineation with `σ ^ p = 1`, `σ ≠ 1`.

* `card_fon_cases`: a fixed line carries `1`, `p + 1` or `2p + 1` fixed points.
* `fixed_of_on_line`: a line with two fixed points and a fixed point off it is fixed pointwise
  (this replaces Bruck's bound on subplanes used in the paper).
* `exists_line_all_fixed`: all fixed points of `σ` lie on one fixed line (Lemma 3.1, first half).
* `card_fixedPts_cases`: `σ` has `1` or `p + 1` fixed points (Lemma 3.1, with `2p + 1` excluded by
  Corollary 1.2, as in the proof of Theorem 1.3).
* `semi_elation_of_card_ne`: if moreover `σ` does not have exactly `p + 1` fixed points, then `σ`
  fixes exactly one point and one line, and they are incident.
-/

open Finset
open scoped Classical

namespace Order26

variable {P L : Type*} [Fintype P] [Fintype L] {n : ℕ}

namespace ProjectivePlane

variable (pl : ProjectivePlane P L n)

/-- Any two points lie on a common line. -/
lemma exists_line (x y : P) : ∃ ℓ, pl.inc x ℓ ∧ pl.inc y ℓ := by
  by_cases h : x = y
  · subst h
    obtain ⟨ℓ, hℓ⟩ : (univ.filter fun ℓ => pl.inc x ℓ).Nonempty := by
      rw [← Finset.card_pos, pl.card_through]; omega
    simp only [mem_filter, mem_univ, true_and] at hℓ
    exact ⟨ℓ, hℓ, hℓ⟩
  · exact (pl.line_through x y h).exists

end ProjectivePlane

namespace Collineation

variable {pl : ProjectivePlane P L n}

lemma pow_toP (σ : Collineation pl) (k : ℕ) : (σ ^ k).toP = σ.toP ^ k := by
  induction k with
  | zero => rfl
  | succ k ih => rw [pow_succ, pow_succ, mul_toP, ih]

/-- A collineation fixing every point is the identity. -/
lemma eq_one_of_toP_eq_one (hn : 1 ≤ n) {σ : Collineation pl} (h : σ.toP = 1) : σ = 1 := by
  have hall : ∀ x, σ.toP x = x := fun x => by rw [h]; rfl
  refine ext' h ?_
  ext ℓ
  show σ.toL ℓ = ℓ
  refine pl.line_eq_of_same_points hn (fun y => ?_)
  have h' := σ.inc_iff y ℓ
  rw [hall y] at h'
  exact h'

end Collineation

lemma mod_one_cases {p a : ℕ} (hp : 2 ≤ p) (ha : a % p = 1) (hle : a ≤ 2 * p + 1) :
    a = 1 ∨ a = p + 1 ∨ a = 2 * p + 1 := by
  have h := Nat.div_add_mod a p
  rw [ha] at h
  obtain ⟨q, hqdef⟩ : ∃ q, q = a / p := ⟨_, rfl⟩
  rw [← hqdef] at h
  have hq : q ≤ 2 := by
    by_contra hq
    have : p * 3 ≤ p * q := Nat.mul_le_mul_left p (by omega)
    omega
  interval_cases q <;> omega

lemma two_mul_add_one_mod {p : ℕ} (hp : 2 ≤ p) : (2 * p + 1) % p = 1 := by
  rw [show 2 * p + 1 = 1 + p * 2 by ring, Nat.add_mul_mod_self_left]
  exact Nat.mod_eq_of_lt (by omega)

section fixed

variable {pl : ProjectivePlane P L n} {p : ℕ} [hp : Fact p.Prime]

/-- The fixed points on a fixed line number `1`, `p + 1` or `2p + 1`. -/
theorem card_fon_cases (hn : n = 2 * p) {σ : Collineation pl} (hσ : σ.toP ^ p = 1) {ℓ : L}
    (hℓ : σ.toL ℓ = ℓ) :
    (σ.fixedPts.filter fun x => pl.inc x ℓ).card = 1 ∨
      (σ.fixedPts.filter fun x => pl.inc x ℓ).card = p + 1 ∨
      (σ.fixedPts.filter fun x => pl.inc x ℓ).card = 2 * p + 1 := by
  have h := σ.card_fixed_on_line_modEq p hσ ℓ hℓ
  have hp2 := hp.out.two_le
  have hle : (σ.fixedPts.filter fun x => pl.inc x ℓ).card ≤ n + 1 := by
    rw [← pl.card_on_line ℓ]
    apply Finset.card_le_card
    intro x hx
    simp only [mem_filter, Collineation.fixedPts, mem_univ, true_and] at hx ⊢
    exact hx.2
  unfold Nat.ModEq at h
  have e : (n + 1) % p = 1 := by
    rw [show n + 1 = 2 * p + 1 by omega]; exact two_mul_add_one_mod hp2
  rw [e] at h
  exact mod_one_cases hp2 h.symm (by omega)

/-- A line through two fixed points carries at least `p + 1` fixed points. -/
lemma card_fon_ge (hn : n = 2 * p) {σ : Collineation pl} (hσ : σ.toP ^ p = 1) {m : L} {u v : P}
    (huv : u ≠ v) (hu : pl.inc u m) (hv : pl.inc v m) (hfu : σ.toP u = u) (hfv : σ.toP v = v) :
    p + 1 ≤ (σ.fixedPts.filter fun z => pl.inc z m).card := by
  have hm := σ.fixed_line_of_fixed_points hfu hfv huv hu hv
  have h2 : 2 ≤ (σ.fixedPts.filter fun z => pl.inc z m).card := by
    have hsub : ({u, v} : Finset P) ⊆ σ.fixedPts.filter fun z => pl.inc z m := by
      intro z hz
      simp only [mem_insert, mem_singleton] at hz
      simp only [mem_filter, Collineation.fixedPts, mem_univ, true_and]
      rcases hz with rfl | rfl
      · exact ⟨hfu, hu⟩
      · exact ⟨hfv, hv⟩
    have := Finset.card_le_card hsub
    rwa [Finset.card_pair huv] at this
  rcases card_fon_cases hn hσ hm with h | h | h <;> omega

/-- A line with two fixed points and a fixed point off it is fixed pointwise. (In the paper this
is the step that uses Bruck's bound on subplanes.) -/
theorem fixed_of_on_line (hp3 : 3 ≤ p) (hn : n = 2 * p) {σ : Collineation pl}
    (hσ : σ.toP ^ p = 1) {ℓ : L} {Y₁ Y₂ : P} (hY : Y₁ ≠ Y₂) (hY₁ : pl.inc Y₁ ℓ)
    (hY₂ : pl.inc Y₂ ℓ) (hf₁ : σ.toP Y₁ = Y₁) (hf₂ : σ.toP Y₂ = Y₂) {C : P}
    (hCℓ : ¬ pl.inc C ℓ) (hCf : σ.toP C = C) (x : P) (hx : pl.inc x ℓ) : σ.toP x = x := by
  by_contra hX
  have hℓ : σ.toL ℓ = ℓ := σ.fixed_line_of_fixed_points hf₁ hf₂ hY hY₁ hY₂
  -- three fixed points on `ℓ`
  have h3 : 2 < (σ.fixedPts.filter fun z => pl.inc z ℓ).card := by
    have := card_fon_ge hn hσ hY hY₁ hY₂ hf₁ hf₂
    omega
  obtain ⟨Z₁, hZ₁, Z₂, hZ₂, Z₃, hZ₃, h12, h13, h23⟩ := Finset.two_lt_card.mp h3
  simp only [mem_filter, Collineation.fixedPts, mem_univ, true_and] at hZ₁ hZ₂ hZ₃
  set U := σ.fixedPts.filter fun z => ¬ pl.inc z ℓ with hU
  -- upper bound: joining to `x` maps `U` injectively into the lines through `x` other than `ℓ`
  have hupper : U.card ≤ 2 * p := by
    have hj : ∀ z : P, ∃ m : L, pl.inc x m ∧ pl.inc z m := fun z => pl.exists_line x z
    choose J hJ using hj
    have hmaps : Set.MapsTo J U (pl.linesThrough x ℓ) := by
      intro z hz
      simp only [hU, coe_filter, Set.mem_ofPred_eq, mem_filter, Collineation.fixedPts,
        mem_univ, true_and] at hz
      simp only [ProjectivePlane.linesThrough, coe_filter, mem_univ, true_and,
        Set.mem_ofPred_eq]
      exact ⟨(hJ z).1, fun h => hz.2 (h ▸ (hJ z).2)⟩
    have hinj : Set.InjOn J U := by
      intro z hz z' hz' hzz
      simp only [hU, coe_filter, Set.mem_ofPred_eq, mem_filter, Collineation.fixedPts,
        mem_univ, true_and] at hz hz'
      by_contra hne
      have hm : σ.toL (J z) = J z :=
        σ.fixed_line_of_fixed_points hz.1 hz'.1 hne (hJ z).2 (hzz ▸ (hJ z').2)
      have hmℓ : J z ≠ ℓ := fun h => hz.2 (h ▸ (hJ z).2)
      exact hX (σ.fixed_point_of_fixed_lines hm hℓ hmℓ (hJ z).1 hx)
    have := Finset.card_le_card_of_injOn J hmaps hinj
    rw [pl.card_linesThrough hx] at this
    omega
  -- lower bound: the lines `C Zᵢ` carry `≥ p` fixed points off `ℓ` each, meeting only in `C`
  have hk : ∀ Z : P, ∃ k : L, pl.inc C k ∧ pl.inc Z k := fun Z => pl.exists_line C Z
  choose K hK using hk
  let T : P → Finset P := fun Z => (σ.fixedPts.filter fun z => pl.inc z (K Z)).erase Z
  have hKℓ : ∀ Z, K Z ≠ ℓ := fun Z h => hCℓ (h ▸ (hK Z).1)
  have hTcard : ∀ Z, pl.inc Z ℓ → σ.toP Z = Z → p ≤ (T Z).card := by
    intro Z hZℓ hZf
    have hCZ : C ≠ Z := fun h => hCℓ (h ▸ hZℓ)
    have := card_fon_ge hn hσ hCZ (hK Z).1 (hK Z).2 hCf hZf
    have hmem : Z ∈ σ.fixedPts.filter fun z => pl.inc z (K Z) := by
      simp only [mem_filter, Collineation.fixedPts, mem_univ, true_and]
      exact ⟨hZf, (hK Z).2⟩
    simp only [T]
    rw [Finset.card_erase_of_mem hmem]
    omega
  have hTsub : ∀ Z, pl.inc Z ℓ → T Z ⊆ U := by
    intro Z hZℓ z hz
    simp only [T, mem_erase, mem_filter, Collineation.fixedPts, mem_univ, true_and] at hz
    simp only [hU, mem_filter, Collineation.fixedPts, mem_univ, true_and]
    refine ⟨hz.2.1, fun hzℓ => hz.1 ?_⟩
    exact pl.pt_eq_of_inc_inc (hKℓ Z) hz.2.2 hzℓ (hK Z).2 hZℓ
  have hTint : ∀ Z Z', pl.inc Z ℓ → pl.inc Z' ℓ → Z ≠ Z' → ∀ z ∈ T Z, z ∈ T Z' → z = C := by
    intro Z Z' hZ hZ' hZZ' z hz hz'
    simp only [T, mem_erase, mem_filter, Collineation.fixedPts, mem_univ, true_and] at hz hz'
    by_contra hzC
    have hKK : K Z = K Z' := pl.eq_of_inc_inc hzC hz.2.2 (hK Z).1 hz'.2.2 (hK Z').1
    exact hZZ' (pl.pt_eq_of_inc_inc (hKℓ Z) (hK Z).2 hZ (hKK ▸ (hK Z').2) hZ')
  have hi12 : (T Z₁ ∩ T Z₂).card ≤ 1 := by
    apply Finset.card_le_one.mpr
    intro u hu v hv
    rw [mem_inter] at hu hv
    rw [hTint _ _ hZ₁.2 hZ₂.2 h12 u hu.1 hu.2, hTint _ _ hZ₁.2 hZ₂.2 h12 v hv.1 hv.2]
  have hi3 : ((T Z₁ ∪ T Z₂) ∩ T Z₃).card ≤ 1 := by
    apply Finset.card_le_one.mpr
    have hC : ∀ u ∈ (T Z₁ ∪ T Z₂) ∩ T Z₃, u = C := by
      intro u hu
      rw [mem_inter, mem_union] at hu
      rcases hu.1 with h | h
      · exact hTint _ _ hZ₁.2 hZ₃.2 h13 u h hu.2
      · exact hTint _ _ hZ₂.2 hZ₃.2 h23 u h hu.2
    intro u hu v hv
    rw [hC u hu, hC v hv]
  have hsub : T Z₁ ∪ T Z₂ ∪ T Z₃ ⊆ U :=
    Finset.union_subset (Finset.union_subset (hTsub _ hZ₁.2) (hTsub _ hZ₂.2)) (hTsub _ hZ₃.2)
  have hu1 := Finset.card_union_add_card_inter (T Z₁) (T Z₂)
  have hu2 := Finset.card_union_add_card_inter (T Z₁ ∪ T Z₂) (T Z₃)
  have hc1 := hTcard _ hZ₁.2 hZ₁.1
  have hc2 := hTcard _ hZ₂.2 hZ₂.1
  have hc3 := hTcard _ hZ₃.2 hZ₃.1
  have hlow := Finset.card_le_card hsub
  omega

/-- Three non-collinear fixed points force `σ` to fix every point. -/
theorem toP_eq_one_of_triangle (hp3 : 3 ≤ p) (hn : n = 2 * p) {σ : Collineation pl}
    (hσ : σ.toP ^ p = 1) {A B C : P} (hAB : A ≠ B) {ℓ : L} (hAℓ : pl.inc A ℓ)
    (hBℓ : pl.inc B ℓ) (hCℓ : ¬ pl.inc C ℓ) (hA : σ.toP A = A) (hB : σ.toP B = B)
    (hC : σ.toP C = C) : σ.toP = 1 := by
  have hℓall := fixed_of_on_line hp3 hn hσ hAB hAℓ hBℓ hA hB hCℓ hC
  have hAC : A ≠ C := fun h => hCℓ (h ▸ hAℓ)
  obtain ⟨k, ⟨hAk, hCk⟩, -⟩ := pl.line_through A C hAC
  have hBk : ¬ pl.inc B k := by
    intro hBk
    have : k = ℓ := pl.eq_of_inc_inc hAB hAk hBk hAℓ hBℓ
    exact hCℓ (this ▸ hCk)
  have hkall := fixed_of_on_line hp3 hn hσ hAC hAk hCk hA hC hBk hB
  refine Equiv.ext fun X => ?_
  show σ.toP X = X
  by_cases hXℓ : pl.inc X ℓ
  · exact hℓall X hXℓ
  by_cases hXk : pl.inc X k
  · exact hkall X hXk
  have hXB : X ≠ B := fun h => hXℓ (h ▸ hBℓ)
  obtain ⟨m, ⟨hXm, hBm⟩, -⟩ := pl.line_through X B hXB
  have hmk : m ≠ k := fun h => hXk (h ▸ hXm)
  obtain ⟨W, ⟨hWm, hWk⟩, -⟩ := pl.point_on m k hmk
  have hW : σ.toP W = W := hkall W hWk
  have hBW : B ≠ W := fun h => hBk (h ▸ hWk)
  have hAm : ¬ pl.inc A m := by
    intro hAm
    have : m = ℓ := pl.eq_of_inc_inc hAB hAm hBm hAℓ hBℓ
    exact hXℓ (this ▸ hXm)
  exact fixed_of_on_line hp3 hn hσ hBW hBm hWm hB hW hAm hA X hXm

/-- **Lemma 3.1** (first half). All fixed points of `σ` lie on one fixed line. -/
theorem exists_line_all_fixed (hp3 : 3 ≤ p) (hn : n = 2 * p) {σ : Collineation pl}
    (hσp : σ ^ p = 1) (hσ1 : σ ≠ 1) :
    ∃ L₀ : L, σ.toL L₀ = L₀ ∧ ∀ x, σ.toP x = x → pl.inc x L₀ := by
  have hσ : σ.toP ^ p = 1 := by rw [← Collineation.pow_toP, hσp]; rfl
  by_cases h : ∃ A B : P, A ≠ B ∧ σ.toP A = A ∧ σ.toP B = B
  · obtain ⟨A, B, hAB, hA, hB⟩ := h
    obtain ⟨L₀, ⟨hAL, hBL⟩, -⟩ := pl.line_through A B hAB
    refine ⟨L₀, σ.fixed_line_of_fixed_points hA hB hAB hAL hBL, fun C hC => ?_⟩
    by_contra hCL
    exact hσ1 (Collineation.eq_one_of_toP_eq_one (by omega)
      (toP_eq_one_of_triangle hp3 hn hσ hAB hAL hBL hCL hA hB hC))
  · push Not at h
    -- the number of fixed points is `≡ 1 (mod p)`, so there is one, and as many fixed lines
    have hmod := σ.card_fixedPts_modEq p hσ
    have hp2 := hp.out.two_le
    have hcardP : Fintype.card P % p = 1 := by
      rw [pl.card_points, hn, show (2 * p) ^ 2 + 2 * p + 1 = 1 + p * (4 * p + 2) by ring,
        Nat.add_mul_mod_self_left]
      exact Nat.mod_eq_of_lt (by omega)
    unfold Nat.ModEq at hmod
    rw [hcardP] at hmod
    have hpos : 0 < σ.fixedPts.card := by
      by_contra h0
      rw [show σ.fixedPts.card = 0 by omega, Nat.zero_mod] at hmod
      omega
    have hposL : 0 < σ.fixedLines.card := by
      rw [← σ.card_fixedPts_eq_card_fixedLines (by omega)]; exact hpos
    obtain ⟨L₀, hL₀⟩ := Finset.card_pos.mp hposL
    simp only [Collineation.fixedLines, mem_filter, mem_univ, true_and] at hL₀
    have hne : 0 < (σ.fixedPts.filter fun x => pl.inc x L₀).card := by
      rcases card_fon_cases hn hσ hL₀ with h' | h' | h' <;> omega
    obtain ⟨Q, hQ⟩ := Finset.card_pos.mp hne
    simp only [mem_filter, Collineation.fixedPts, mem_univ, true_and] at hQ
    refine ⟨L₀, hL₀, fun x hx => ?_⟩
    by_cases hxQ : x = Q
    · exact hxQ ▸ hQ.2
    · exact absurd hQ.1 (h x Q hxQ hx)

/-- **Lemma 3.1 / Theorem 1.3, first part.** A collineation `σ ≠ 1` with `σ ^ p = 1` of a
plane of order `2p` (`p ≥ 3` prime) has `1` or `p + 1` fixed points; the case `2p + 1` (an elation
of order `p`) is excluded by Corollary 1.2. -/
theorem card_fixedPts_cases (hp3 : 3 ≤ p) (hn : n = 2 * p) {σ : Collineation pl}
    (hσp : σ ^ p = 1) (hσ1 : σ ≠ 1) :
    σ.fixedPts.card = 1 ∨ σ.fixedPts.card = p + 1 := by
  have hσ : σ.toP ^ p = 1 := by rw [← Collineation.pow_toP, hσp]; rfl
  obtain ⟨L₀, hL₀, hall⟩ := exists_line_all_fixed hp3 hn hσp hσ1
  have hfeq : σ.fixedPts = σ.fixedPts.filter fun x => pl.inc x L₀ := by
    ext x
    simp only [mem_filter, Collineation.fixedPts, mem_univ, true_and]
    exact ⟨fun hx => ⟨hx, hall x hx⟩, fun hx => hx.1⟩
  rcases card_fon_cases hn hσ hL₀ with h | h | h
  · left; rw [hfeq]; exact h
  · right; rw [hfeq]; exact h
  exfalso
  -- `L₀` is fixed pointwise and its points are exactly the fixed points
  have hsub : (σ.fixedPts.filter fun x => pl.inc x L₀) ⊆ univ.filter fun x => pl.inc x L₀ := by
    intro x hx
    simp only [mem_filter, Collineation.fixedPts, mem_univ, true_and] at hx ⊢
    exact hx.2
  have hcardle : (univ.filter fun x => pl.inc x L₀).card ≤
      (σ.fixedPts.filter fun x => pl.inc x L₀).card := by
    rw [pl.card_on_line, h]; omega
  have heq := Finset.eq_of_subset_of_card_le hsub hcardle
  have hLfix : ∀ x, pl.inc x L₀ → σ.toP x = x := by
    intro x hx
    have : x ∈ univ.filter fun x => pl.inc x L₀ := by simpa using hx
    rw [← heq] at this
    simp only [mem_filter, Collineation.fixedPts, mem_univ, true_and] at this
    exact this.1
  -- `2p + 1` fixed lines; all but `L₀` pass through one point `c` of `L₀`
  have hfl : σ.fixedLines.card = 2 * p + 1 := by
    rw [← σ.card_fixedPts_eq_card_fixedLines (by omega), hfeq, h]
  have hL₀mem : L₀ ∈ σ.fixedLines := by simpa [Collineation.fixedLines] using hL₀
  have herase : (σ.fixedLines.erase L₀).card = 2 * p := by
    rw [Finset.card_erase_of_mem hL₀mem, hfl]; omega
  obtain ⟨m, hm⟩ := Finset.card_pos.mp (by omega : 0 < (σ.fixedLines.erase L₀).card)
  simp only [mem_erase, Collineation.fixedLines, mem_filter, mem_univ, true_and] at hm
  obtain ⟨c, ⟨hcm, hcL⟩, -⟩ := pl.point_on m L₀ hm.1
  have hthrough : σ.fixedLines.erase L₀ ⊆ pl.linesThrough c L₀ := by
    intro m' hm'
    simp only [mem_erase, Collineation.fixedLines, mem_filter, mem_univ, true_and] at hm'
    simp only [ProjectivePlane.linesThrough, mem_filter, mem_univ, true_and]
    refine ⟨?_, hm'.1⟩
    by_cases hmm : m' = m
    · exact hmm ▸ hcm
    obtain ⟨W, ⟨hWm', hWm⟩, -⟩ := pl.point_on m' m hmm
    have hWf : σ.toP W = W := σ.fixed_point_of_fixed_lines hm'.2 hm.2 hmm hWm' hWm
    have hWL : pl.inc W L₀ := hall W hWf
    have hWc : W = c := pl.pt_eq_of_inc_inc hm.1 hWm hWL hcm hcL
    exact hWc ▸ hWm'
  have hle2 : (pl.linesThrough c L₀).card ≤ (σ.fixedLines.erase L₀).card := by
    rw [pl.card_linesThrough hcL, herase]; omega
  have heq2 := Finset.eq_of_subset_of_card_le hthrough hle2
  have hσel : σ ∈ pl.elations c L₀ := by
    refine ⟨hLfix, fun g hcg => ?_⟩
    by_cases hg : g = L₀
    · rw [hg]; exact hL₀
    have : g ∈ pl.linesThrough c L₀ := by
      simp only [ProjectivePlane.linesThrough, mem_filter, mem_univ, true_and]
      exact ⟨hcg, hg⟩
    rw [← heq2] at this
    simp only [mem_erase, Collineation.fixedLines, mem_filter, mem_univ, true_and] at this
    exact this.2
  have hp2 : p ≠ 2 := by omega
  exact hσ1 (ProjectivePlane.elation_eq_one_of_pow_prime hp.out hp2 hn hcL hσel hσp)

/-- **Theorem 1.3, reduced to Hughes' condition.** If `σ` (with `σ ^ p = 1`, `σ ≠ 1`, `n = 2p`,
`p ≥ 3` prime) does not have exactly `p + 1` fixed points, then `σ` is a semi-elation: it fixes
exactly one point `c` and exactly one line `a`, and `c ∈ a`. -/
theorem semi_elation_of_card_ne (hp3 : 3 ≤ p) (hn : n = 2 * p) {σ : Collineation pl}
    (hσp : σ ^ p = 1) (hσ1 : σ ≠ 1) (hk : σ.fixedPts.card ≠ p + 1) :
    ∃ (c : P) (a : L), pl.inc c a ∧ σ.fixedPts = {c} ∧ σ.fixedLines = {a} := by
  have hσ : σ.toP ^ p = 1 := by rw [← Collineation.pow_toP, hσp]; rfl
  have h1 : σ.fixedPts.card = 1 := by
    rcases card_fixedPts_cases hp3 hn hσp hσ1 with h | h
    · exact h
    · exact absurd h hk
  have h1L : σ.fixedLines.card = 1 := by
    rw [← σ.card_fixedPts_eq_card_fixedLines (by omega), h1]
  obtain ⟨c, hc⟩ := Finset.card_eq_one.mp h1
  obtain ⟨a, ha⟩ := Finset.card_eq_one.mp h1L
  refine ⟨c, a, ?_, hc, ha⟩
  have haf : σ.toL a = a := by
    have : a ∈ σ.fixedLines := by rw [ha]; exact mem_singleton_self a
    simpa [Collineation.fixedLines] using this
  have hne : 0 < (σ.fixedPts.filter fun x => pl.inc x a).card := by
    rcases card_fon_cases hn hσ haf with h' | h' | h' <;> omega
  obtain ⟨Q, hQ⟩ := Finset.card_pos.mp hne
  rw [mem_filter, hc, mem_singleton] at hQ
  exact hQ.1 ▸ hQ.2

end fixed

end Order26
