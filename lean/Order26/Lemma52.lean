import Order26.Eq81

/-!
# Lemma 5.2 (2): the ten equations

Each equation is (4.1) (`orbit_eq'`), at `p0_i`, at a point of `W^c`, or dually on a line of
`Λ^c`, with the lines (points) grouped into the `N`-orbits `{L}, Π^k, Λ^k, T_j^d`
(`{P}, A^k, W^k, R_i^s`) and the numbers of `Eq81.lean`.
-/

open Finset
open scoped Classical

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

namespace Order26

/-- `e(c, d)` as a natural number. -/
def epsN (cyc : Bool) (c d : ZMod 3) : ℕ := if cyc = true ∧ d = c + 1 then 1 else 0

lemma epsN_cast (cyc : Bool) (c d : ZMod 3) : ((epsN cyc c d : ℕ) : ℤ) = S81.eps cyc c d := by
  unfold epsN S81.eps
  split_ifs <;> rfl

lemma epsN_le (cyc : Bool) (c d : ZMod 3) : epsN cyc c d ≤ 1 := by
  unfold epsN; split_ifs <;> omega

lemma epsN_self (cyc : Bool) (c : ZMod 3) : epsN cyc c c = 0 := by
  unfold epsN
  rw [if_neg]
  rintro ⟨-, h⟩
  have : (0 : ZMod 3) = 1 := by linear_combination h
  exact absurd this (by decide)

variable {P L : Type*} [Fintype P] [Fintype L] {pl : ProjectivePlane P L 26}

open Collineation

namespace E81

variable {S : Subgroup (Collineation pl)} {z : Collineation pl} {c : P} {a : L}
  (E : E81 S z c a)

/-! ### Kinds of lines and points -/

lemma regL_nc {m : L} {j : Fin 8} (hm : m ∈ orbL S (E.ℓ j)) : ¬ pl.inc c m := by
  obtain ⟨h, hh, rfl⟩ := mem_orbL.1 hm
  have := (NData.regL_mem E.hF E.hl hh j).1
  simp only [offPL', mem_filter, mem_univ, true_and] at this
  exact this.2

lemma regL_nlam {m : L} {j : Fin 8} (hm : m ∈ orbL S (E.ℓ j)) : m ∉ Lambda pl S c a := by
  obtain ⟨h, hh, rfl⟩ := mem_orbL.1 hm
  exact (NData.regL_mem E.hF E.hl hh j).2

lemma orbL_iff {m : L} {j : Fin 8} (hm : m ∈ orbL S (E.ℓ j)) (j' : Fin 8) :
    m ∈ orbL S (E.ℓ j') ↔ j' = j := by
  obtain ⟨h, hh, rfl⟩ := mem_orbL.1 hm
  obtain ⟨h1, h2⟩ := NData.regL_mem E.hF E.hl hh j
  obtain ⟨j0, -, hu⟩ := E.hl.cover _ h1 h2
  exact ⟨fun h' => (hu j' h').trans (hu j hm).symm, fun e => e ▸ hm⟩

lemma orbP_iff {q : P} {i : Fin 8} (hq : q ∈ orbP S (E.p i)) (i' : Fin 8) :
    q ∈ orbP S (E.p i') ↔ i' = i := by
  obtain ⟨j0, -, hu⟩ := E.hp.cover q (orbP_sub_reg E.hF E.hp i hq)
  exact ⟨fun h' => (hu i' h').trans (hu i hq).symm, fun e => e ▸ hq⟩

lemma reg_na {q : P} {i : Fin 8} (hq : q ∈ orbP S (E.p i)) : ¬ pl.inc q a :=
  (reg_facts E.hF E.hp i hq).2.1

lemma reg_nom {q : P} {i : Fin 8} (hq : q ∈ orbP S (E.p i)) : q ∉ Omega pl S c a :=
  (reg_facts E.hF E.hp i hq).2.2

/-- The class of a line among `{L}, Π^k, Λ^k, T_j^d`. -/
noncomputable def lcl (m : L) : Unit ⊕ (ZMod 3 ⊕ (ZMod 3 ⊕ (Fin 8 × ZMod 3))) :=
  match ltype pl S c a E.ℓ m with
  | .inl t => if t = 0 then .inl () else if t = 1 then .inr (.inl (E.Y.cL m))
      else .inr (.inr (.inl (E.Y.cL m)))
  | .inr j => .inr (.inr (.inr (j, E.Y.cL m)))

lemma lcl_a : E.lcl a = .inl () := by
  unfold lcl; rw [(ltype_spec E.hF E.hl a).1.2 rfl]; rfl

lemma lcl_P {m : L} (hcm : pl.inc c m) : E.lcl m = .inr (.inl (E.Y.cL m)) := by
  unfold lcl; rw [(ltype_spec E.hF E.hl m).2.1.2 hcm]; rfl

lemma lcl_L {m : L} (hm : m ∈ Lambda pl S c a) : E.lcl m = .inr (.inr (.inl (E.Y.cL m))) := by
  unfold lcl; rw [(ltype_spec E.hF E.hl m).2.2.1.2 hm]; rfl

lemma lcl_T {m : L} {j : Fin 8} (hm : m ∈ orbL S (E.ℓ j)) :
    E.lcl m = .inr (.inr (.inr (j, E.Y.cL m))) := by
  unfold lcl; rw [((ltype_spec E.hF E.hl m).2.2.2 j).2 hm]

/-- The class of a point among `{P}, A^k, W^k, R_i^s`. -/
noncomputable def pcl (q : P) : Unit ⊕ (ZMod 3 ⊕ (ZMod 3 ⊕ (Fin 8 × ZMod 3))) :=
  match ptype pl S c a E.p q with
  | .inl t => if t = 0 then .inl () else if t = 1 then .inr (.inl (E.Y.cP q))
      else .inr (.inr (.inl (E.Y.cP q)))
  | .inr i => .inr (.inr (.inr (i, E.Y.cP q)))

lemma pcl_c : E.pcl c = .inl () := by
  unfold pcl; rw [(ptype_spec E.hF E.hp c).1.2 rfl]; rfl

lemma pcl_A {q : P} (hq : pl.inc q a) : E.pcl q = .inr (.inl (E.Y.cP q)) := by
  unfold pcl; rw [(ptype_spec E.hF E.hp q).2.1.2 hq]; rfl

lemma pcl_W {q : P} (hq : q ∈ Omega pl S c a) : E.pcl q = .inr (.inr (.inl (E.Y.cP q))) := by
  unfold pcl; rw [(ptype_spec E.hF E.hp q).2.2.1.2 hq]; rfl

lemma pcl_R {q : P} {i : Fin 8} (hq : q ∈ orbP S (E.p i)) :
    E.pcl q = .inr (.inr (.inr (i, E.Y.cP q))) := by
  unfold pcl; rw [((ptype_spec E.hF E.hp q).2.2.2 i).2 hq]

/-! ### The orbit equation grouped by `N`-orbits -/

/-- (4.1) at a point `q`, for a point set `O'` whose intersection numbers depend only on the
`N`-orbit of the line. -/
theorem orb_at (O' : Finset P) (vL : ℕ) (vP vΛ : ZMod 3 → ℕ) (vT : Fin 8 → ZMod 3 → ℕ)
    (hL : (O'.filter fun q => pl.inc q a).card = vL)
    (hP : ∀ m, pl.inc c m → (O'.filter fun q => pl.inc q m).card = vP (E.Y.cL m))
    (hΛ : ∀ m ∈ Lambda pl S c a, (O'.filter fun q => pl.inc q m).card = vΛ (E.Y.cL m))
    (hT : ∀ j, ∀ m ∈ orbL S (E.ℓ j), (O'.filter fun q => pl.inc q m).card = vT j (E.Y.cL m))
    (q : P) :
    (if pl.inc q a then 1 else 0) * vL +
      (∑ k, ((E.PP k).filter fun m => pl.inc q m).card * vP k +
      (∑ k, ((E.LL k).filter fun m => pl.inc q m).card * vΛ k +
      ∑ j, ∑ d, ((E.TT j d).filter fun m => pl.inc q m).card * vT j d)) =
      O'.card + if q ∈ O' then 26 else 0 := by
  have h := orbit_eq' pl E.lcl
    (Sum.elim (fun _ => vL) (Sum.elim vP (Sum.elim vΛ (fun x => vT x.1 x.2)))) O' (fun m => by
      rcases line_cases E.hF E.hl m with ⟨hma, -⟩ | ⟨hcm, -⟩ | ⟨hm, -⟩ | ⟨j, hj, -⟩
      · rw [hma, E.lcl_a]; exact hL
      · rw [E.lcl_P hcm]; exact hP m hcm
      · rw [E.lcl_L hm]; exact hΛ m hm
      · rw [E.lcl_T hj]; exact hT j m hj) q
  rw [Fintype.sum_sum_type, Fintype.sum_sum_type, Fintype.sum_sum_type, Fintype.sum_unique,
    Fintype.sum_prod_type] at h
  simp only [Sum.elim_inl, Sum.elim_inr] at h
  rw [← h]
  have cL : (univ.filter fun m => pl.inc q m ∧ E.lcl m = .inl default).card =
      if pl.inc q a then 1 else 0 := by
    have e : (univ.filter fun m => pl.inc q m ∧ E.lcl m = .inl default) =
        if pl.inc q a then {a} else ∅ := by
      ext m
      simp only [mem_filter, mem_univ, true_and]
      rcases line_cases E.hF E.hl m with ⟨hma, -⟩ | ⟨hcm, -⟩ | ⟨hm, -⟩ | ⟨j, hj, -⟩
      · rw [hma, E.lcl_a]; split_ifs with h' <;> simp [h']
      · rw [E.lcl_P hcm]
        have : m ≠ a := E.Y.ne_a hcm
        split_ifs <;> simp [this]
      · rw [E.lcl_L hm]
        have : m ≠ a := (lambda_sub hm).1
        split_ifs <;> simp [this]
      · rw [E.lcl_T hj]
        have : m ≠ a := E.regL_ne hj
        split_ifs <;> simp [this]
    rw [e]
    split_ifs <;> simp
  have cP : ∀ k, (univ.filter fun m => pl.inc q m ∧ E.lcl m = .inr (.inl k)).card =
      ((E.PP k).filter fun m => pl.inc q m).card := fun k => by
    congr 1
    ext m
    simp only [PP, mem_filter, mem_univ, true_and]
    rcases line_cases E.hF E.hl m with ⟨hma, -⟩ | ⟨hcm, -⟩ | ⟨hm, -⟩ | ⟨j, hj, -⟩
    · rw [hma, E.lcl_a]; simp [E.hF.nonInc]
    · rw [E.lcl_P hcm]; simp [hcm, and_comm]
    · rw [E.lcl_L hm]; simp [(lambda_sub hm).2]
    · rw [E.lcl_T hj]; simp [E.regL_nc hj]
  have cΛ : ∀ k, (univ.filter fun m => pl.inc q m ∧ E.lcl m = .inr (.inr (.inl k))).card =
      ((E.LL k).filter fun m => pl.inc q m).card := fun k => by
    congr 1
    ext m
    simp only [LL, mem_filter, mem_univ, true_and]
    rcases line_cases E.hF E.hl m with ⟨hma, -⟩ | ⟨hcm, -⟩ | ⟨hm, -⟩ | ⟨j, hj, -⟩
    · have hn : a ∉ Lambda pl S c a := fun h => (lambda_sub h).1 rfl
      rw [hma, E.lcl_a]; simp [hn]
    · have hn : m ∉ Lambda pl S c a := fun h => (lambda_sub h).2 hcm
      rw [E.lcl_P hcm]; simp [hn]
    · rw [E.lcl_L hm]; simp [hm, and_comm]
    · rw [E.lcl_T hj]; simp [E.regL_nlam hj]
  have cT : ∀ j d, (univ.filter fun m => pl.inc q m ∧
      E.lcl m = .inr (.inr (.inr (j, d)))).card = ((E.TT j d).filter fun m => pl.inc q m).card :=
    fun j d => by
    congr 1
    ext m
    simp only [TT, mem_filter, mem_univ, true_and]
    rcases line_cases E.hF E.hl m with ⟨hma, -⟩ | ⟨hcm, -⟩ | ⟨hm, -⟩ | ⟨j', hj, -⟩
    · have hn : a ∉ orbL S (E.ℓ j) := fun h => E.regL_ne h rfl
      rw [hma, E.lcl_a]; simp [hn]
    · have hn : m ∉ orbL S (E.ℓ j) := fun h => E.regL_nc h hcm
      rw [E.lcl_P hcm]; simp [hn]
    · have hn : m ∉ orbL S (E.ℓ j) := fun h => E.regL_nlam h hm
      rw [E.lcl_L hm]; simp [hn]
    · rw [E.lcl_T hj, E.orbL_iff hj j]
      simp only [Sum.inr.injEq, Prod.mk.injEq]
      constructor
      · rintro ⟨h1, rfl, h2⟩; exact ⟨⟨rfl, h2⟩, h1⟩
      · rintro ⟨⟨rfl, h2⟩, h1⟩; exact ⟨h1, rfl, h2⟩
  rw [cL]
  simp only [cP, cΛ, cT]

/-- Dually, (4.1) on a line `f`, for a line set `O` whose numbers through a point depend only on
the `N`-orbit of the point. -/
theorem orb_on (O : Finset L) (wP : ℕ) (wA wW : ZMod 3 → ℕ) (wR : Fin 8 → ZMod 3 → ℕ)
    (hc : (O.filter fun m => pl.inc c m).card = wP)
    (hA : ∀ q, pl.inc q a → (O.filter fun m => pl.inc q m).card = wA (E.Y.cP q))
    (hW : ∀ q ∈ Omega pl S c a, (O.filter fun m => pl.inc q m).card = wW (E.Y.cP q))
    (hR : ∀ i, ∀ q ∈ orbP S (E.p i), (O.filter fun m => pl.inc q m).card = wR i (E.Y.cP q))
    (f : L) :
    (if pl.inc c f then 1 else 0) * wP +
      (∑ k, ((E.AA k).filter fun q => pl.inc q f).card * wA k +
      (∑ k, ((E.WW k).filter fun q => pl.inc q f).card * wW k +
      ∑ i, ∑ s, ((E.RR i s).filter fun q => pl.inc q f).card * wR i s)) =
      O.card + if f ∈ O then 26 else 0 := by
  have h := orbit_eq' pl.dual E.pcl
    (Sum.elim (fun _ => wP) (Sum.elim wA (Sum.elim wW (fun x => wR x.1 x.2)))) O (fun q => by
      simp only [dual_inc]
      rcases point_cases E.hF E.hp q with ⟨hqc, -⟩ | ⟨hqa, -⟩ | ⟨hq, -⟩ | ⟨i, hi, -⟩
      · rw [hqc, E.pcl_c]; exact hc
      · rw [E.pcl_A hqa]; exact hA q hqa
      · rw [E.pcl_W hq]; exact hW q hq
      · rw [E.pcl_R hi]; exact hR i q hi) f
  rw [Fintype.sum_sum_type, Fintype.sum_sum_type, Fintype.sum_sum_type, Fintype.sum_unique,
    Fintype.sum_prod_type] at h
  simp only [Sum.elim_inl, Sum.elim_inr] at h
  rw [← h]
  have cc : (univ.filter fun q => pl.dual.inc f q ∧ E.pcl q = .inl default).card =
      if pl.inc c f then 1 else 0 := by
    have e : (univ.filter fun q => pl.dual.inc f q ∧ E.pcl q = .inl default) =
        if pl.inc c f then {c} else ∅ := by
      ext q
      simp only [mem_filter, mem_univ, true_and]
      simp only [dual_inc]
      rcases point_cases E.hF E.hp q with ⟨hqc, -⟩ | ⟨hqa, -⟩ | ⟨hq, -⟩ | ⟨i, hi, -⟩
      · rw [hqc, E.pcl_c]; split_ifs with h' <;> simp [h']
      · rw [E.pcl_A hqa]
        have : q ≠ c := fun e => E.hF.nonInc (e ▸ hqa)
        split_ifs <;> simp [this]
      · rw [E.pcl_W hq]
        have : q ≠ c := (omega_sub hq).1
        split_ifs <;> simp [this]
      · rw [E.pcl_R hi]
        have : q ≠ c := E.reg_ne hi
        split_ifs <;> simp [this]
    rw [e]
    split_ifs <;> simp
  have cA : ∀ k, (univ.filter fun q => pl.dual.inc f q ∧ E.pcl q = .inr (.inl k)).card =
      ((E.AA k).filter fun q => pl.inc q f).card := fun k => by
    congr 1
    ext q
    simp only [AA, mem_filter, mem_univ, true_and]
    simp only [dual_inc]
    rcases point_cases E.hF E.hp q with ⟨hqc, -⟩ | ⟨hqa, -⟩ | ⟨hq, -⟩ | ⟨i, hi, -⟩
    · rw [hqc, E.pcl_c]; simp [E.hF.nonInc]
    · rw [E.pcl_A hqa, E.Y.cP_on hqa]; simp [hqa, and_comm]
    · rw [E.pcl_W hq]; simp [(omega_sub hq).2]
    · rw [E.pcl_R hi]; simp [E.reg_na hi]
  have cW : ∀ k, (univ.filter fun q => pl.dual.inc f q ∧ E.pcl q = .inr (.inr (.inl k))).card =
      ((E.WW k).filter fun q => pl.inc q f).card := fun k => by
    congr 1
    ext q
    simp only [WW, mem_filter, mem_univ, true_and]
    simp only [dual_inc]
    rcases point_cases E.hF E.hp q with ⟨hqc, -⟩ | ⟨hqa, -⟩ | ⟨hq, -⟩ | ⟨i, hi, -⟩
    · have hn : c ∉ Omega pl S c a := fun h => (omega_sub h).1 rfl
      rw [hqc, E.pcl_c]; simp [hn]
    · have hn : q ∉ Omega pl S c a := fun h => (omega_sub h).2 hqa
      rw [E.pcl_A hqa]; simp [hn]
    · rw [E.pcl_W hq]; simp [hq, and_comm]
    · rw [E.pcl_R hi]; simp [E.reg_nom hi]
  have cR : ∀ i s, (univ.filter fun q => pl.dual.inc f q ∧
      E.pcl q = .inr (.inr (.inr (i, s)))).card = ((E.RR i s).filter fun q => pl.inc q f).card :=
    fun i s => by
    congr 1
    ext q
    simp only [RR, mem_filter, mem_univ, true_and]
    simp only [dual_inc]
    rcases point_cases E.hF E.hp q with ⟨hqc, -⟩ | ⟨hqa, -⟩ | ⟨hq, -⟩ | ⟨i', hi, -⟩
    · have hn : c ∉ orbP S (E.p i) := fun h => E.reg_ne h rfl
      rw [hqc, E.pcl_c]; simp [hn]
    · have hn : q ∉ orbP S (E.p i) := fun h => E.reg_na h hqa
      rw [E.pcl_A hqa]; simp [hn]
    · have hn : q ∉ orbP S (E.p i) := fun h => E.reg_nom h hq
      rw [E.pcl_W hq]; simp [hn]
    · rw [E.pcl_R hi, E.orbP_iff hi i]
      simp only [Sum.inr.injEq, Prod.mk.injEq]
      constructor
      · rintro ⟨h1, rfl, h2⟩; exact ⟨⟨rfl, h2⟩, h1⟩
      · rintro ⟨⟨rfl, h2⟩, h1⟩; exact ⟨h1, rfl, h2⟩
  rw [cc]
  simp only [cA, cW, cR]

end E81

end Order26
