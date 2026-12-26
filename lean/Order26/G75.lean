import Mathlib

/-!
# Section 6: the finite problem for groups of order 75 (type A7)

This file contains no geometry. It defines the finite *joint problem* of Section 6 of the paper
(the row side (6.1) and the column side (6.2) of the fixed-row group-ring condition, with the cell
sizes given by an orbit matrix `𝒜`), and proves that its solvability does not depend on the choice
of the fixed-point-free automorphism `α` of order `3` of `E = ℤ₅²` (a case of Lemma 6.3 (ii)):
every such `α` is conjugate to `alpha0 (x, y) = (y, -x - y)`, the one used by the programs.

Indexing (Lemma 6.1, type A7). The `25` general point orbits are `Gen = Fin 7 ⊕ (Fin 6 × ZMod 3)`:
`inl u` are the `7` orbits fixed by `ρ`, `inr (g, k)` the six `3`-cycles, `ρ` acting by `rot`.
The same for the `25` general line orbits. The row cycles and column cycles are
`Option (Fin 6)`: `some g` is the cycle of general orbits `inr (g, ·)`, `none` the cycle of the
three side orbits (for rows) or of the three pencils (for columns).
-/

open Finset

namespace Order26.G75

/-- `E = ℤ₅²`, written additively. -/
abbrev E5 := ZMod 5 × ZMod 5

/-- The general point (or line) orbits. -/
abbrev Gen := Fin 7 ⊕ (Fin 6 × ZMod 3)

/-- The action of `ρ` on the general orbits: `7` fixed orbits and six `3`-cycles. -/
def rot : Gen → Gen
  | .inl u => .inl u
  | .inr (g, k) => .inr (g, k + 1)

/-- The coefficient of `e` in `K K'^{(-1)}`: the number of `(f, f') ∈ K × K'` with `f - f' = e`. -/
def dc (K K' : Finset E5) (e : E5) : ℕ :=
  ((K ×ˢ K').filter fun p => p.1 - p.2 = e).card

/-- The coefficient of `e` in `Tr_α (K K'^{(-1)}) = Y + α(Y) + α²(Y)`, `Y = K K'^{(-1)}`. -/
def trc (α : E5 →+ E5) (K K' : Finset E5) (e : E5) : ℕ :=
  ((K ×ˢ K').filter fun p => p.1 - p.2 = e).card +
    ((K ×ˢ K').filter fun p => α (p.1 - p.2) = e).card +
    ((K ×ˢ K').filter fun p => α (α (p.1 - p.2)) = e).card

/-- `α` is a fixed-point-free automorphism of order `3` of `E` (`α³ = 1`, only `0` fixed). -/
def IsFpf3 (α : E5 →+ E5) : Prop :=
  (∀ x, α (α (α x)) = x) ∧ ∀ x, α x = x → x = 0

/-- The automorphism used by the programs (`gen_zx.py`, `vjoint.py`): `(x, y) ↦ (y, -x - y)`. -/
def alpha0 : E5 →+ E5 where
  toFun x := (x.2, -x.1 - x.2)
  map_zero' := by simp
  map_add' x y := by ext <;> simp <;> ring

/-- The conditions on the `25 × 25` orbit matrix `𝒜` of `E` on the general orbits (Section 6.3):
row and column sums `24`, `𝒜𝒜ᵀ = 𝒜ᵀ𝒜 = 26 I + 22 J`, invariance under `ρ`, and the fixed
`7 × 7` block congruent mod `3` to an incidence matrix of the Fano plane (a `0/1` matrix `M` with
`M Mᵀ = 2 I + J`). -/
def MatrixConds (A : Gen → Gen → ℕ) : Prop :=
  (∀ u, ∑ v, A u v = 24) ∧ (∀ v, ∑ u, A u v = 24) ∧
  (∀ u u', ∑ v, A u v * A u' v = if u = u' then 48 else 22) ∧
  (∀ v v', ∑ u, A u v * A u v' = if v = v' then 48 else 22) ∧
  (∀ u v, A (rot u) (rot v) = A u v) ∧
  ∃ M : Fin 7 → Fin 7 → ℕ, (∀ i j, M i j ≤ 1) ∧
    (∀ i i', ∑ j, M i j * M i' j = if i = i' then 3 else 1) ∧
    ∀ i j, A (.inl i) (.inl j) % 3 = M i j

/-- The data of the joint problem: the matrix `𝒜`, the fixed block `F u v` (fixed row `u`, fixed
column `v`), the row-side cells `Kc u g` (fixed row `u`, representative column of the column cycle
`g`) and the column-side cells `Kr t f` (representative row of the row cycle `t`, fixed column
`f`). -/
structure Data where
  A : Gen → Gen → ℕ
  F : Fin 7 → Fin 7 → Finset E5
  Kc : Fin 7 → Option (Fin 6) → Finset E5
  Kr : Option (Fin 6) → Fin 7 → Finset E5

/-- The size of a row-side cell: `𝒜` at the representative column, `1` for the pencils. -/
def sizeC (A : Gen → Gen → ℕ) (u : Fin 7) : Option (Fin 6) → ℕ
  | none => 1
  | some g => A (.inl u) (.inr (g, 0))

/-- The size of a column-side cell: `𝒜` at the representative row, `1` for the sides. -/
def sizeR (A : Gen → Gen → ℕ) (f : Fin 7) : Option (Fin 6) → ℕ
  | none => 1
  | some t => A (.inr (t, 0)) (.inl f)

/-- **The joint problem** of Section 6 for the automorphism `α`: the matrix conditions, the cell
sizes, `α`-invariance of the fixed cells, the row side (6.1) and the column side (6.2):
`D(u, u') = 26 δ + E` coefficientwise. -/
def Joint (α : E5 →+ E5) (x : Data) : Prop :=
  MatrixConds x.A ∧
  (∀ u v, (x.F u v).card = x.A (.inl u) (.inl v)) ∧
  (∀ u g, (x.Kc u g).card = sizeC x.A u g) ∧
  (∀ t f, (x.Kr t f).card = sizeR x.A f t) ∧
  (∀ u v, ∀ z ∈ x.F u v, α z ∈ x.F u v) ∧
  (∀ u u' e, ∑ v, dc (x.F u v) (x.F u' v) e + ∑ g, trc α (x.Kc u g) (x.Kc u' g) e =
      (if u = u' ∧ e = 0 then 26 else 0) + 1) ∧
  (∀ f f' e, ∑ u, dc (x.F u f) (x.F u f') e + ∑ t, trc α (x.Kr t f) (x.Kr t f') e =
      (if f = f' ∧ e = 0 then 26 else 0) + 1)

/-! ## Transport along an automorphism of `E` (Lemma 6.3 (ii)) -/

section transport

variable (φ : E5 ≃+ E5)

lemma card_filter_map (K K' : Finset E5) (Q : E5 → Prop) [DecidablePred Q] :
    (((K.map φ.toEquiv.toEmbedding) ×ˢ (K'.map φ.toEquiv.toEmbedding)).filter
        fun p => Q (p.1 - p.2)).card =
      ((K ×ˢ K').filter fun p => Q (φ (p.1 - p.2))).card := by
  symm
  refine Finset.card_nbij' (fun p => (φ p.1, φ p.2)) (fun p => (φ.symm p.1, φ.symm p.2))
    ?_ ?_ ?_ ?_
  · intro p hp
    simp only [coe_filter, Set.mem_setOf_eq, mem_product, mem_map_equiv] at hp ⊢
    refine ⟨⟨?_, ?_⟩, ?_⟩
    · simpa using hp.1.1
    · simpa using hp.1.2
    · rw [← map_sub]; exact hp.2
  · intro p hp
    simp only [coe_filter, Set.mem_setOf_eq, mem_product, mem_map_equiv] at hp ⊢
    refine ⟨⟨?_, ?_⟩, ?_⟩
    · simpa using hp.1.1
    · simpa using hp.1.2
    · rw [map_sub, AddEquiv.apply_symm_apply, AddEquiv.apply_symm_apply]; exact hp.2
  · intro p _; simp
  · intro p _; simp

lemma dc_map (K K' : Finset E5) (e : E5) :
    dc (K.map φ.toEquiv.toEmbedding) (K'.map φ.toEquiv.toEmbedding) e = dc K K' (φ.symm e) := by
  unfold dc
  have h := card_filter_map φ K K' (fun y => y = e)
  beta_reduce at h
  rw [h]
  congr 1
  apply Finset.filter_congr
  intro p _
  constructor
  · intro h; rw [← h]; simp
  · intro h; rw [h]; simp

/-- If `α₀ ∘ φ = φ ∘ α`, transporting the cells by `φ` maps `Tr_α` to `Tr_{α₀}`. -/
lemma trc_map (α α₀ : E5 →+ E5) (hφ : ∀ y, α₀ (φ y) = φ (α y)) (K K' : Finset E5) (e : E5) :
    trc α₀ (K.map φ.toEquiv.toEmbedding) (K'.map φ.toEquiv.toEmbedding) e =
      trc α K K' (φ.symm e) := by
  unfold trc
  have h1 := card_filter_map φ K K' (fun y => y = e)
  have h2 := card_filter_map φ K K' (fun y => α₀ y = e)
  have h3 := card_filter_map φ K K' (fun y => α₀ (α₀ y) = e)
  beta_reduce at h1 h2 h3
  rw [h1, h2, h3]
  have fe : ∀ y : E5, φ y = e ↔ y = φ.symm e := fun y =>
    ⟨fun h => by rw [← h]; simp, fun h => by rw [h]; simp⟩
  have e1 : ((K ×ˢ K').filter fun p => φ (p.1 - p.2) = e) =
      (K ×ˢ K').filter fun p => p.1 - p.2 = φ.symm e :=
    Finset.filter_congr fun p _ => fe _
  have e2 : ((K ×ˢ K').filter fun p => α₀ (φ (p.1 - p.2)) = e) =
      (K ×ˢ K').filter fun p => α (p.1 - p.2) = φ.symm e :=
    Finset.filter_congr fun p _ => by rw [hφ]; exact fe _
  have e3 : ((K ×ˢ K').filter fun p => α₀ (α₀ (φ (p.1 - p.2))) = e) =
      (K ×ˢ K').filter fun p => α (α (p.1 - p.2)) = φ.symm e :=
    Finset.filter_congr fun p _ => by rw [hφ, hφ]; exact fe _
  rw [e1, e2, e3]

/-- Transport of the data along `φ`. -/
def Data.map (x : Data) : Data where
  A := x.A
  F u v := (x.F u v).map φ.toEquiv.toEmbedding
  Kc u g := (x.Kc u g).map φ.toEquiv.toEmbedding
  Kr t f := (x.Kr t f).map φ.toEquiv.toEmbedding

/-- **Lemma 6.3 (ii), transport form.** If `α₀ ∘ φ = φ ∘ α`, a solution of the joint problem for
`α` is mapped by `φ` to a solution for `α₀`. -/
theorem joint_map (α α₀ : E5 →+ E5) (hφ : ∀ y, α₀ (φ y) = φ (α y)) (x : Data) (h : Joint α x) :
    Joint α₀ (x.map φ) := by
  obtain ⟨hA, hF, hKc, hKr, hinv, hrow, hcol⟩ := h
  have hz : ∀ e, φ.symm e = 0 ↔ e = 0 := fun e => by
    constructor
    · intro h; rw [← φ.apply_symm_apply e, h, map_zero]
    · intro h; rw [h, map_zero]
  refine ⟨hA, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro u v; simp [Data.map, hF]
  · intro u g; simp [Data.map, hKc]
  · intro t f; simp [Data.map, hKr]
  · intro u v z hz'
    simp only [Data.map, mem_map_equiv] at hz' ⊢
    have h1 := hinv u v _ hz'
    have : φ.toEquiv.symm (α₀ z) = α (φ.toEquiv.symm z) := by
      apply φ.injective
      change φ (φ.symm (α₀ z)) = φ (α (φ.symm z))
      rw [φ.apply_symm_apply, ← hφ, φ.apply_symm_apply]
    rw [this]; exact h1
  · intro u u' e
    simp only [Data.map, dc_map, trc_map φ α α₀ hφ]
    rw [hrow u u' (φ.symm e)]
    simp [hz]
  · intro f f' e
    simp only [Data.map, dc_map, trc_map φ α α₀ hφ]
    rw [hcol f f' (φ.symm e)]
    simp [hz]

end transport

/-! ## Every fixed-point-free automorphism of order `3` is conjugate to `alpha0` -/

section conj

instance : Fact (Nat.Prime 5) := ⟨by norm_num⟩

lemma map_zsmul5 (α : E5 →+ E5) (r : ZMod 5) (x : E5) : α (r • x) = r • α x :=
  ZMod.map_smul α r x

lemma cube_eq_one (l : ZMod 5) (h : l ^ 3 = 1) : l = 1 := by
  revert l; decide

/-- For `p ≠ 0`, the map `(a, b) ↦ a p - b α(p)` intertwines `alpha0` and `α`. -/
def gam (α : E5 →+ E5) (p : E5) : E5 →+ E5 where
  toFun x := x.1 • p - x.2 • α p
  map_zero' := by simp
  map_add' x y := by
    simp only [Prod.fst_add, Prod.snd_add, add_smul]
    abel

lemma gam_comm (α : E5 →+ E5) (hα : IsFpf3 α) (p : E5) (x : E5) :
    gam α p (alpha0 x) = α (gam α p x) := by
  have hs : p + α p + α (α p) = 0 := by
    apply hα.2
    simp only [map_add, hα.1]
    abel
  simp only [gam, alpha0, AddMonoidHom.coe_mk, ZeroHom.coe_mk, map_sub, map_zsmul5]
  have : α (α p) = -p - α p := by
    rw [← sub_eq_zero]; rw [← hs]; abel
  rw [this]
  simp only [sub_smul, neg_smul, smul_sub, smul_neg]
  abel

lemma gam_injective (α : E5 →+ E5) (hα : IsFpf3 α) :
    Function.Injective (gam α ((1 : ZMod 5), (0 : ZMod 5))) := by
  set p : E5 := ((1 : ZMod 5), (0 : ZMod 5))
  have hp : ∀ r : ZMod 5, r • p = 0 → r = 0 := by
    intro r h
    have := congrArg Prod.fst h
    simpa [p] using this
  rw [← AddMonoidHom.ker_eq_bot_iff, eq_bot_iff]
  intro x hx
  rw [AddMonoidHom.mem_ker] at hx
  simp only [gam, AddMonoidHom.coe_mk, ZeroHom.coe_mk, sub_eq_zero] at hx
  -- hx : x.1 • p = x.2 • α p
  by_cases h2 : x.2 = 0
  · rw [h2, zero_smul] at hx
    have h1 := hp _ hx
    rw [AddSubgroup.mem_bot]
    exact Prod.ext h1 h2
  · exfalso
    set l : ZMod 5 := x.1 * x.2⁻¹
    have hαp : α p = l • p := by
      have : x.2⁻¹ • (x.1 • p) = x.2⁻¹ • (x.2 • α p) := by rw [hx]
      rw [smul_smul, smul_smul, inv_mul_cancel₀ h2, one_smul] at this
      rw [← this, mul_comm]
    have h3 : α (α (α p)) = (l ^ 3) • p := by
      simp only [hαp, map_zsmul5, smul_smul]; congr 1; ring
    rw [hα.1] at h3
    have hl3 : l ^ 3 = 1 := by
      have : (l ^ 3 - 1) • p = 0 := by rw [sub_smul, ← h3, one_smul, sub_self]
      exact sub_eq_zero.1 (hp _ this)
    have hl := cube_eq_one l hl3
    rw [hl, one_smul] at hαp
    have := hα.2 p hαp
    simp [p] at this

/-- **Every fixed-point-free automorphism `α` of order `3` of `ℤ₅²` is conjugate to `alpha0`:**
there is an automorphism `φ` with `alpha0 ∘ φ = φ ∘ α`. -/
theorem exists_conj (α : E5 →+ E5) (hα : IsFpf3 α) :
    ∃ φ : E5 ≃+ E5, ∀ y, alpha0 (φ y) = φ (α y) := by
  set γ := gam α ((1 : ZMod 5), (0 : ZMod 5))
  have hinj := gam_injective α hα
  have hbij : Function.Bijective γ := Finite.injective_iff_bijective.mp hinj
  let e : E5 ≃+ E5 := AddEquiv.ofBijective γ hbij
  refine ⟨e.symm, fun y => ?_⟩
  apply e.injective
  rw [e.apply_symm_apply]
  change γ (alpha0 (e.symm y)) = α y
  rw [gam_comm α hα]
  change α (e (e.symm y)) = α y
  rw [e.apply_symm_apply]

/-- **Lemma 6.3 (ii), consequence used by the computation.** If the joint problem has a solution
for some fixed-point-free automorphism of order `3`, it has one for `alpha0`. -/
theorem joint_alpha0 (α : E5 →+ E5) (hα : IsFpf3 α) (x : Data) (h : Joint α x) :
    ∃ y : Data, Joint alpha0 y := by
  obtain ⟨φ, hφ⟩ := exists_conj α hα
  exact ⟨x.map φ, joint_map φ α alpha0 hφ x h⟩

end conj

/-! ## The folding (6.1)/(6.2): from Lemma 6.2 on all `28` orbits to the joint problem -/

section fold

/-- All regular orbits: the `25` general ones and the three side orbits (rows) or the three
pencils (columns), `ρ` acting by `rotR`. -/
abbrev Orb := Gen ⊕ ZMod 3

/-- The action of `ρ` on the regular orbits. -/
def rotR : Orb → Orb
  | .inl u => .inl (rot u)
  | .inr k => .inr (k + 1)

/-- The cells `K u v = {e ∈ E : e + p_u ∈ ℓ_v}` for all `28 × 28` regular orbits (point orbit `u`,
line orbit `v`), with the matrix `𝒜` of the general orbits. -/
structure Full where
  A : Gen → Gen → ℕ
  K : Orb → Orb → Finset E5

/-- **The conditions of Section 6 before folding**: the matrix conditions, the cell sizes (`𝒜` for
general orbits, `1` for a general point orbit and a pencil, and for a side orbit and a general line
orbit), equivariance `K_{Pu, Qv} = α(K_uv)` for `ρ`-equivariant representatives, and Lemma 6.2 for
general rows and for general columns. -/
def FullConds (α : E5 →+ E5) (y : Full) : Prop :=
  MatrixConds y.A ∧
  (∀ u v, (y.K (.inl u) (.inl v)).card = y.A u v) ∧
  (∀ u k, (y.K (.inl u) (.inr k)).card = 1) ∧
  (∀ k v, (y.K (.inr k) (.inl v)).card = 1) ∧
  (∀ u v, y.K (rotR u) (rotR v) = (y.K u v).image α) ∧
  (∀ u u' e, ∑ v, dc (y.K (.inl u) v) (y.K (.inl u') v) e = (if u = u' ∧ e = 0 then 26 else 0) + 1) ∧
  (∀ f f' e, ∑ u, dc (y.K u (.inl f)) (y.K u (.inl f')) e = (if f = f' ∧ e = 0 then 26 else 0) + 1)

/-- The restriction to the fixed block, the representative columns (rows) of the column (row)
cycles. -/
def Full.toData (y : Full) : Data where
  A := y.A
  F u v := y.K (.inl (.inl u)) (.inl (.inl v))
  Kc u g := match g with
    | none => y.K (.inl (.inl u)) (.inr 0)
    | some g => y.K (.inl (.inl u)) (.inl (.inr (g, 0)))
  Kr t f := match t with
    | none => y.K (.inr 0) (.inl (.inl f))
    | some t => y.K (.inl (.inr (t, 0))) (.inl (.inl f))

/-- `α` as an automorphism (it is bijective since `α³ = 1`). -/
def toEquiv3 (α : E5 →+ E5) (h : ∀ x, α (α (α x)) = x) : E5 ≃+ E5 where
  toFun := α
  invFun x := α (α x)
  left_inv := h
  right_inv := h
  map_add' := α.map_add

lemma image_eq_map (α : E5 →+ E5) (h : ∀ x, α (α (α x)) = x) (K : Finset E5) :
    K.image α = K.map (toEquiv3 α h).toEquiv.toEmbedding := by
  rw [Finset.map_eq_image]; rfl

/-- The three cells of a cycle contribute `Tr_α` of the representative cell. -/
lemma sum_cycle (α : E5 →+ E5) (h : ∀ x, α (α (α x)) = x) (K K' : ZMod 3 → Finset E5)
    (hK : ∀ k, K (k + 1) = (K k).image α) (hK' : ∀ k, K' (k + 1) = (K' k).image α) (e : E5) :
    ∑ k, dc (K k) (K' k) e = trc α (K 0) (K' 0) e := by
  have h1 : K 1 = (K 0).image α := by rw [← hK 0]; rfl
  have h2 : K 2 = ((K 0).image α).image α := by rw [← h1, ← hK 1]; rfl
  have h1' : K' 1 = (K' 0).image α := by rw [← hK' 0]; rfl
  have h2' : K' 2 = ((K' 0).image α).image α := by rw [← h1', ← hK' 1]; rfl
  have hs : ∑ k : ZMod 3, dc (K k) (K' k) e =
      dc (K 0) (K' 0) e + dc (K 1) (K' 1) e + dc (K 2) (K' 2) e := Fin.sum_univ_three _
  rw [hs]
  rw [h1, h2, h1', h2']
  simp only [image_eq_map α h, dc]
  have c1 := card_filter_map (toEquiv3 α h) (K 0) (K' 0) (fun y => y = e)
  have c2 := card_filter_map (toEquiv3 α h) ((K 0).map (toEquiv3 α h).toEquiv.toEmbedding)
    ((K' 0).map (toEquiv3 α h).toEquiv.toEmbedding) (fun y => y = e)
  have c3 := card_filter_map (toEquiv3 α h) (K 0) (K' 0) (fun y => toEquiv3 α h y = e)
  beta_reduce at c1 c2 c3
  rw [c1, c2, c3]
  rfl

/-- **The folding (6.1)/(6.2).** The conditions on all `28 × 28` cells imply the joint problem for
the restricted data. -/
theorem joint_of_full (α : E5 →+ E5) (hα : IsFpf3 α) (y : Full) (h : FullConds α y) :
    Joint α y.toData := by
  obtain ⟨hA, hgen, hpen, hside, heqv, hrow, hcol⟩ := h
  have hfix : ∀ u v, y.K (.inl (.inl u)) (.inl (.inl v)) =
      (y.K (.inl (.inl u)) (.inl (.inl v))).image α := fun u v => heqv (.inl (.inl u)) (.inl (.inl v))
  refine ⟨hA, fun u v => hgen _ _, ?_, ?_, ?_, ?_, ?_⟩
  · rintro u (_ | g)
    · exact hpen _ _
    · exact hgen _ _
  · rintro (_ | t) f
    · exact hside _ _
    · exact hgen _ _
  · intro u v z hz
    change z ∈ y.K _ _ at hz
    change α z ∈ y.K _ _
    rw [hfix]
    exact Finset.mem_image_of_mem α hz
  · intro u u' e
    have hr := hrow (.inl u) (.inl u') e
    simp only [Sum.inl.injEq] at hr
    rw [← hr]
    simp only [Fintype.sum_sum_type, Fintype.sum_prod_type, Fintype.sum_option]
    have hc : ∀ g : Fin 6, ∑ k : ZMod 3, dc (y.K (.inl (.inl u)) (.inl (.inr (g, k))))
        (y.K (.inl (.inl u')) (.inl (.inr (g, k)))) e =
        trc α (y.K (.inl (.inl u)) (.inl (.inr (g, 0)))) (y.K (.inl (.inl u')) (.inl (.inr (g, 0)))) e :=
      fun g => sum_cycle α hα.1 (fun k => y.K (.inl (.inl u)) (.inl (.inr (g, k))))
        (fun k => y.K (.inl (.inl u')) (.inl (.inr (g, k))))
        (fun k => heqv (.inl (.inl u)) (.inl (.inr (g, k))))
        (fun k => heqv (.inl (.inl u')) (.inl (.inr (g, k)))) e
    have hp : ∑ k : ZMod 3, dc (y.K (.inl (.inl u)) (.inr k)) (y.K (.inl (.inl u')) (.inr k)) e =
        trc α (y.K (.inl (.inl u)) (.inr 0)) (y.K (.inl (.inl u')) (.inr 0)) e :=
      sum_cycle α hα.1 (fun k => y.K (.inl (.inl u)) (.inr k)) (fun k => y.K (.inl (.inl u')) (.inr k))
        (fun k => heqv (.inl (.inl u)) (.inr k)) (fun k => heqv (.inl (.inl u')) (.inr k)) e
    simp only [hc, hp, Full.toData]
    ring
  · intro f f' e
    have hr := hcol (.inl f) (.inl f') e
    simp only [Sum.inl.injEq] at hr
    rw [← hr]
    simp only [Fintype.sum_sum_type, Fintype.sum_prod_type, Fintype.sum_option]
    have hc : ∀ t : Fin 6, ∑ k : ZMod 3, dc (y.K (.inl (.inr (t, k))) (.inl (.inl f)))
        (y.K (.inl (.inr (t, k))) (.inl (.inl f'))) e =
        trc α (y.K (.inl (.inr (t, 0))) (.inl (.inl f))) (y.K (.inl (.inr (t, 0))) (.inl (.inl f'))) e :=
      fun t => sum_cycle α hα.1 (fun k => y.K (.inl (.inr (t, k))) (.inl (.inl f)))
        (fun k => y.K (.inl (.inr (t, k))) (.inl (.inl f')))
        (fun k => heqv (.inl (.inr (t, k))) (.inl (.inl f)))
        (fun k => heqv (.inl (.inr (t, k))) (.inl (.inl f'))) e
    have hp : ∑ k : ZMod 3, dc (y.K (.inr k) (.inl (.inl f))) (y.K (.inr k) (.inl (.inl f'))) e =
        trc α (y.K (.inr 0) (.inl (.inl f))) (y.K (.inr 0) (.inl (.inl f'))) e :=
      sum_cycle α hα.1 (fun k => y.K (.inr k) (.inl (.inl f))) (fun k => y.K (.inr k) (.inl (.inl f')))
        (fun k => heqv (.inr k) (.inl (.inl f))) (fun k => heqv (.inr k) (.inl (.inl f'))) e
    simp only [hc, hp, Full.toData]
    ring

end fold

/-! ## Lemma 6.3 (i): the moves of one cycle -/

section moves

lemma card_filter_translate (t : E5) (K K' : Finset E5) (Q : E5 → Prop) [DecidablePred Q] :
    (((K.image (· + t)) ×ˢ (K'.image (· + t))).filter fun p => Q (p.1 - p.2)).card =
      ((K ×ˢ K').filter fun p => Q (p.1 - p.2)).card := by
  refine Finset.card_nbij' (fun p => (p.1 - t, p.2 - t)) (fun p => (p.1 + t, p.2 + t))
    ?_ ?_ ?_ ?_
  · intro p hp
    simp only [coe_filter, mem_product, mem_image, Set.mem_setOf_eq] at hp ⊢
    obtain ⟨⟨⟨a, ha, h1⟩, ⟨b, hb, h2⟩⟩, hq⟩ := hp
    rw [← h1, ← h2] at hq ⊢
    refine ⟨⟨by simpa using ha, by simpa using hb⟩, ?_⟩
    simpa using hq
  · intro p hp
    simp only [coe_filter, mem_product, mem_image, Set.mem_setOf_eq] at hp ⊢
    refine ⟨⟨⟨p.1, hp.1.1, rfl⟩, ⟨p.2, hp.1.2, rfl⟩⟩, ?_⟩
    simpa using hp.2
  · intro p _; simp
  · intro p _; simp

/-- **Lemma 6.3 (i), translation**: translating both cells by the same `t` does not change
`K K'^{(-1)}`. -/
lemma trc_translate (α : E5 →+ E5) (t : E5) (K K' : Finset E5) (e : E5) :
    trc α (K.image (· + t)) (K'.image (· + t)) e = trc α K K' e := by
  unfold trc
  have h1 := card_filter_translate t K K' (fun y => y = e)
  have h2 := card_filter_translate t K K' (fun y => α y = e)
  have h3 := card_filter_translate t K K' (fun y => α (α y) = e)
  beta_reduce at h1 h2 h3
  rw [h1, h2, h3]

/-- **Lemma 6.3 (i), rotation**: applying `α` to both cells does not change `Tr_α(K K'^{(-1)})`. -/
lemma trc_rotate (α : E5 →+ E5) (h : ∀ x, α (α (α x)) = x) (K K' : Finset E5) (e : E5) :
    trc α (K.image α) (K'.image α) e = trc α K K' e := by
  unfold trc
  rw [image_eq_map α h, image_eq_map α h]
  have h1 := card_filter_map (toEquiv3 α h) K K' (fun y => y = e)
  have h2 := card_filter_map (toEquiv3 α h) K K' (fun y => α y = e)
  have h3 := card_filter_map (toEquiv3 α h) K K' (fun y => α (α y) = e)
  beta_reduce at h1 h2 h3
  rw [h1, h2, h3]
  have h3' : ((K ×ˢ K').filter fun p => α (α ((toEquiv3 α h) (p.1 - p.2))) = e) =
      (K ×ˢ K').filter fun p => p.1 - p.2 = e :=
    Finset.filter_congr fun p _ => by
      change α (α (α (p.1 - p.2))) = e ↔ _
      rw [h]
  rw [h3']
  have hc : ∀ y, toEquiv3 α h y = α y := fun _ => rfl
  simp only [hc]
  omega

end moves

end Order26.G75
