import Order26.G75

/-!
# Lemma 6.3: the moves of the joint problem

What the moves of Lemma 6.3 preserve, with proofs, for the joint problem `G75.Joint α`
(`α` fixed-point-free of order `3`):

* (i) `joint_transC_iff`, `joint_rotC_iff` and `joint_transR_iff`, `joint_rotR_iff`: for one column
  cycle `g` (resp. one row cycle `t`), replacing the cells `K_{ug}` (resp. `K_{tf}`) by
  `K + t₀` or by `α(K)` for all fixed `u` (resp. `f`) simultaneously. These are equivalences: the
  solution set is mapped onto itself.
* (ii) `joint_beta`: `K ↦ β(K)` for all cells, where `β ∈ Aut(E)` normalises `⟨α⟩`
  (`β α = α β` or `β α = α² β`), maps solutions to solutions. Since these `β` form a group, the
  existence of a solution is invariant. The case `β α = α² β` uses `joint_sq_iff`: the joint
  problems for `α` and `α²` are the same.

* (iii) `joint_permRow`, `joint_permCol`: renumbering the fixed rows and the row cycles, or the
  fixed columns and the column cycles, maps solutions to solutions (again a group of moves).
  `joint_swap_iff`, `joint_transpose`: exchanging the row and column sides (with `𝒜 ↦ 𝒜ᵀ`), and
  the transposition with `K ↦ -K` (the dual plane), map solutions to solutions;
  `fano_transpose`: the transposed fixed block still satisfies the Fano condition.
-/

open Finset

namespace Order26.G75

variable (α : E5 →+ E5)

/-- Two data with the same `𝒜` and fixed block, the same cell sizes and the same traces
`Tr_α(K K'^{(-1)})` on both sides solve the joint problem together. -/
lemma joint_congr {x y : Data} (hA : y.A = x.A) (hF : y.F = x.F)
    (hKc : ∀ u g, (y.Kc u g).card = (x.Kc u g).card)
    (hKr : ∀ t f, (y.Kr t f).card = (x.Kr t f).card)
    (htc : ∀ u u' g e, trc α (y.Kc u g) (y.Kc u' g) e = trc α (x.Kc u g) (x.Kc u' g) e)
    (htr : ∀ t f f' e, trc α (y.Kr t f) (y.Kr t f') e = trc α (x.Kr t f) (x.Kr t f') e) :
    Joint α y ↔ Joint α x := by
  unfold Joint
  simp only [hA, hF, hKc, hKr, htc, htr]

lemma injective_of_cube (h : ∀ x, α (α (α x)) = x) : Function.Injective α :=
  Function.LeftInverse.injective (g := fun x => α (α x)) h

/-! ## Lemma 6.3 (i) -/

/-- Translate the cells of the column cycle `g₀` by `t₀`. -/
def Data.transC (g₀ : Option (Fin 6)) (t₀ : E5) (x : Data) : Data :=
  { x with Kc := fun u g => if g = g₀ then (x.Kc u g).image (· + t₀) else x.Kc u g }

/-- Apply `α` to the cells of the column cycle `g₀`. -/
def Data.rotC (g₀ : Option (Fin 6)) (x : Data) : Data :=
  { x with Kc := fun u g => if g = g₀ then (x.Kc u g).image α else x.Kc u g }

/-- Translate the cells of the row cycle `t₀` by `s₀`. -/
def Data.transR (t₀ : Option (Fin 6)) (s₀ : E5) (x : Data) : Data :=
  { x with Kr := fun t f => if t = t₀ then (x.Kr t f).image (· + s₀) else x.Kr t f }

/-- Apply `α` to the cells of the row cycle `t₀`. -/
def Data.rotR (t₀ : Option (Fin 6)) (x : Data) : Data :=
  { x with Kr := fun t f => if t = t₀ then (x.Kr t f).image α else x.Kr t f }

/-- **Lemma 6.3 (i), translation of a column cycle.** -/
theorem joint_transC_iff (g₀ : Option (Fin 6)) (t₀ : E5) (x : Data) :
    Joint α (x.transC g₀ t₀) ↔ Joint α x := by
  refine joint_congr α rfl rfl (fun u g => ?_) (fun _ _ => rfl) (fun u u' g e => ?_)
    (fun _ _ _ _ => rfl)
  · show (if g = g₀ then (x.Kc u g).image (· + t₀) else x.Kc u g).card = _
    split_ifs
    · exact card_image_of_injective _ (add_left_injective t₀)
    · rfl
  · show trc α (if g = g₀ then (x.Kc u g).image (· + t₀) else x.Kc u g)
      (if g = g₀ then (x.Kc u' g).image (· + t₀) else x.Kc u' g) e = _
    split_ifs
    · exact trc_translate α t₀ _ _ e
    · rfl

/-- **Lemma 6.3 (i), rotation of a column cycle.** -/
theorem joint_rotC_iff (h : ∀ x, α (α (α x)) = x) (g₀ : Option (Fin 6)) (x : Data) :
    Joint α (x.rotC α g₀) ↔ Joint α x := by
  refine joint_congr α rfl rfl (fun u g => ?_) (fun _ _ => rfl) (fun u u' g e => ?_)
    (fun _ _ _ _ => rfl)
  · show (if g = g₀ then (x.Kc u g).image α else x.Kc u g).card = _
    split_ifs
    · exact card_image_of_injective _ (injective_of_cube α h)
    · rfl
  · show trc α (if g = g₀ then (x.Kc u g).image α else x.Kc u g)
      (if g = g₀ then (x.Kc u' g).image α else x.Kc u' g) e = _
    split_ifs
    · exact trc_rotate α h _ _ e
    · rfl

/-- **Lemma 6.3 (i), translation of a row cycle.** -/
theorem joint_transR_iff (t₀ : Option (Fin 6)) (s₀ : E5) (x : Data) :
    Joint α (x.transR t₀ s₀) ↔ Joint α x := by
  refine joint_congr α rfl rfl (fun _ _ => rfl) (fun t f => ?_) (fun _ _ _ _ => rfl)
    (fun t f f' e => ?_)
  · show (if t = t₀ then (x.Kr t f).image (· + s₀) else x.Kr t f).card = _
    split_ifs
    · exact card_image_of_injective _ (add_left_injective s₀)
    · rfl
  · show trc α (if t = t₀ then (x.Kr t f).image (· + s₀) else x.Kr t f)
      (if t = t₀ then (x.Kr t f').image (· + s₀) else x.Kr t f') e = _
    split_ifs
    · exact trc_translate α s₀ _ _ e
    · rfl

/-- **Lemma 6.3 (i), rotation of a row cycle.** -/
theorem joint_rotR_iff (h : ∀ x, α (α (α x)) = x) (t₀ : Option (Fin 6)) (x : Data) :
    Joint α (x.rotR α t₀) ↔ Joint α x := by
  refine joint_congr α rfl rfl (fun _ _ => rfl) (fun t f => ?_) (fun _ _ _ _ => rfl)
    (fun t f f' e => ?_)
  · show (if t = t₀ then (x.Kr t f).image α else x.Kr t f).card = _
    split_ifs
    · exact card_image_of_injective _ (injective_of_cube α h)
    · rfl
  · show trc α (if t = t₀ then (x.Kr t f).image α else x.Kr t f)
      (if t = t₀ then (x.Kr t f').image α else x.Kr t f') e = _
    split_ifs
    · exact trc_rotate α h _ _ e
    · rfl

/-! ## Lemma 6.3 (ii) -/

/-- `Tr_{α²} = Tr_α` when `α³ = 1`. -/
lemma trc_sq (h : ∀ x, α (α (α x)) = x) (K K' : Finset E5) (e : E5) :
    trc (α.comp α) K K' e = trc α K K' e := by
  unfold trc
  simp only [AddMonoidHom.coe_comp, Function.comp_apply]
  have h4 : ((K ×ˢ K').filter fun p => α (α (α (α (p.1 - p.2)))) = e) =
      (K ×ˢ K').filter fun p => α (p.1 - p.2) = e :=
    Finset.filter_congr fun p _ => by rw [h]
  rw [h4]
  omega

/-- The joint problems for `α` and `α²` are the same. -/
theorem joint_sq_iff (h : ∀ x, α (α (α x)) = x) (x : Data) :
    Joint (α.comp α) x ↔ Joint α x := by
  unfold Joint
  simp only [trc_sq α h]
  have hinv : (∀ u v, ∀ z ∈ x.F u v, (α.comp α) z ∈ x.F u v) ↔
      (∀ u v, ∀ z ∈ x.F u v, α z ∈ x.F u v) := by
    simp only [AddMonoidHom.coe_comp, Function.comp_apply]
    constructor
    · intro H u v z hz
      have := H u v _ (H u v z hz)
      rwa [h] at this
    · intro H u v z hz
      exact H u v _ (H u v z hz)
  rw [hinv]

/-- **Lemma 6.3 (ii).** For `β ∈ Aut(E)` normalising `⟨α⟩` (`β α β⁻¹ = α` or `α²`), `K ↦ β(K)`
maps solutions of the joint problem to solutions. -/
theorem joint_beta (hα : IsFpf3 α) (β : E5 ≃+ E5)
    (hβ : (∀ y, α (β y) = β (α y)) ∨ (∀ y, α (α (β y)) = β (α y))) (x : Data)
    (h : Joint α x) : Joint α (x.map β) := by
  rcases hβ with hβ | hβ
  · exact joint_map β α α hβ x h
  · have := joint_map β α (α.comp α) hβ x h
    exact (joint_sq_iff α hα.1 _).1 this

/-! ## Lemma 6.3 (iii): permutations of fixed rows, fixed columns and cycles -/

/-- `σ` on the fixed orbits, `τ` on the cycles. -/
def permGen (σ : Equiv.Perm (Fin 7)) (τ : Equiv.Perm (Fin 6)) : Equiv.Perm Gen :=
  Equiv.sumCongr σ (Equiv.prodCongr τ (Equiv.refl _))

lemma permGen_rot (σ : Equiv.Perm (Fin 7)) (τ : Equiv.Perm (Fin 6)) (u : Gen) :
    permGen σ τ (rot u) = rot (permGen σ τ u) := by
  rcases u with u | ⟨g, k⟩ <;> rfl

/-- Renumber the fixed rows by `σ` and the row cycles by `τ`. -/
def Data.permRow (σ : Equiv.Perm (Fin 7)) (τ : Equiv.Perm (Fin 6)) (x : Data) : Data where
  A u v := x.A (permGen σ τ u) v
  F u v := x.F (σ u) v
  Kc u g := x.Kc (σ u) g
  Kr t f := x.Kr (t.map τ) f

/-- Renumber the fixed columns by `σ` and the column cycles by `τ`. -/
def Data.permCol (σ : Equiv.Perm (Fin 7)) (τ : Equiv.Perm (Fin 6)) (x : Data) : Data where
  A u v := x.A u (permGen σ τ v)
  F u v := x.F u (σ v)
  Kc u g := x.Kc u (g.map τ)
  Kr t f := x.Kr t (σ f)

lemma matrixConds_permRow (σ : Equiv.Perm (Fin 7)) (τ : Equiv.Perm (Fin 6))
    {A : Gen → Gen → ℕ} (h : MatrixConds A) : MatrixConds fun u v => A (permGen σ τ u) v := by
  obtain ⟨h1, h2, h3, h4, h5, M, hM1, hM2, hM3⟩ := h
  refine ⟨fun u => h1 _, fun v => ?_, fun u u' => ?_, fun v v' => ?_, fun u v => ?_,
    fun i j => M (σ i) j, fun i j => hM1 _ _, fun i i' => ?_, fun i j => hM3 _ _⟩ <;> beta_reduce
  · rw [Equiv.sum_comp (permGen σ τ) (fun u => A u v)]; exact h2 v
  · rw [h3]; simp only [Equiv.apply_eq_iff_eq]
  · rw [Equiv.sum_comp (permGen σ τ) (fun u => A u v * A u v')]; exact h4 v v'
  · rw [permGen_rot]; exact h5 _ _
  · rw [hM2]; simp only [Equiv.apply_eq_iff_eq]

lemma matrixConds_permCol (σ : Equiv.Perm (Fin 7)) (τ : Equiv.Perm (Fin 6))
    {A : Gen → Gen → ℕ} (h : MatrixConds A) : MatrixConds fun u v => A u (permGen σ τ v) := by
  obtain ⟨h1, h2, h3, h4, h5, M, hM1, hM2, hM3⟩ := h
  refine ⟨fun u => ?_, fun v => h2 _, fun u u' => ?_, fun v v' => ?_, fun u v => ?_,
    fun i j => M i (σ j), fun i j => hM1 _ _, fun i i' => ?_, fun i j => hM3 _ _⟩ <;> beta_reduce
  · rw [Equiv.sum_comp (permGen σ τ) (fun v => A u v)]; exact h1 u
  · rw [Equiv.sum_comp (permGen σ τ) (fun v => A u v * A u' v)]; exact h3 u u'
  · rw [h4]; simp only [Equiv.apply_eq_iff_eq]
  · rw [permGen_rot]; exact h5 _ _
  · rw [Equiv.sum_comp σ (fun j => M i j * M i' j)]; exact hM2 i i'

/-- **Lemma 6.3 (iii), rows**: renumbering the fixed rows and the row cycles maps solutions to
solutions (the renumberings form a group, so the existence of a solution is invariant). -/
theorem joint_permRow (σ : Equiv.Perm (Fin 7)) (τ : Equiv.Perm (Fin 6)) (x : Data)
    (h : Joint α x) : Joint α (x.permRow σ τ) := by
  obtain ⟨hA, hF, hKc, hKr, hinv, hrow, hcol⟩ := h
  refine ⟨matrixConds_permRow σ τ hA, fun u v => hF _ _, fun u g => ?_, fun t f => ?_,
    fun u v => hinv _ _, fun u u' e => ?_, fun f f' e => ?_⟩
  · rcases g with _ | g
    · exact hKc _ none
    · exact hKc _ (some g)
  · rcases t with _ | t
    · exact hKr none f
    · exact hKr (some (τ t)) f
  · show ∑ v, dc (x.F (σ u) v) (x.F (σ u') v) e + ∑ g, trc α (x.Kc (σ u) g) (x.Kc (σ u') g) e = _
    rw [hrow]
    simp only [Equiv.apply_eq_iff_eq]
  · have e1 : ∑ u, dc (x.F (σ u) f) (x.F (σ u) f') e = ∑ u, dc (x.F u f) (x.F u f') e :=
      Equiv.sum_comp σ (fun u => dc (x.F u f) (x.F u f') e)
    have e2 : ∑ t : Option (Fin 6), trc α (x.Kr (t.map τ) f) (x.Kr (t.map τ) f') e =
        ∑ t, trc α (x.Kr t f) (x.Kr t f') e :=
      Equiv.sum_comp (Equiv.optionCongr τ) (fun t => trc α (x.Kr t f) (x.Kr t f') e)
    show ∑ u, dc (x.F (σ u) f) (x.F (σ u) f') e +
      ∑ t : Option (Fin 6), trc α (x.Kr (t.map τ) f) (x.Kr (t.map τ) f') e = _
    rw [e1, e2]
    exact hcol f f' e

/-- **Lemma 6.3 (iii), columns**: renumbering the fixed columns and the column cycles maps
solutions to solutions. -/
theorem joint_permCol (σ : Equiv.Perm (Fin 7)) (τ : Equiv.Perm (Fin 6)) (x : Data)
    (h : Joint α x) : Joint α (x.permCol σ τ) := by
  obtain ⟨hA, hF, hKc, hKr, hinv, hrow, hcol⟩ := h
  refine ⟨matrixConds_permCol σ τ hA, fun u v => hF _ _, fun u g => ?_, fun t f => ?_,
    fun u v => hinv _ _, fun u u' e => ?_, fun f f' e => ?_⟩
  · rcases g with _ | g
    · exact hKc u none
    · exact hKc u (some (τ g))
  · rcases t with _ | t
    · exact hKr none _
    · exact hKr (some t) _
  · have e1 : ∑ v, dc (x.F u (σ v)) (x.F u' (σ v)) e = ∑ v, dc (x.F u v) (x.F u' v) e :=
      Equiv.sum_comp σ (fun v => dc (x.F u v) (x.F u' v) e)
    have e2 : ∑ g : Option (Fin 6), trc α (x.Kc u (g.map τ)) (x.Kc u' (g.map τ)) e =
        ∑ g, trc α (x.Kc u g) (x.Kc u' g) e :=
      Equiv.sum_comp (Equiv.optionCongr τ) (fun g => trc α (x.Kc u g) (x.Kc u' g) e)
    show ∑ v, dc (x.F u (σ v)) (x.F u' (σ v)) e +
      ∑ g : Option (Fin 6), trc α (x.Kc u (g.map τ)) (x.Kc u' (g.map τ)) e = _
    rw [e1, e2]
    exact hrow u u' e
  · show ∑ u, dc (x.F u (σ f)) (x.F u (σ f')) e + ∑ t, trc α (x.Kr t (σ f)) (x.Kr t (σ f')) e = _
    rw [hcol]
    simp only [Equiv.apply_eq_iff_eq]

/-! ## Lemma 6.3 (iii): transposition with `K ↦ -K` -/

/-- A `0/1` matrix `M` of order `7` with `M Mᵀ = 2 I + J` also has `Mᵀ M = 2 I + J` (the dual of a
projective plane of order `2` is one). Over `ℚ`: `M J = 3 J`, `M` is invertible with inverse
`Mᵀ (2 I + J)⁻¹`, hence `Mᵀ J = 3 J` and `Mᵀ M = 2 I + J`. -/
lemma fano_transpose (M : Fin 7 → Fin 7 → ℕ) (h1 : ∀ i j, M i j ≤ 1)
    (h2 : ∀ i i', ∑ j, M i j * M i' j = if i = i' then 3 else 1) :
    ∀ j j', ∑ i, M i j * M i j' = if j = j' then 3 else 1 := by
  let A : Matrix (Fin 7) (Fin 7) ℚ := Matrix.of fun i j => (M i j : ℚ)
  let J : Matrix (Fin 7) (Fin 7) ℚ := Matrix.of fun _ _ => 1
  have hG : A * A.transpose = (2 : ℚ) • (1 : Matrix (Fin 7) (Fin 7) ℚ) + J := by
    ext i i'
    have := congrArg (Nat.cast : ℕ → ℚ) (h2 i i')
    push_cast at this
    simp only [A, J, Matrix.mul_apply, Matrix.transpose_apply, Matrix.of_apply, Matrix.add_apply,
      Matrix.smul_apply, Matrix.one_apply, smul_eq_mul]
    rw [this]
    split_ifs <;> norm_num
  have hrow : A * J = (3 : ℚ) • J := by
    ext i k
    simp only [A, J, Matrix.mul_apply, Matrix.of_apply, mul_one, Matrix.smul_apply, smul_eq_mul]
    have hsq : ∀ j, M i j * M i j = M i j := fun j => by
      have := h1 i j
      interval_cases (M i j) <;> rfl
    have h3 : ∑ j, M i j = 3 := by
      have := h2 i i
      simp only [hsq] at this
      exact this
    exact_mod_cast h3
  have hJJ : J * J = (7 : ℚ) • J := by
    ext i k
    simp [J, Matrix.mul_apply]
  have hJt : J.transpose = J := by
    ext i k
    simp [J]
  let C : Matrix (Fin 7) (Fin 7) ℚ := (1 / 2 : ℚ) • (1 - (1 / 9 : ℚ) • J)
  have hGC : ((2 : ℚ) • (1 : Matrix (Fin 7) (Fin 7) ℚ) + J) * C = 1 := by
    simp only [C, Matrix.add_mul, Matrix.smul_mul, Matrix.mul_smul, Matrix.mul_sub,
      Matrix.one_mul, Matrix.mul_one, hJJ]
    module
  have hCJ : C * J = (1 / 9 : ℚ) • J := by
    simp only [C, Matrix.smul_mul, Matrix.sub_mul, Matrix.one_mul, hJJ]
    module
  have hAB : A * (A.transpose * C) = 1 := by
    rw [← Matrix.mul_assoc, hG, hGC]
  have hBA : A.transpose * C * A = 1 := mul_eq_one_comm.1 hAB
  have hcol : A.transpose * J = (3 : ℚ) • J := by
    have e1 : A.transpose * C * (A * J) = J := by rw [← Matrix.mul_assoc, hBA, Matrix.one_mul]
    rw [hrow, Matrix.mul_smul, Matrix.mul_assoc, hCJ, Matrix.mul_smul, smul_smul] at e1
    calc A.transpose * J = (3 : ℚ) • ((3 * (1 / 9) : ℚ) • (A.transpose * J)) := by
          rw [smul_smul]; norm_num
      _ = (3 : ℚ) • J := by rw [e1]
  have hJA : J * A = (3 : ℚ) • J := by
    have := congrArg Matrix.transpose hcol
    rwa [Matrix.transpose_mul, Matrix.transpose_transpose, hJt, Matrix.transpose_smul, hJt] at this
  have hAA : A.transpose * A = (2 : ℚ) • (1 : Matrix (Fin 7) (Fin 7) ℚ) + J := by
    calc A.transpose * A = (2 : ℚ) • (A.transpose * C * A) +
          (1 / 9 : ℚ) • (A.transpose * (J * A)) := by
          simp only [C, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_sub, Matrix.sub_mul,
            Matrix.mul_one, Matrix.mul_assoc]
          module
      _ = (2 : ℚ) • 1 + (1 / 9 : ℚ) • (A.transpose * ((3 : ℚ) • J)) := by rw [hBA, hJA]
      _ = (2 : ℚ) • (1 : Matrix (Fin 7) (Fin 7) ℚ) + J := by
          rw [Matrix.mul_smul, hcol]
          module
  intro j j'
  have := congrFun (congrFun hAA j) j'
  simp only [A, J, Matrix.mul_apply, Matrix.transpose_apply, Matrix.of_apply, Matrix.add_apply,
    Matrix.smul_apply, Matrix.one_apply, smul_eq_mul] at this
  have h' : ((∑ i, M i j * M i j' : ℕ) : ℚ) = ((if j = j' then 3 else 1 : ℕ) : ℚ) := by
    push_cast
    rw [this]
    split_ifs <;> norm_num
  exact_mod_cast h'

/-- The transposed matrix `𝒜ᵀ` satisfies the matrix conditions. -/
lemma matrixConds_transpose {A : Gen → Gen → ℕ} (h : MatrixConds A) :
    MatrixConds fun u v => A v u := by
  obtain ⟨h1, h2, h3, h4, h5, M, hM1, hM2, hM3⟩ := h
  exact ⟨h2, h1, h4, h3, fun u v => h5 v u, fun i j => M j i, fun i j => hM1 j i,
    fano_transpose M hM1 hM2, fun i j => hM3 j i⟩

/-- Exchanging the row side and the column side: `𝒜 ↦ 𝒜ᵀ`, `F ↦ Fᵀ`, `Kc ↔ Kr`. -/
def Data.swap (x : Data) : Data where
  A u v := x.A v u
  F u v := x.F v u
  Kc u g := x.Kr g u
  Kr t f := x.Kc f t

/-- **Lemma 6.3 (iii), exchange of the two sides.** -/
theorem joint_swap (x : Data) (h : Joint α x) : Joint α x.swap := by
  obtain ⟨hA, hF, hKc, hKr, hinv, hrow, hcol⟩ := h
  refine ⟨matrixConds_transpose hA, fun u v => hF v u, fun u g => ?_, fun t f => ?_,
    fun u v => hinv v u, fun u u' e => hcol u u' e, fun f f' e => hrow f f' e⟩
  · rcases g with _ | g
    · exact hKr none u
    · exact hKr (some g) u
  · rcases t with _ | t
    · exact hKc f none
    · exact hKc f (some t)

/-- **Lemma 6.3 (iii), transposition with `K ↦ -K`** (the dual plane): maps solutions to
solutions. -/
theorem joint_transpose (x : Data) (h : Joint α x) :
    Joint α (x.swap.map (AddEquiv.neg E5)) :=
  joint_map (AddEquiv.neg E5) α α (fun y => map_neg α y) x.swap (joint_swap α x h)

lemma Data.swap_swap (x : Data) : x.swap.swap = x := rfl

theorem joint_swap_iff (x : Data) : Joint α x.swap ↔ Joint α x :=
  ⟨fun h => joint_swap α x.swap h, joint_swap α x⟩

end Order26.G75
