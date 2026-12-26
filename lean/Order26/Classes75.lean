import Order26.Theorem15
import Order26.Moves75

/-!
# The classes of inputs of the joint problem (`1416` matrices `𝒜` ↦ `86` classes)

`dedupj.py` identifies the inputs `(F, RC, CR)` of the joint problem (the sizes of the fixed
cells, of the row-side cells and of the column-side cells), also when they come from different
matrices `𝒜`. This is justified here:

* `joint_iff_input`: `G75.Joint α x` depends on `𝒜` only through `MatrixConds 𝒜` and the input
  `input 𝒜` (the cell sizes); `exists_joint_iff`: a solution with matrix `𝒜` exists iff
  `MatrixConds 𝒜` holds and the input `input 𝒜` is solvable (`Solv`).
* `Input.permRow`, `Input.permCol`, `Input.swap`: the moves of Lemma 6.3 (iii) on inputs (`σ` on the
  fixed orbits, `τ` on the cycles, exchange of the two sides); they are the shadows of
  `Data.permRow`, `Data.permCol`, `Data.swap` (`input_permRow`, `input_permCol`, `input_swap`).
  `solv_eqv`: solvability is invariant under the equivalence relation they generate.
* `computation75_of_classes`: if every `𝒜` satisfying `MatrixConds` has its input equivalent to one
  of a set `R` of representatives, and no representative is solvable, then `Computation75`.
-/

open Finset

namespace Order26.G75

/-- The input of the joint problem: the sizes of the fixed cells `F u v`, of the row-side cells
`K_{u g}` (`g = none`: the pencil) and of the column-side cells `K_{t f}` (`t = none`: the side). -/
structure Input where
  fx : Fin 7 → Fin 7 → ℕ
  rc : Fin 7 → Option (Fin 6) → ℕ
  cr : Option (Fin 6) → Fin 7 → ℕ

/-- The input of `𝒜`. -/
def input (A : Gen → Gen → ℕ) : Input where
  fx u v := A (.inl u) (.inl v)
  rc u g := sizeC A u g
  cr t f := sizeR A f t

/-- The joint problem for a given input (everything in `Joint` except `MatrixConds`). -/
def JointIn (α : E5 →+ E5) (s : Input) (F : Fin 7 → Fin 7 → Finset E5)
    (Kc : Fin 7 → Option (Fin 6) → Finset E5) (Kr : Option (Fin 6) → Fin 7 → Finset E5) : Prop :=
  (∀ u v, (F u v).card = s.fx u v) ∧
  (∀ u g, (Kc u g).card = s.rc u g) ∧
  (∀ t f, (Kr t f).card = s.cr t f) ∧
  (∀ u v, ∀ z ∈ F u v, α z ∈ F u v) ∧
  (∀ u u' e, ∑ v, dc (F u v) (F u' v) e + ∑ g, trc α (Kc u g) (Kc u' g) e =
      (if u = u' ∧ e = 0 then 26 else 0) + 1) ∧
  (∀ f f' e, ∑ u, dc (F u f) (F u f') e + ∑ t, trc α (Kr t f) (Kr t f') e =
      (if f = f' ∧ e = 0 then 26 else 0) + 1)

/-- The input `s` is solvable. -/
def Solv (α : E5 →+ E5) (s : Input) : Prop := ∃ F Kc Kr, JointIn α s F Kc Kr

variable (α : E5 →+ E5)

/-- **`Joint` depends on `𝒜` only through `MatrixConds 𝒜` and the cell sizes.** -/
theorem joint_iff_input (x : Data) :
    Joint α x ↔ MatrixConds x.A ∧ JointIn α (input x.A) x.F x.Kc x.Kr := Iff.rfl

theorem exists_joint_iff (A : Gen → Gen → ℕ) :
    (∃ x : Data, x.A = A ∧ Joint α x) ↔ MatrixConds A ∧ Solv α (input A) := by
  constructor
  · rintro ⟨x, rfl, h⟩
    exact ⟨h.1, x.F, x.Kc, x.Kr, h.2⟩
  · rintro ⟨hA, F, Kc, Kr, h⟩
    exact ⟨⟨A, F, Kc, Kr⟩, rfl, hA, h⟩

/-- Two matrices with the same input: one has a solution iff the other has. -/
theorem joint_same_input {A A' : Gen → Gen → ℕ} (hA' : MatrixConds A')
    (hs : input A' = input A) (h : ∃ x : Data, x.A = A ∧ Joint α x) :
    ∃ x : Data, x.A = A' ∧ Joint α x := by
  obtain ⟨-, hS⟩ := (exists_joint_iff α A).1 h
  exact (exists_joint_iff α A').2 ⟨hA', hs ▸ hS⟩

/-! ## The moves on inputs -/

/-- Renumber the fixed rows by `σ` and the row cycles by `τ`. -/
def Input.permRow (σ : Equiv.Perm (Fin 7)) (τ : Equiv.Perm (Fin 6)) (s : Input) : Input where
  fx u v := s.fx (σ u) v
  rc u g := s.rc (σ u) g
  cr t f := s.cr (t.map τ) f

/-- Renumber the fixed columns by `σ` and the column cycles by `τ`. -/
def Input.permCol (σ : Equiv.Perm (Fin 7)) (τ : Equiv.Perm (Fin 6)) (s : Input) : Input where
  fx u v := s.fx u (σ v)
  rc u g := s.rc u (g.map τ)
  cr t f := s.cr t (σ f)

/-- Exchange the row side and the column side: `(F, RC, CR) ↦ (Fᵀ, CR, RC)`. -/
def Input.swap (s : Input) : Input where
  fx u v := s.fx v u
  rc u g := s.cr g u
  cr t f := s.rc f t

lemma input_permRow (σ : Equiv.Perm (Fin 7)) (τ : Equiv.Perm (Fin 6)) (x : Data) :
    input (x.permRow σ τ).A = (input x.A).permRow σ τ := by
  simp only [input, Input.permRow, Input.mk.injEq]
  refine ⟨rfl, ?_, ?_⟩ <;> funext a b
  · rcases b with _ | g <;> rfl
  · rcases a with _ | t <;> rfl

lemma input_permCol (σ : Equiv.Perm (Fin 7)) (τ : Equiv.Perm (Fin 6)) (x : Data) :
    input (x.permCol σ τ).A = (input x.A).permCol σ τ := by
  simp only [input, Input.permCol, Input.mk.injEq]
  refine ⟨rfl, ?_, ?_⟩ <;> funext a b
  · rcases b with _ | g <;> rfl
  · rcases a with _ | t <;> rfl

lemma input_swap (x : Data) : input x.swap.A = (input x.A).swap := by
  simp only [input, Input.swap, Input.mk.injEq]
  refine ⟨rfl, ?_, ?_⟩ <;> funext a b
  · rcases b with _ | g <;> rfl
  · rcases a with _ | t <;> rfl

lemma Input.permRow_inv (σ : Equiv.Perm (Fin 7)) (τ : Equiv.Perm (Fin 6)) (s : Input) :
    (s.permRow σ τ).permRow σ⁻¹ τ⁻¹ = s := by
  obtain ⟨fx, rc, cr⟩ := s
  simp only [Input.permRow, Input.mk.injEq]
  refine ⟨?_, ?_, ?_⟩ <;> funext a b
  · simp
  · simp
  · rcases a with _ | t <;> simp

lemma Input.permCol_inv (σ : Equiv.Perm (Fin 7)) (τ : Equiv.Perm (Fin 6)) (s : Input) :
    (s.permCol σ τ).permCol σ⁻¹ τ⁻¹ = s := by
  obtain ⟨fx, rc, cr⟩ := s
  simp only [Input.permCol, Input.mk.injEq]
  refine ⟨?_, ?_, ?_⟩ <;> funext a b
  · simp
  · rcases b with _ | g <;> simp
  · simp

lemma Input.swap_swap (s : Input) : s.swap.swap = s := rfl

theorem solv_permRow (σ : Equiv.Perm (Fin 7)) (τ : Equiv.Perm (Fin 6)) {s : Input}
    (h : Solv α s) : Solv α (s.permRow σ τ) := by
  obtain ⟨F, Kc, Kr, hF, hKc, hKr, hinv, hrow, hcol⟩ := h
  refine ⟨fun u v => F (σ u) v, fun u g => Kc (σ u) g, fun t f => Kr (t.map τ) f,
    fun u v => hF _ _, fun u g => hKc _ _, fun t f => hKr _ _, fun u v => hinv _ _,
    fun u u' e => ?_, fun f f' e => ?_⟩
  · rw [hrow]
    simp only [Equiv.apply_eq_iff_eq]
  · have e1 : ∑ u, dc (F (σ u) f) (F (σ u) f') e = ∑ u, dc (F u f) (F u f') e :=
      Equiv.sum_comp σ (fun u => dc (F u f) (F u f') e)
    have e2 : ∑ t : Option (Fin 6), trc α (Kr (t.map τ) f) (Kr (t.map τ) f') e =
        ∑ t, trc α (Kr t f) (Kr t f') e :=
      Equiv.sum_comp (Equiv.optionCongr τ) (fun t => trc α (Kr t f) (Kr t f') e)
    show ∑ u, dc (F (σ u) f) (F (σ u) f') e +
      ∑ t : Option (Fin 6), trc α (Kr (t.map τ) f) (Kr (t.map τ) f') e = _
    rw [e1, e2]
    exact hcol f f' e

theorem solv_permCol (σ : Equiv.Perm (Fin 7)) (τ : Equiv.Perm (Fin 6)) {s : Input}
    (h : Solv α s) : Solv α (s.permCol σ τ) := by
  obtain ⟨F, Kc, Kr, hF, hKc, hKr, hinv, hrow, hcol⟩ := h
  refine ⟨fun u v => F u (σ v), fun u g => Kc u (g.map τ), fun t f => Kr t (σ f),
    fun u v => hF _ _, fun u g => hKc _ _, fun t f => hKr _ _, fun u v => hinv _ _,
    fun u u' e => ?_, fun f f' e => ?_⟩
  · have e1 : ∑ v, dc (F u (σ v)) (F u' (σ v)) e = ∑ v, dc (F u v) (F u' v) e :=
      Equiv.sum_comp σ (fun v => dc (F u v) (F u' v) e)
    have e2 : ∑ g : Option (Fin 6), trc α (Kc u (g.map τ)) (Kc u' (g.map τ)) e =
        ∑ g, trc α (Kc u g) (Kc u' g) e :=
      Equiv.sum_comp (Equiv.optionCongr τ) (fun g => trc α (Kc u g) (Kc u' g) e)
    show ∑ v, dc (F u (σ v)) (F u' (σ v)) e +
      ∑ g : Option (Fin 6), trc α (Kc u (g.map τ)) (Kc u' (g.map τ)) e = _
    rw [e1, e2]
    exact hrow u u' e
  · rw [hcol]
    simp only [Equiv.apply_eq_iff_eq]

theorem solv_swap {s : Input} (h : Solv α s) : Solv α s.swap := by
  obtain ⟨F, Kc, Kr, hF, hKc, hKr, hinv, hrow, hcol⟩ := h
  exact ⟨fun u v => F v u, fun u g => Kr g u, fun t f => Kc f t, fun u v => hF v u,
    fun u g => hKr g u, fun t f => hKc f t, fun u v => hinv v u, hcol, hrow⟩

/-- One move of Lemma 6.3 (iii) on inputs. -/
def Step (s s' : Input) : Prop :=
  ∃ σ τ, s' = s.permRow σ τ ∨ s' = s.permCol σ τ ∨ s' = s.swap

theorem solv_step {s s' : Input} (h : Step s s') : Solv α s ↔ Solv α s' := by
  obtain ⟨σ, τ, rfl | rfl | rfl⟩ := h
  · exact ⟨solv_permRow α σ τ, fun h' => by
      have := solv_permRow α σ⁻¹ τ⁻¹ h'; rwa [Input.permRow_inv] at this⟩
  · exact ⟨solv_permCol α σ τ, fun h' => by
      have := solv_permCol α σ⁻¹ τ⁻¹ h'; rwa [Input.permCol_inv] at this⟩
  · exact ⟨solv_swap α, fun h' => solv_swap α h'⟩

/-- **Solvability is a class invariant** for the equivalence relation generated by the moves. -/
theorem solv_eqv {s s' : Input} (h : Relation.EqvGen Step s s') : Solv α s ↔ Solv α s' := by
  induction h with
  | rel _ _ h => exact solv_step α h
  | refl => exact Iff.rfl
  | symm _ _ _ ih => exact ih.symm
  | trans _ _ _ _ _ ih1 ih2 => exact ih1.trans ih2

end Order26.G75

namespace Order26

open G75

/-- **The collapse to classes of inputs.** If the input of every `𝒜` satisfying `MatrixConds` is
equivalent (by the moves of Lemma 6.3 (iii) on inputs) to one of the representatives `R`, also when
the `𝒜` differ, and no representative is solvable, then `Computation75` holds. -/
theorem computation75_of_classes (R : Set Input)
    (hcov : ∀ A, MatrixConds A → ∃ s ∈ R, Relation.EqvGen Step s (input A))
    (hR : ∀ s ∈ R, ¬ Solv alpha0 s) : Computation75 := by
  intro x hx
  obtain ⟨hA, hJ⟩ := (joint_iff_input alpha0 x).1 hx
  obtain ⟨s, hs, he⟩ := hcov x.A hA
  exact hR s hs ((solv_eqv alpha0 he).2 ⟨x.F, x.Kc, x.Kr, hJ⟩)

end Order26
