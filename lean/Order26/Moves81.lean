import Order26.Circulant

/-!
# Section 5: the symmetry reductions of Computations 1–3

What the relabelling and equivalence moves of Section 5 preserve, with proofs.

* `system_perm_iff`: renumbering the `R_i` and the `T_j` (`Data.perm`) preserves the whole finite
  system `S81.System` (orbit equations, `N`-matrix equations, `Φ`-lift). So Computation 1 may list
  the orbit matrices up to permuting rows and columns, and Computations 2 and 3 may work with one
  representative.
* `hasLift_app_iff` (the equivalence moves of `N`-matrices): for
  `b'_{πi,π'j}(d) = b_ij(fd + c_j - r_i)` (`π, π' ∈ S₈`, `f = ±1`, `r, c ∈ ℤ₃⁸`), `b'` has a
  `Φ`-lift iff `b` has one. The move acts on `𝐗` by permuting rows and columns
  (`bigX_app`, `gramId_reindex`). So it suffices to test one `N`-matrix per class.
* `isLift_phase_iff`, `isLift_conj_iff` (the normalisations allowed in the search): replacing
  `c_ij(d, e)` by `c_ij(d, e - h_i - k_j - m d)` (multiplying `x_ij(d)` by
  `ω^{h_i + k_j + m d}`; for `m = 1` this maps `U_s` to `U_{s+1}`), or by `c_ij(d, -e)` (complex
  conjugation), maps `Φ`-lifts of `b` to `Φ`-lifts of the same `b`.

`GramId M N` is `M M^* = N I`.
-/

open Finset

namespace Order26.Moves81

open S81 (ω)
open Circulant

/-! ## `M M^* = N I` and its invariance -/

/-- `M M^* = N I`. -/
def GramId {α β : Type*} [Fintype β] [DecidableEq α] (M : α → β → ℂ) (N : ℂ) : Prop :=
  ∀ a a', ∑ b, M a b * star (M a' b) = if a = a' then N else 0

variable {α β : Type*} [Fintype β] [DecidableEq α]

/-- Permuting rows and columns preserves `M M^* = N I`. -/
lemma gramId_reindex (M : α → β → ℂ) (N : ℂ) (σ : α ≃ α) (τ : β ≃ β) :
    GramId (fun a b => M (σ a) (τ b)) N ↔ GramId M N := by
  have key : ∀ (M : α → β → ℂ) (σ : α ≃ α) (τ : β ≃ β), GramId M N →
      GramId (fun a b => M (σ a) (τ b)) N := by
    intro M σ τ h a a'
    beta_reduce
    rw [Equiv.sum_comp τ (fun b => M (σ a) b * star (M (σ a') b)), h]
    simp only [Equiv.apply_eq_iff_eq]
  refine ⟨fun h => ?_, key M σ τ⟩
  have := key _ σ.symm τ.symm h
  simpa using this

/-- Multiplying rows and columns by numbers of absolute value `1` preserves `M M^* = N I`. -/
lemma gramId_phase (M : α → β → ℂ) (N : ℂ) (lam : α → ℂ) (mu : β → ℂ)
    (hl : ∀ a, lam a * star (lam a) = 1) (hm : ∀ b, mu b * star (mu b) = 1) :
    GramId (fun a b => lam a * mu b * M a b) N ↔ GramId M N := by
  have hsum : ∀ a a', ∑ b, lam a * mu b * M a b * star (lam a' * mu b * M a' b) =
      lam a * star (lam a') * ∑ b, M a b * star (M a' b) := by
    intro a a'
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun b _ => ?_
    have := hm b
    simp only [star_mul']
    linear_combination (lam a * star (lam a') * M a b * star (M a' b)) * this
  have hl0 : ∀ a, lam a ≠ 0 := fun a h0 => by
    have := hl a
    rw [h0, zero_mul] at this
    exact zero_ne_one this
  constructor
  · intro h a a'
    have := h a a'
    beta_reduce at this
    rw [hsum] at this
    by_cases haa : a = a'
    · subst haa
      rw [if_pos rfl] at this ⊢
      rwa [hl a, one_mul] at this
    · rw [if_neg haa] at this ⊢
      exact (mul_eq_zero.1 this).resolve_left (mul_ne_zero (hl0 a) (star_ne_zero.2 (hl0 a')))
  · intro h a a'
    beta_reduce
    rw [hsum, h a a']
    by_cases haa : a = a'
    · subst haa; rw [if_pos rfl, hl a, one_mul]
    · rw [if_neg haa, mul_zero]

/-- Complex conjugation preserves `M M^* = N I` for real `N`. -/
lemma gramId_star (M : α → β → ℂ) (N : ℂ) (hN : star N = N) :
    GramId (fun a b => star (M a b)) N ↔ GramId M N := by
  have hs : ∀ a a', ∑ b, star (M a b) * star (star (M a' b)) =
      star (∑ b, M a b * star (M a' b)) := by
    intro a a'
    simp only [star_sum, star_mul']
  constructor
  · intro h a a'
    have := h a a'
    beta_reduce at this
    rw [hs] at this
    have h2 := congrArg star this
    rw [star_star] at h2
    rw [h2]
    split_ifs <;> simp [hN]
  · intro h a a'
    beta_reduce
    rw [hs, h a a']
    split_ifs <;> simp [hN]

/-! ## `Φ`-lifts -/

/-- `x_ij(d) = ∑_e c_ij(d, e) ω^e`. -/
noncomputable def xc (cl : Fin 8 → Fin 8 → ZMod 3 → ZMod 3 → ℕ) (i j : Fin 8) (d : ZMod 3) : ℂ :=
  ∑ e, (cl i j d e : ℂ) * ω ^ e.val

/-- `c` is a `Φ`-lift of `b` (Lemma 5.4, in the `24 × 24` form). -/
def IsLift (b : Fin 8 → Fin 8 → ZMod 3 → ℕ) (cl : Fin 8 → Fin 8 → ZMod 3 → ZMod 3 → ℕ) : Prop :=
  (∀ i j d, ∑ e, cl i j d e = b i j d) ∧ GramId (bigX (xc cl)) 26

/-- `b` has a `Φ`-lift. -/
def HasLift (b : Fin 8 → Fin 8 → ZMod 3 → ℕ) : Prop := ∃ cl, IsLift b cl

/-- `S81.Lift` is `IsLift` (by Lemma 5.4). -/
lemma lift_iff_isLift (x : S81.Data) : S81.Lift x ↔ IsLift x.b x.cl := by
  unfold S81.Lift IsLift GramId
  rw [lift_iff]
  rfl

/-! ## The equivalence moves -/

/-- A move `b'_{πi,π'j}(d) = b_ij(fd + c_j - r_i)` with `f = ±1` (i.e. `f² = 1`). -/
structure Move where
  π : Equiv.Perm (Fin 8)
  π' : Equiv.Perm (Fin 8)
  f : ZMod 3
  hf : f * f = 1
  r : Fin 8 → ZMod 3
  c : Fin 8 → ZMod 3

namespace Move

variable (m : Move)

/-- The move applied to an array indexed by `(i, j, d)`. -/
def app {γ : Type*} (F : Fin 8 → Fin 8 → ZMod 3 → γ) : Fin 8 → Fin 8 → ZMod 3 → γ :=
  fun i j d => F (m.π.symm i) (m.π'.symm j) (m.f * d + m.c (m.π'.symm j) - m.r (m.π.symm i))

/-- The inverse move. -/
def inv : Move where
  π := m.π.symm
  π' := m.π'.symm
  f := m.f
  hf := m.hf
  r := fun i => -(m.f * m.r (m.π.symm i))
  c := fun j => -(m.f * m.c (m.π'.symm j))

lemma inv_app {γ : Type*} (F : Fin 8 → Fin 8 → ZMod 3 → γ) : m.inv.app (m.app F) = F := by
  funext i j d
  simp only [app, inv, Equiv.symm_symm, Equiv.symm_apply_apply]
  congr 1
  linear_combination (d - m.c j + m.r i) * m.hf

/-- The action on the row indices `(i, t)` of `𝐗`: `(π⁻¹ i, f t + r_{π⁻¹ i})`. -/
def rowE : Fin 8 × ZMod 3 ≃ Fin 8 × ZMod 3 where
  toFun a := (m.π.symm a.1, m.f * a.2 + m.r (m.π.symm a.1))
  invFun a := (m.π a.1, m.f * (a.2 - m.r a.1))
  left_inv a := by
    obtain ⟨i, t⟩ := a
    simp only [Equiv.apply_symm_apply, Prod.mk.injEq, true_and]
    linear_combination t * m.hf
  right_inv a := by
    obtain ⟨i, t⟩ := a
    simp only [Equiv.symm_apply_apply, Prod.mk.injEq, true_and]
    linear_combination (t - m.r i) * m.hf

/-- The action on the column indices `(j, d)` of `𝐗`: `(π'⁻¹ j, f d + c_{π'⁻¹ j})`. -/
def colE : Fin 8 × ZMod 3 ≃ Fin 8 × ZMod 3 where
  toFun a := (m.π'.symm a.1, m.f * a.2 + m.c (m.π'.symm a.1))
  invFun a := (m.π' a.1, m.f * (a.2 - m.c a.1))
  left_inv a := by
    obtain ⟨i, t⟩ := a
    simp only [Equiv.apply_symm_apply, Prod.mk.injEq, true_and]
    linear_combination t * m.hf
  right_inv a := by
    obtain ⟨i, t⟩ := a
    simp only [Equiv.symm_apply_apply, Prod.mk.injEq, true_and]
    linear_combination (t - m.c i) * m.hf

/-- The move permutes the rows and columns of the block-circulant matrix `𝐗`. -/
lemma bigX_app (x : Fin 8 → Fin 8 → ZMod 3 → ℂ) :
    bigX (m.app x) = fun a b => bigX x (m.rowE a) (m.colE b) := by
  funext ⟨i, t⟩ ⟨j, d⟩
  simp only [bigX, app, rowE, colE, Equiv.coe_fn_mk]
  congr 1
  ring

lemma xc_app (cl : Fin 8 → Fin 8 → ZMod 3 → ZMod 3 → ℕ) : xc (m.app cl) = m.app (xc cl) := rfl

end Move

/-- A move maps `Φ`-lifts of `b` to `Φ`-lifts of the moved `b`. -/
theorem isLift_app (m : Move) {b : Fin 8 → Fin 8 → ZMod 3 → ℕ} {cl} (h : IsLift b cl) :
    IsLift (m.app b) (m.app cl) := by
  refine ⟨fun i j d => h.1 _ _ _, ?_⟩
  rw [m.xc_app, m.bigX_app, gramId_reindex]
  exact h.2

/-- **The equivalence moves of `N`-matrices** (Section 5, before Computation 3): `b` has a
`Φ`-lift iff its image under a move has one. -/
theorem hasLift_app_iff (m : Move) (b : Fin 8 → Fin 8 → ZMod 3 → ℕ) :
    HasLift (m.app b) ↔ HasLift b := by
  constructor
  · rintro ⟨cl, h⟩
    have := isLift_app m.inv h
    rw [m.inv_app] at this
    exact ⟨_, this⟩
  · rintro ⟨cl, h⟩
    exact ⟨_, isLift_app m h⟩

/-! ## Normalisations of a lift: phases and conjugation -/

lemma omega_add (u v : ZMod 3) : ω ^ (u + v).val = ω ^ u.val * ω ^ v.val := by
  rw [← pow_add]
  apply omega_pow_congr
  revert u v
  decide

lemma omega_norm (u : ZMod 3) : ω ^ u.val * star (ω ^ u.val) = 1 := by
  rw [star_omega_pow, ← pow_add, show u.val + 2 * u.val = 3 * u.val by ring, pow_mul, omega_cube,
    one_pow]

/-- Shift `e` by `h_i + k_j + m d`: `x_ij(d) ↦ ω^{h_i + k_j + m d} x_ij(d)`. -/
def phase (h k : Fin 8 → ZMod 3) (μ : ZMod 3) (cl : Fin 8 → Fin 8 → ZMod 3 → ZMod 3 → ℕ) :
    Fin 8 → Fin 8 → ZMod 3 → ZMod 3 → ℕ :=
  fun i j d e => cl i j d (e - (h i + k j + μ * d))

lemma sum_shift (g : ZMod 3 → ℕ) (s : ZMod 3) : ∑ e, g (e - s) = ∑ e, g e :=
  Fintype.sum_equiv (Equiv.subRight s) _ _ fun _ => rfl

lemma xc_phase (h k : Fin 8 → ZMod 3) (μ : ZMod 3) (cl) (i j : Fin 8) (d : ZMod 3) :
    xc (phase h k μ cl) i j d = ω ^ (h i + k j + μ * d).val * xc cl i j d := by
  unfold xc phase
  rw [Finset.mul_sum]
  set s := h i + k j + μ * d
  refine Fintype.sum_equiv (Equiv.subRight s) _ _ fun e => ?_
  simp only [Equiv.subRight_apply]
  have : ω ^ e.val = ω ^ s.val * ω ^ (e - s).val := by
    rw [← omega_add, add_sub_cancel]
  rw [this]
  ring

/-- **Phase normalisation** (Section 5, (i) and (ii)): multiplying `x_ij(d)` by
`ω^{h_i + k_j + m d}` maps `Φ`-lifts of `b` to `Φ`-lifts of `b`, and back. -/
theorem isLift_phase_iff (h k : Fin 8 → ZMod 3) (μ : ZMod 3) (b) (cl) :
    IsLift b (phase h k μ cl) ↔ IsLift b cl := by
  have hs : ∀ i j d, ∑ e, phase h k μ cl i j d e = ∑ e, cl i j d e := fun i j d =>
    sum_shift (cl i j d) _
  have hX : bigX (xc (phase h k μ cl)) = fun a b =>
      ω ^ (h a.1 - μ * a.2).val * ω ^ (k b.1 + μ * b.2).val * bigX (xc cl) a b := by
    funext ⟨i, t⟩ ⟨j, d⟩
    simp only [bigX, xc_phase]
    rw [← omega_add]
    congr 3
    ring
  unfold IsLift
  simp only [hs]
  rw [hX]
  exact and_congr Iff.rfl (gramId_phase (bigX (xc cl)) 26
    (fun a : Fin 8 × ZMod 3 => ω ^ (h a.1 - μ * a.2).val)
    (fun b : Fin 8 × ZMod 3 => ω ^ (k b.1 + μ * b.2).val) (fun a => omega_norm _)
    (fun b => omega_norm _))

/-- `c_ij(d, e) ↦ c_ij(d, -e)`: complex conjugation of `x`. -/
def conjL (cl : Fin 8 → Fin 8 → ZMod 3 → ZMod 3 → ℕ) : Fin 8 → Fin 8 → ZMod 3 → ZMod 3 → ℕ :=
  fun i j d e => cl i j d (-e)

lemma xc_conjL (cl) (i j : Fin 8) (d : ZMod 3) : xc (conjL cl) i j d = star (xc cl i j d) := by
  unfold xc conjL
  rw [star_sum]
  refine Fintype.sum_equiv (Equiv.neg _) _ _ fun e => ?_
  simp only [Equiv.neg_apply, star_mul', star_natCast, star_omega_pow]
  congr 1
  apply omega_pow_congr
  revert e
  decide

/-- **Conjugation** (Section 5, (ii)): `c_ij(d, e) ↦ c_ij(d, -e)` maps `Φ`-lifts of `b` to
`Φ`-lifts of `b`, and back. -/
theorem isLift_conj_iff (b) (cl) : IsLift b (conjL cl) ↔ IsLift b cl := by
  have hs : ∀ i j d, ∑ e, conjL cl i j d e = ∑ e, cl i j d e := fun i j d =>
    Fintype.sum_equiv (Equiv.neg _) _ _ fun _ => by simp [conjL]
  have hX : bigX (xc (conjL cl)) = fun a b => star (bigX (xc cl) a b) := by
    funext a b
    simp only [bigX, xc_conjL]
  unfold IsLift
  simp only [hs]
  rw [hX, gramId_star _ _ (by simp)]

/-! ## Renumbering the orbits -/

/-- Renumbering the `R_i` by `π` and the `T_j` by `π'`. -/
def Data.perm (π π' : Equiv.Perm (Fin 8)) (x : S81.Data) : S81.Data where
  cyc := x.cyc
  c i := x.c (π.symm i)
  w j := x.w (π'.symm j)
  A i j := x.A (π.symm i) (π'.symm j)
  κ i := x.κ (π.symm i)
  η j := x.η (π'.symm j)
  b i j := x.b (π.symm i) (π'.symm j)
  cl i j := x.cl (π.symm i) (π'.symm j)

lemma Data.perm_perm (π π' : Equiv.Perm (Fin 8)) (x : S81.Data) :
    Data.perm π.symm π'.symm (Data.perm π π' x) = x := by
  cases x
  simp only [Data.perm, Equiv.symm_symm, Equiv.symm_apply_apply]

theorem orbitEqs_perm (π π' : Equiv.Perm (Fin 8)) {x : S81.Data} (h : S81.OrbitEqs x) :
    S81.OrbitEqs (Data.perm π π' x) := by
  obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10⟩ := h
  have R : ∀ F : Fin 8 → ℤ, ∑ i, F (π.symm i) = ∑ i, F i := fun F => Equiv.sum_comp _ F
  have C : ∀ F : Fin 8 → ℤ, ∑ j, F (π'.symm j) = ∑ j, F j := fun F => Equiv.sum_comp _ F
  refine ⟨?_, ?_, fun i => ?_, fun i => ?_, fun i k => ?_, ?_, ?_, fun j => ?_, fun j => ?_,
    fun j l => ?_⟩ <;> dsimp only [Data.perm]
  · rw [R (fun i => (x.c i : ℤ))]; exact h1
  · rw [R (fun i => (x.c i : ℤ) ^ 2)]; exact h2
  · rw [C (fun j => (x.A (π.symm i) j : ℤ))]; exact h3 _
  · rw [C (fun j => (x.A (π.symm i) j : ℤ) * x.w j)]; exact h4 _
  · rw [C (fun j => (x.A (π.symm i) j : ℤ) * x.A (π.symm k) j), h5]
    simp only [S81.ind, Equiv.apply_eq_iff_eq]
  · rw [C (fun j => (x.w j : ℤ))]; exact h6
  · rw [C (fun j => (x.w j : ℤ) ^ 2)]; exact h7
  · rw [R (fun i => (x.A i (π'.symm j) : ℤ))]; exact h8 _
  · rw [R (fun i => (x.A i (π'.symm j) : ℤ) * x.c i)]; exact h9 _
  · rw [R (fun i => (x.A i (π'.symm j) : ℤ) * x.A i (π'.symm l)), h10]
    simp only [S81.ind, Equiv.apply_eq_iff_eq]

theorem nEqs_perm (π π' : Equiv.Perm (Fin 8)) {x : S81.Data} (h : S81.NEqs x) :
    S81.NEqs (Data.perm π π' x) := by
  obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13⟩ := h
  have R : ∀ F : Fin 8 → ℤ, ∑ i, F (π.symm i) = ∑ i, F i := fun F => Equiv.sum_comp _ F
  have C : ∀ F : Fin 8 → ℤ, ∑ j, F (π'.symm j) = ∑ j, F j := fun F => Equiv.sum_comp _ F
  refine ⟨fun i j => h1 _ _, fun i => h2 _, fun j => h3 _, fun t c => ?_, fun c => ?_,
    fun c c' hcc => ?_, fun d c => ?_, fun c => ?_, fun c c' hcc => ?_, fun i d => ?_,
    fun i => ?_, fun i c => ?_, fun i i' s hii => ?_⟩ <;> dsimp only [Data.perm]
  · rw [R (fun i => (x.κ i (c - t) : ℤ))]; exact h4 t c
  · rw [Finset.sum_congr rfl fun t _ => R (fun i => (x.κ i (c - t) : ℤ) ^ 2)]; exact h5 c
  · rw [Finset.sum_congr rfl fun t _ => R (fun i => (x.κ i (c - t) : ℤ) * x.κ i (c' - t))]
    exact h6 c c' hcc
  · rw [C (fun j => (x.η j (c - d) : ℤ))]; exact h7 d c
  · rw [Finset.sum_congr rfl fun d _ => C (fun j => (x.η j (c - d) : ℤ) ^ 2)]; exact h8 c
  · rw [Finset.sum_congr rfl fun d _ => C (fun j => (x.η j (c - d) : ℤ) * x.η j (c' - d))]
    exact h9 c c' hcc
  · rw [C (fun j => (x.b (π.symm i) j d : ℤ))]; exact h10 _ _
  · rw [C (fun j => ∑ d, (x.b (π.symm i) j d : ℤ) ^ 2)]; exact h11 _
  · rw [C (fun j => ∑ d, (x.b (π.symm i) j d : ℤ) * x.η j (c - d))]; exact h12 _ _
  · rw [C (fun j => ∑ d, (x.b (π.symm i) j d : ℤ) * x.b (π.symm i') j (d - s))]
    exact h13 _ _ _ fun he => hii (π.symm.injective he)

theorem lift_perm (π π' : Equiv.Perm (Fin 8)) {x : S81.Data} (h : S81.Lift x) :
    S81.Lift (Data.perm π π' x) := by
  refine ⟨fun i j d => h.1 _ _ _, fun s i i' => ?_⟩
  have hU : ∀ i j, S81.U (Data.perm π π' x) s i j = S81.U x s (π.symm i) (π'.symm j) :=
    fun _ _ => rfl
  simp only [hU]
  rw [Equiv.sum_comp π'.symm (fun j => S81.U x s (π.symm i) j * star (S81.U x s (π.symm i') j)),
    h.2]
  simp only [Equiv.apply_eq_iff_eq]

/-- **Renumbering** the regular orbits preserves the finite system of Section 5. -/
theorem system_perm_iff (π π' : Equiv.Perm (Fin 8)) (x : S81.Data) :
    S81.System (Data.perm π π' x) ↔ S81.System x := by
  have key : ∀ (π π' : Equiv.Perm (Fin 8)) (x : S81.Data), S81.System x →
      S81.System (Data.perm π π' x) := fun π π' x h =>
    ⟨orbitEqs_perm π π' h.1, nEqs_perm π π' h.2.1, lift_perm π π' h.2.2⟩
  refine ⟨fun h => ?_, key π π' x⟩
  have := key π.symm π'.symm _ h
  rwa [Data.perm_perm] at this

end Order26.Moves81
