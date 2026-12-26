import Mathlib

/-!
# Section 5: the finite problem for collineation groups of order 81

This file contains no geometry. It states the finite system of Section 5 of the paper whose
unsolvability is the content of Computations 1–3:

* `OrbitEqs`: the equations of Section 5.1 for the orbit matrix `(a₀, c, w, A)` of `S`
  (Computation 1, `orbmat3.py`);
* `NEqs`: the equations of Lemma 5.2 for the `N`-matrix `(κ, η, b)`, exactly those imposed by
  `z3sym.py` (Computation 2): Lemma 5.2 (3), the equations of Lemma 5.2 (2) for the regular point
  orbits of type `0` and between `R_i^0` and `R_{i'}^s` (`i ≠ i'`), and the equations for `κ`
  and `η`;
* `Lift`: a `Φ`-lift (Lemma 5.4): non-negative integers `c_ij(d, e)` with `∑_e c_ij(d, e) = b_ij(d)`
  and `U_s U_s^* = 26 I` for `s = 0, 1, 2` (Computation 3, `k3x5`).

Indices: `i, j : Fin 8` (the regular `S`-orbits `R_i`, `T_j`), `c, d, e, s, t : ZMod 3`.
The type is `cyc = false` (type none, `a₀ = 2`, `e = 0`) or `cyc = true` (type cycle, `a₀ = 5`,
`e(c, d) = [d = c + 1]`). With `R_i^t = σ^t R_i^0` and `T_j^d = σ^d T_j^0`:
`m(R_i^t, T_j^d) = b_ij(d - t)`, `k_c(R_i^t) = κ_i(c - t)`, `y_c(T_j^d) = η_j(c - d)`.
-/

open Finset

namespace Order26.S81

/-- `e(c, d)` of Lemma 5.2 (1). -/
def eps (cyc : Bool) (c d : ZMod 3) : ℤ := if cyc = true ∧ d = c + 1 then 1 else 0

/-- `a₀` of Lemma 5.1 (4) for the two types of Lemma 5.2 (1). -/
def a0 (cyc : Bool) : ℤ := if cyc = true then 5 else 2

/-- `[p]` as an integer. -/
def ind (p : Prop) [Decidable p] : ℤ := if p then 1 else 0

/-- The data of Section 5: the type, the orbit matrix of `S`, the `N`-matrix and a `Φ`-lift. -/
structure Data where
  cyc : Bool
  c : Fin 8 → ℕ
  w : Fin 8 → ℕ
  A : Fin 8 → Fin 8 → ℕ
  κ : Fin 8 → ZMod 3 → ℕ
  η : Fin 8 → ZMod 3 → ℕ
  b : Fin 8 → Fin 8 → ZMod 3 → ℕ
  cl : Fin 8 → Fin 8 → ZMod 3 → ZMod 3 → ℕ

/-- **Section 5.1** (Computation 1): the orbit equations of `S`, rows and columns. -/
def OrbitEqs (x : Data) : Prop :=
  3 * ∑ i, (x.c i : ℤ) = 26 - a0 x.cyc ∧
  3 * ∑ i, (x.c i : ℤ) ^ 2 = 52 - a0 x.cyc ^ 2 ∧
  (∀ i, (x.c i : ℤ) + ∑ j, (x.A i j : ℤ) = 26) ∧
  (∀ i, ∑ j, (x.A i j : ℤ) * x.w j = 26 - a0 x.cyc * x.c i) ∧
  (∀ i k, ∑ j, (x.A i j : ℤ) * x.A k j = 78 + 26 * ind (i = k) - 3 * x.c i * x.c k) ∧
  3 * ∑ j, (x.w j : ℤ) = 26 - a0 x.cyc ∧
  3 * ∑ j, (x.w j : ℤ) ^ 2 = 52 - a0 x.cyc ^ 2 ∧
  (∀ j, (x.w j : ℤ) + ∑ i, (x.A i j : ℤ) = 26) ∧
  (∀ j, ∑ i, (x.A i j : ℤ) * x.c i = 26 - a0 x.cyc * x.w j) ∧
  (∀ j l, ∑ i, (x.A i j : ℤ) * x.A i l = 78 + 26 * ind (j = l) - 3 * x.w j * x.w l)

/-- **Lemma 5.2** (Computation 2): the equations for the `N`-matrix imposed by `z3sym.py`. -/
def NEqs (x : Data) : Prop :=
  -- Lemma 5.2 (3): the splittings
  (∀ i j, ∑ d, x.b i j d = x.A i j) ∧
  (∀ i, ∑ c, x.κ i c = x.c i) ∧
  (∀ j, ∑ c, x.η j c = x.w j) ∧
  -- Lemma 5.2 (2), last line, for `k` and dually for `y`
  (∀ t c, ∑ i, (x.κ i (c - t) : ℤ) = 3 - ind (t = c) - eps x.cyc c t) ∧
  (∀ c, ∑ t, ∑ i, (x.κ i (c - t) : ℤ) ^ 2 = 10 - 3 * ∑ d, eps x.cyc c d) ∧
  (∀ c c', c ≠ c' → ∑ t, ∑ i, (x.κ i (c - t) : ℤ) * x.κ i (c' - t) =
      3 - 2 * (eps x.cyc c c' + eps x.cyc c' c)) ∧
  (∀ d c, ∑ j, (x.η j (c - d) : ℤ) = 3 - ind (d = c) - eps x.cyc d c) ∧
  (∀ c, ∑ d, ∑ j, (x.η j (c - d) : ℤ) ^ 2 = 10 - 3 * ∑ d, eps x.cyc d c) ∧
  (∀ c c', c ≠ c' → ∑ d, ∑ j, (x.η j (c - d) : ℤ) * x.η j (c' - d) =
      3 - 2 * (eps x.cyc c c' + eps x.cyc c' c)) ∧
  -- Lemma 5.2 (2), first three lines, for the point orbits `R_i^0` of type `0`
  (∀ i d, ∑ j, (x.b i j d : ℤ) = 9 - ind (0 = d) - x.κ i d) ∧
  (∀ i, ∑ j, ∑ d, (x.b i j d : ℤ) ^ 2 = 50 - 3 * ∑ c, (x.κ i c : ℤ) ^ 2) ∧
  (∀ i c, ∑ j, ∑ d, (x.b i j d : ℤ) * x.η j (c - d) =
      9 - ind (0 = c) - 2 * x.κ i c - 3 * ∑ c', eps x.cyc c' c * x.κ i c') ∧
  (∀ i i' s, i ≠ i' → ∑ j, ∑ d, (x.b i j d : ℤ) * x.b i' j (d - s) =
      27 - 3 * ind (s = 0) - 3 * ∑ c, (x.κ i c : ℤ) * x.κ i' (c - s))

/-- `ω = e^{2πi/3}`. -/
noncomputable def ω : ℂ := Complex.exp (2 * Real.pi * Complex.I / 3)

/-- `U_s(i, j) = ∑_d x_ij(d) ω^{sd}`, `x_ij(d) = ∑_e c_ij(d, e) ω^e` (Lemma 5.4). -/
noncomputable def U (x : Data) (s : ZMod 3) (i j : Fin 8) : ℂ :=
  ∑ d, ∑ e, (x.cl i j d e : ℂ) * ω ^ (e.val + s.val * d.val)

/-- **A `Φ`-lift** of the `N`-matrix `b` (Lemma 5.4). -/
def Lift (x : Data) : Prop :=
  (∀ i j d, ∑ e, x.cl i j d e = x.b i j d) ∧
  ∀ s i i', ∑ j, U x s i j * star (U x s i' j) = if i = i' then 26 else 0

/-- The whole finite system of Section 5. -/
def System (x : Data) : Prop := OrbitEqs x ∧ NEqs x ∧ Lift x

end Order26.S81
