import Order26.S81

/-!
# Lemma 5.4: block-circulant matrices over `ℤ₃`

For `x : ι → κ → ZMod 3 → ℂ` let `𝐗((i, t), (j, d)) = x_ij(d - t)` (a `3 × 3` block-circulant
matrix) and `U_s(i, j) = ∑_d x_ij(d) ω^{sd}`, `ω = e^{2πi/3}`. Then
`𝐗 𝐗^* = N I` if and only if `U_s U_s^* = N I` for `s = 0, 1, 2` (`lemma_5_4`).

`S81.U` is `U_s` for `x_ij(d) = ∑_e c_ij(d, e) ω^e` (`U_eq`), so the condition in `S81.Lift` is
equivalent to `𝐗 𝐗^* = 26 I` for the `24 × 24` matrix `𝐗` of Lemma 5.3 (`lift_iff`).
-/

open Finset

namespace Order26.Circulant

open S81 (ω)

lemma omega_prim : IsPrimitiveRoot ω 3 := by
  have h := Complex.isPrimitiveRoot_exp 3 (by norm_num)
  simpa [ω] using h

lemma omega_cube : ω ^ 3 = 1 := omega_prim.pow_eq_one

lemma omega_sum : 1 + ω + ω ^ 2 = 0 := by
  have h := omega_prim.geom_sum_eq_zero (by norm_num : 1 < 3)
  simpa [Finset.sum_range_succ] using h

lemma star_omega : star ω = ω ^ 2 := by
  have h1 : star ω = ω⁻¹ := by
    unfold ω
    rw [← Complex.exp_neg]
    change (starRingEnd ℂ) _ = _
    rw [← Complex.exp_conj]
    congr 1
    rw [map_div₀, map_mul, map_mul, Complex.conj_ofReal, Complex.conj_I, map_ofNat, map_ofNat]
    ring
  rw [h1]
  apply inv_eq_of_mul_eq_one_right
  rw [← pow_succ', omega_cube]

lemma omega_pow_congr {a b : ℕ} (h : a % 3 = b % 3) : ω ^ a = ω ^ b := by
  rw [← Nat.div_add_mod a 3, ← Nat.div_add_mod b 3, pow_add, pow_add, pow_mul, pow_mul,
    omega_cube, one_pow, one_pow, h]

lemma star_omega_pow (k : ℕ) : star (ω ^ k) = ω ^ (2 * k) := by
  rw [star_pow, star_omega, ← pow_mul]

lemma sum3 (f : ZMod 3 → ℂ) : ∑ d, f d = f 0 + f 1 + f 2 := Fin.sum_univ_three f

variable {ι κ : Type*} [Fintype ι] [Fintype κ] (x : ι → κ → ZMod 3 → ℂ)

/-- The block-circulant matrix `𝐗((i, t), (j, d)) = x_ij(d - t)`. -/
def bigX (a : ι × ZMod 3) (b : κ × ZMod 3) : ℂ := x a.1 b.1 (b.2 - a.2)

/-- `U_s(i, j) = ∑_d x_ij(d) ω^{sd}`. -/
noncomputable def Us (s : ZMod 3) (i : ι) (j : κ) : ℂ := ∑ d, x i j d * ω ^ (s.val * d.val)

/-- `c_{ii'}(u) = ∑_j ∑_d x_ij(d) conj x_{i'j}(d + u)`. -/
noncomputable def cc (i i' : ι) (u : ZMod 3) : ℂ := ∑ j, ∑ d, x i j d * star (x i' j (d + u))

lemma bigX_gram (i i' : ι) (t t' : ZMod 3) :
    ∑ b, bigX x (i, t) b * star (bigX x (i', t') b) = cc x i i' (t - t') := by
  unfold bigX cc
  rw [Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun j _ => ?_
  refine Fintype.sum_equiv (Equiv.addRight (-t)) _ _ fun d => ?_
  simp only [Equiv.coe_addRight]
  congr 3 <;> ring

lemma coef (s d u : ZMod 3) :
    ω ^ (s.val * d.val) * star (ω ^ (s.val * (d + u).val)) = ω ^ (2 * s.val * u.val) := by
  rw [star_omega_pow, ← pow_add]
  apply omega_pow_congr
  fin_cases s <;> fin_cases d <;> fin_cases u <;> rfl

lemma Us_gram (s : ZMod 3) (i i' : ι) :
    ∑ j, Us x s i j * star (Us x s i' j) = ∑ u, ω ^ (2 * s.val * u.val) * cc x i i' u := by
  have h1 : ∀ j, Us x s i j * star (Us x s i' j) =
      ∑ d, ∑ u, ω ^ (2 * s.val * u.val) * (x i j d * star (x i' j (d + u))) := by
    intro j
    unfold Us
    rw [star_sum, Finset.sum_mul_sum]
    refine Finset.sum_congr rfl fun d _ => ?_
    refine (Fintype.sum_equiv (Equiv.addLeft d) _ _ fun u => ?_).symm
    simp only [Equiv.coe_addLeft]
    rw [star_mul', ← coef s d u]
    ring
  simp_rw [h1]
  unfold cc
  simp_rw [Finset.mul_sum]
  rw [Finset.sum_congr rfl (fun j _ => Finset.sum_comm), Finset.sum_comm]

/-- **Lemma 5.4** (the equivalence): `𝐗 𝐗^* = N I` iff `U_s U_s^* = N I` for `s = 0, 1, 2`. -/
theorem lemma_5_4 [DecidableEq ι] (N : ℂ) :
    (∀ a a' : ι × ZMod 3, ∑ b, bigX x a b * star (bigX x a' b) = if a = a' then N else 0) ↔
      (∀ (s : ZMod 3) (i i' : ι), ∑ j, Us x s i j * star (Us x s i' j) = if i = i' then N else 0) := by
  -- both sides say: `c_{ii'}(0) = N δ`, `c_{ii'}(1) = c_{ii'}(2) = 0`
  have key : ∀ i i' : ι, ((∀ t t' : ZMod 3, cc x i i' (t - t') = if (i, t) = (i', t') then N else 0) ↔
      (∀ s : ZMod 3, ∑ u, ω ^ (2 * s.val * u.val) * cc x i i' u = if i = i' then N else 0)) := by
    intro i i'
    set A : ℂ := if i = i' then N else 0 with hA
    have hpair : ∀ t t' : ZMod 3, (if (i, t) = (i', t') then N else 0) = if t = t' then A else 0 := by
      intro t t'
      by_cases hi : i = i' <;> by_cases ht : t = t' <;> simp [hi, ht, hA]
    simp_rw [hpair]
    have hω := omega_sum
    have hω3 := omega_cube
    constructor
    · intro h s
      have c0 : cc x i i' 0 = A := by
        have := h 0 0; rw [if_pos rfl, sub_zero] at this; exact this
      have c1 : cc x i i' 1 = 0 := by
        have := h 1 0; rw [if_neg (by decide), sub_zero] at this; exact this
      have c2 : cc x i i' 2 = 0 := by
        have := h 2 0; rw [if_neg (by decide), sub_zero] at this; exact this
      rw [sum3, c0, c1, c2]
      simp
    · intro h t t'
      have E0 := h 0
      have E1 := h 1
      have E2 := h 2
      rw [sum3] at E0 E1 E2
      simp only [ZMod.val_zero, ZMod.val_one, mul_zero, zero_mul, pow_zero, one_mul,
        mul_one] at E0 E1 E2
      have v2 : (2 : ZMod 3).val = 2 := rfl
      simp only [v2] at E1 E2
      norm_num at E0 E1 E2
      -- E0 : c0 + c1 + c2 = A, E1 : c0 + ω² c1 + ω⁴ c2 = A, E2 : c0 + ω⁴ c1 + ω⁸ c2 = A
      have h4 : ω ^ 4 = ω := by rw [pow_succ, hω3, one_mul]
      have h8 : ω ^ 8 = ω ^ 2 := by
        rw [show (8 : ℕ) = 3 + 3 + 2 by rfl, pow_add, pow_add, hω3, one_mul, one_mul]
      rw [h4] at E1
      rw [h4, h8] at E2
      set c0 := cc x i i' 0
      set c1 := cc x i i' 1
      set c2 := cc x i i' 2
      have r0 : c0 = A := by
        linear_combination (E0 + E1 + E2) / 3 - (c1 + c2) / 3 * hω
      have r1 : c1 = 0 := by
        linear_combination (E0 + ω * E1 + ω ^ 2 * E2) / 3 - (c0 - A + c2) / 3 * hω -
          (2 * c1 + ω * c2) / 3 * hω3
      have r2 : c2 = 0 := by
        linear_combination (E0 + ω ^ 2 * E1 + ω * E2) / 3 - (c0 - A + c1) / 3 * hω -
          (ω * c1 + 2 * c2) / 3 * hω3
      have hu : ∀ u : ZMod 3, cc x i i' u = if u = 0 then A else 0 := by
        intro u
        have h3 : u = 0 ∨ u = 1 ∨ u = 2 := by revert u; decide
        rcases h3 with rfl | rfl | rfl
        · rw [if_pos rfl]; exact r0
        · rw [if_neg (by decide)]; exact r1
        · rw [if_neg (by decide)]; exact r2
      rw [hu]
      by_cases htt : t = t'
      · rw [if_pos (sub_eq_zero.2 htt), if_pos htt]
      · rw [if_neg (fun h' => htt (sub_eq_zero.1 h')), if_neg htt]
  constructor
  · intro h s i i'
    rw [Us_gram]
    refine (key i i').1 (fun t t' => ?_) s
    rw [← bigX_gram]
    exact h (i, t) (i', t')
  · rintro h ⟨i, t⟩ ⟨i', t'⟩
    rw [bigX_gram]
    refine (key i i').2 (fun s => ?_) t t'
    rw [← Us_gram]
    exact h s i i'

/-- `S81.U` is `U_s` for `x_ij(d) = ∑_e c_ij(d, e) ω^e`. -/
lemma U_eq (y : S81.Data) (s : ZMod 3) (i j : Fin 8) :
    S81.U y s i j = Us (fun i j d => ∑ e, (y.cl i j d e : ℂ) * ω ^ e.val) s i j := by
  unfold S81.U Us
  refine Finset.sum_congr rfl fun d _ => ?_
  rw [Finset.sum_mul]
  refine Finset.sum_congr rfl fun e _ => ?_
  rw [pow_add, mul_assoc]

/-- **Lemma 5.4 for `S81.Lift`**: the unitary condition of a `Φ`-lift is equivalent to
`𝐗 𝐗^* = 26 I` for the `24 × 24` block-circulant matrix `𝐗` with entries
`x_ij(d - t)`, `x_ij(d) = ∑_e c_ij(d, e) ω^e`. -/
theorem lift_iff (y : S81.Data) :
    (∀ s i i', ∑ j, S81.U y s i j * star (S81.U y s i' j) = if i = i' then (26 : ℂ) else 0) ↔
      ∀ a a' : Fin 8 × ZMod 3,
        ∑ b, bigX (fun i j d => ∑ e, (y.cl i j d e : ℂ) * ω ^ e.val) a b *
          star (bigX (fun i j d => ∑ e, (y.cl i j d e : ℂ) * ω ^ e.val) a' b) =
          if a = a' then 26 else 0 := by
  rw [lemma_5_4]
  simp only [U_eq]

end Order26.Circulant
