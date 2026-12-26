import Order26.Basic

/-!
# Equation (4.1): the orbit equations

For a point `p` and a set `O'` of points of a projective plane of order `n`,
`∑_{ℓ ∋ p} |ℓ ∩ O'| = |O'| + n [p ∈ O']` (`sum_card_inter`). Grouping the lines through `p` into
classes `Λ` (e.g. the line orbits of a group) on which `|ℓ ∩ O'| = a(O', Λ)` is constant gives
equation (4.1) of the paper: `∑_Λ b(p, Λ) a(O', Λ) = |O'| + n [p ∈ O']`, where `b(p, Λ)` is the
number of lines of `Λ` through `p` (`orbit_equation`). For a point orbit `O ∋ p` and a group
action, `[p ∈ O'] = [O = O']` for orbits `O'`. The dual statements follow by applying these to the
dual plane.
-/

open Finset
open scoped Classical

namespace Order26.ProjectivePlane

variable {P L : Type*} [Fintype P] [Fintype L] {n : ℕ} (pl : ProjectivePlane P L n)

/-- `∑_{ℓ ∋ p} |ℓ ∩ O'| = |O'| + n [p ∈ O']`. -/
theorem sum_card_inter (p : P) (O' : Finset P) :
    ∑ ℓ ∈ univ.filter (fun ℓ => pl.inc p ℓ), (O'.filter fun q => pl.inc q ℓ).card =
      O'.card + if p ∈ O' then n else 0 := by
  have h1 : ∑ ℓ ∈ univ.filter (fun ℓ => pl.inc p ℓ), (O'.filter fun q => pl.inc q ℓ).card =
      ∑ q ∈ O', (univ.filter fun ℓ => pl.inc p ℓ ∧ pl.inc q ℓ).card := by
    calc ∑ ℓ ∈ univ.filter (fun ℓ => pl.inc p ℓ), (O'.filter fun q => pl.inc q ℓ).card
        = ∑ ℓ, ∑ q ∈ O', (if pl.inc p ℓ ∧ pl.inc q ℓ then 1 else 0) := by
          rw [Finset.sum_filter]
          refine Finset.sum_congr rfl fun ℓ _ => ?_
          rw [card_filter]
          by_cases hp : pl.inc p ℓ <;> simp [hp]
      _ = _ := by
          rw [Finset.sum_comm]
          simp_rw [card_filter]
  rw [h1]
  simp_rw [pl.card_lines_through]
  rw [Finset.sum_ite, Finset.sum_const, Finset.sum_const, smul_eq_mul, smul_eq_mul, mul_one]
  by_cases hp : p ∈ O'
  · have hf : O'.filter (fun q => p = q) = {p} := by
      ext q; simp only [mem_filter, mem_singleton]; constructor
      · rintro ⟨-, rfl⟩; rfl
      · rintro rfl; exact ⟨hp, rfl⟩
    have hf' : (O'.filter fun q => ¬ p = q).card = O'.card - 1 := by
      rw [Finset.filter_not, hf, Finset.card_sdiff_of_subset (by simpa using hp), Finset.card_singleton]
    rw [hf, hf', Finset.card_singleton, if_pos hp]
    have : 1 ≤ O'.card := Finset.card_pos.2 ⟨p, hp⟩
    omega
  · have hf : O'.filter (fun q => p = q) = ∅ := by
      ext q; simp only [mem_filter, Finset.notMem_empty, iff_false, not_and]
      rintro hq rfl; exact hp hq
    rw [hf, Finset.filter_not, hf, Finset.sdiff_empty, if_neg hp]
    simp

/-- **Equation (4.1).** If the lines are sorted into classes `cls ℓ` on each of which
`|ℓ ∩ O'| = a(cls ℓ)` is constant, then `∑_i b_i a_i = |O'| + n [p ∈ O']`, where `b_i` is the
number of lines of class `i` through `p`. -/
theorem orbit_equation {ι : Type*} [Fintype ι] (cls : L → ι) (a : ι → ℕ) (O' : Finset P)
    (ha : ∀ ℓ, (O'.filter fun q => pl.inc q ℓ).card = a (cls ℓ)) (p : P) :
    ∑ i, (univ.filter fun ℓ => pl.inc p ℓ ∧ cls ℓ = i).card * a i =
      O'.card + if p ∈ O' then n else 0 := by
  rw [← pl.sum_card_inter p O']
  rw [← Finset.sum_fiberwise (univ.filter fun ℓ => pl.inc p ℓ) cls]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Finset.card_eq_sum_ones, Finset.sum_mul, one_mul, Finset.filter_filter]
  refine Finset.sum_congr rfl fun ℓ hℓ => ?_
  rw [ha, (Finset.mem_filter.1 hℓ).2.2]

end Order26.ProjectivePlane
