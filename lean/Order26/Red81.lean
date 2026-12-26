import Order26.Dual81
import Order26.Rep75

/-!
# `Reduction81'''`: the order-81 hand hypothesis with the proved parts of Lemma 5.1 as input

`Reduction81'''` is `Reduction81''` where the hand argument may also use Lemma 5.1 (3)
(`Phi81.lean`: `|[S,S]| = 9`, Fano cosets, `N`) and Lemma 5.1 (4) for lines and `a₀`
(`Dual81.lean`). `reduction81''_of'''` derives `Reduction81''`; `theorem_1_5''''` is Theorem 1.5
from `hC`, `Reduction81'''`, `Computation81`, `Computation75`.
-/

open Finset
open scoped Classical

namespace Order26

variable {P L : Type*} [Fintype P] [Fintype L] {pl : ProjectivePlane P L 26}

open Collineation

/-- The order-`81` hand hypothesis, receiving all proved facts of Lemma 5.1 as input. -/
def Reduction81''' (pl : ProjectivePlane P L 26) : Prop :=
  ∀ S : Subgroup (Collineation pl), Nat.card S = 81 → ∀ z c a, S81Frame S z c a →
    (∀ g ∈ S, (∀ h ∈ S, Commute g h) → g ∈ Subgroup.zpowers z) →
    (univ.filter fun v => v ∈ S ∧ v.IsFano).card = 18 →
    (Omega pl S c a).card = 27 →
    (∀ q ∈ Omega pl S c a, ∀ q' ∈ Omega pl S c a, ∃ h ∈ S, h.toP q = q') →
    (∀ q ∈ offPL pl c a, q ∉ Omega pl S c a → S ⊓ stab pl q = ⊥) →
    -- Lemma 5.1 (3)
    Nat.card (commutator S) = 9 →
    (∀ v (hvS : v ∈ S), v.IsFano → (⟨v, hvS⟩ : S) ∉ commutator S) →
    (∀ x (hxS : x ∈ S), orderOf x = 3 → x.IsFano → ∀ v (hvS : v ∈ S), v.IsFano →
      (⟨v, hvS⟩ : S) * (⟨x, hxS⟩ : S)⁻¹ ∈ commutator S ∨
        (⟨v, hvS⟩ : S) * (⟨x, hxS⟩ : S) ∈ commutator S) →
    (∀ x (hxS : x ∈ S), orderOf x = 3 → x.IsFano →
      ∃ N : Subgroup S, N.Normal ∧ Nat.card N = 27 ∧ commutator S ≤ N ∧
        ∀ v (hvS : v ∈ S), v.IsFano → (⟨v, hvS⟩ : S) ∈ N) →
    -- Lemma 5.1 (4), lines and `a₀`
    (∀ m, pl.inc c m → m ≠ a → ((Omega pl S c a).filter fun q => pl.inc q m).card = 1) →
    (Lambda pl S c a).card = 27 →
    (∀ m ∈ Lambda pl S c a, ∀ m' ∈ Lambda pl S c a, ∃ h ∈ S, h.toL m = m') →
    (∀ m ∈ offPL' pl c a, m ∉ Lambda pl S c a → S ⊓ stabL pl m = ⊥) →
    (∀ R, pl.inc R a → ((Lambda pl S c a).filter fun m => pl.inc R m).card = 1) →
    (∀ f ∈ Lambda pl S c a, ((Omega pl S c a).filter fun q => pl.inc q f).card % 3 = 2) →
    ∃ x : S81.Data, S81.OrbitEqs x ∧ S81.NEqs x ∧
      ∃ cf : Fin 8 × ZMod 3 → Fin 8 × ZMod 3 → ZMod 3 → ℕ,
        (∀ i t j d e, cf (i, t + 1) (j, d + 1) e = cf (i, t) (j, d) e) ∧
        (∀ i j d, ∑ e, cf (i, 0) (j, d) e = x.b i j d) ∧
        ∀ a a' : Fin 8 × ZMod 3, ∑ b, (∑ e, (cf a b e : ℂ) * S81.ω ^ e.val) *
          star (∑ e, (cf a' b e : ℂ) * S81.ω ^ e.val) = if a = a' then 26 else 0

theorem reduction81''_of''' (h : Reduction81''' pl) : Reduction81'' pl :=
  fun S hS z c a hF h1 h2 h3 h4 h5 => h S hS z c a hF h1 h2 h3 h4 h5
    (card_commutator hF hS)
    (fun v hvS hvF => by
      obtain ⟨x, hxS, hx3, hxF, -⟩ := exists_fano hF
      exact fano_not_mem_commutator hF hS hxS hx3 hxF hvS hvF)
    (fun x hxS hx3 hxF v hvS hvF => fano_coset hF hxS hx3 hxF hvS hvF)
    (fun x hxS hx3 hxF => exists_N hF hS hxS hx3 hxF)
    (fun m hcm hma => omega_on_pencil hF hcm hma)
    (card_lambda hF)
    (fun m hm m' hm' => lambda_orbit hF hS hm hm')
    (regular_lines hF).2
    (fun R hR => lambda_on_point hF hR)
    (fun f hf => a0_mod3 hF hf)

/-- **Theorem 1.5** from Cigić's results, the two computations and `Reduction81'''`. -/
theorem theorem_1_5'''' (hC : Cigic pl) (hR81 : Reduction81''' pl) (hc81 : Computation81)
    (hc75 : Computation75) :
    (∃ a ≤ 3, Nat.card (Collineation pl) = 3 ^ a) ∨
      Nat.card (Collineation pl) = 5 ∨ Nat.card (Collineation pl) = 25 ∨
      Nat.card (Collineation pl) = 13 ∨
      (Nat.card (Collineation pl) = 15 ∧ IsCyclic (Collineation pl)) ∨
      (Nat.card (Collineation pl) = 39 ∧ ¬ ∀ x y : Collineation pl, Commute x y) ∨
      (Nat.card (Collineation pl) = 75 ∧ (¬ ∀ x y : Collineation pl, Commute x y) ∧
        ∀ ρ : Collineation pl, orderOf ρ = 3 → ¬ IsTypeA7 ⊤ ρ) :=
  theorem_1_5''' hC (reduction81''_of''' hR81) hc81 hc75

end Order26
