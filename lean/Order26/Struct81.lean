import Order26.Orbit81
import Order26.Circulant
import Order26.Unitary

/-!
# Section 5.2 / Lemma 5.4: the subgroup `N`, the element `σ`, and the matrix `𝐗`

* Group theory in `S` (`|S| = 81`): cubes lie in `Φ = [S, S]`; `S = N ∪ Nσ ∪ Nσ²` for `σ ∉ N`;
  the index `eidx : N → ZMod 3` with `g ∈ Φ x^{eidx g}` is a homomorphism killing `Φ`, invariant
  under conjugation.
* `chi`: the character `g ↦ ω^{eidx g}` of `N` (trivial on `Φ`, `χ(x) = ω`).
* `X_unitary`: with `p_(i,t) = σ^t p_i`, `ℓ_(j,d) = σ^d ℓ_j` and
  `c_e(i,t; j,d) = #{g ∈ N : eidx g = e, σ^t p_i ∈ g σ^d ℓ_j}`, the matrix
  `𝐗 = ∑_e c_e ω^e` (24 × 24) satisfies `𝐗𝐗* = 26 I` and is invariant under the shift
  `(t, d) ↦ (t + 1, d + 1)` (Lemmas 5.3, 5.4).
* `sum_b`: `∑_d b_ij(d) = A_ij` (Lemma 5.2 (3), first equation).
-/

open Finset
open scoped Classical

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

namespace Order26

/-! ## Group theory -/

section group

variable {G : Type*} [Group G] [Finite G]

lemma pow_sub_mem {K : Subgroup G} {y : G} (h3 : y ^ 3 ∈ K) (hy : y ∉ K) {a b : ℕ} (ha : a < 3)
    (hb : b < 3) (h : y ^ a * (y ^ b)⁻¹ ∈ K) : a = b := by
  interval_cases a <;> interval_cases b
  · rfl
  · exact (hy (by simpa using K.inv_mem h)).elim
  · have h2 : y ^ 2 ∈ K := by simpa using K.inv_mem h
    exact (hy (by have := K.mul_mem h3 (K.inv_mem h2); convert this using 1; group)).elim
  · exact (hy (by simpa using h)).elim
  · rfl
  · exact (hy (by have := K.inv_mem h; convert this using 1; group)).elim
  · have h2 : y ^ 2 ∈ K := by simpa using h
    exact (hy (by have := K.mul_mem h3 (K.inv_mem h2); convert this using 1; group)).elim
  · exact (hy (by convert h using 1; group)).elim
  · rfl

/-- In a non-cyclic group of order `81` with `|[G, G]| = 9`, every cube lies in `[G, G]`. -/
lemma cube_mem_commutator (h81 : Nat.card G = 81) (hnc : ¬ IsCyclic G)
    (h9 : Nat.card (commutator G) = 9) (s : G) : s ^ 3 ∈ commutator G := by
  have : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩
  have key : ∀ M : Subgroup G, Nat.card M = 3 ^ 3 → commutator G ≤ M ∧ s ^ 3 ∈ M := by
    intro M hM
    have hidx : M.index = 3 := by
      have := M.card_mul_index
      rw [hM, h81] at this
      omega
    have hq : Nat.card (G ⧸ M) = 3 := hidx
    haveI : M.Normal := Subgroup.normal_of_index_eq_minFac_card (by rw [hidx, h81]; norm_num)
    haveI : IsCyclic (G ⧸ M) := isCyclic_of_prime_card hq
    refine ⟨?_, ?_⟩
    · rw [commutator, Subgroup.commutator_le]
      intro g _ h _
      rw [← QuotientGroup.eq_one_iff]
      obtain ⟨gen, hgen⟩ := IsCyclic.exists_generator (α := G ⧸ M)
      obtain ⟨i, hi⟩ := Subgroup.mem_zpowers_iff.1 (hgen (g : G ⧸ M))
      obtain ⟨j, hj⟩ := Subgroup.mem_zpowers_iff.1 (hgen (h : G ⧸ M))
      rw [commutatorElement_def, QuotientGroup.mk_mul, QuotientGroup.mk_mul, QuotientGroup.mk_mul,
        QuotientGroup.mk_inv, QuotientGroup.mk_inv, ← hi, ← hj]
      group
    · rw [← QuotientGroup.eq_one_iff, QuotientGroup.mk_pow, ← hq]
      exact pow_card_eq_one'
  obtain ⟨M1, hM1⟩ := Sylow.exists_subgroup_card_pow_prime 3 (n := 3) (G := G)
    (by rw [h81]; norm_num)
  obtain ⟨g, hg⟩ : ∃ g, g ∉ M1 := by
    by_contra h
    push Not at h
    have : M1 = ⊤ := eq_top_iff.2 fun g _ => h g
    rw [this, Subgroup.card_top, h81] at hM1
    norm_num at hM1
  have hog : orderOf g ∣ 3 ^ 3 := by
    have hd : orderOf g ∣ 3 ^ 4 := by
      rw [show (3 : ℕ) ^ 4 = 81 by norm_num, ← h81]
      exact orderOf_dvd_natCard g
    obtain ⟨k, hk, hkd⟩ := (Nat.dvd_prime_pow Nat.prime_three).1 hd
    have hk4 : k ≠ 4 := by
      rintro rfl
      exact hnc (isCyclic_of_orderOf_eq_card g (by rw [hkd, h81]; norm_num))
    rw [hkd]
    exact pow_dvd_pow 3 (by omega)
  obtain ⟨M2, hM2, hgM2, -⟩ := Sylow.exists_subgroup_card_pow_prime_le_le Nat.prime_three
    (n := 3) (H := Subgroup.zpowers g) (L := ⊤) (by rw [Nat.card_zpowers]; exact hog)
    (by rw [Subgroup.card_top, h81]; norm_num) le_top
  have hne : M1 ≠ M2 := fun h => hg (h ▸ hgM2 (Subgroup.mem_zpowers g))
  have hle : commutator G ≤ M1 ⊓ M2 := le_inf (key M1 hM1).1 (key M2 hM2).1
  have hI : Nat.card (M1 ⊓ M2 : Subgroup G) ≤ 9 := by
    have hd : Nat.card (M1 ⊓ M2 : Subgroup G) ∣ 3 ^ 3 := by
      rw [← hM1]; exact Subgroup.card_dvd_of_le inf_le_left
    obtain ⟨k, hk, hkd⟩ := (Nat.dvd_prime_pow Nat.prime_three).1 hd
    have hk3 : k ≠ 3 := by
      rintro rfl
      have e1 : M1 ⊓ M2 = M1 := Subgroup.eq_of_le_of_card_ge inf_le_left (by rw [hkd, hM1])
      have h12 : M1 ≤ M2 := e1 ▸ inf_le_right
      exact hne (Subgroup.eq_of_le_of_card_ge h12 (by rw [hM1, hM2]))
    rw [hkd]
    calc 3 ^ k ≤ 3 ^ 2 := Nat.pow_le_pow_right (by norm_num) (by omega)
      _ = 9 := by norm_num
  have heq : commutator G = M1 ⊓ M2 := Subgroup.eq_of_le_of_card_ge hle (by rw [h9]; exact hI)
  rw [heq]
  exact Subgroup.mem_inf.2 ⟨(key M1 hM1).2, (key M2 hM2).2⟩

/-- `G = N ∪ Nσ ∪ Nσ²` for a normal subgroup `N` of index `3` and `σ ∉ N`. -/
lemma exists_coset (h81 : Nat.card G = 81) {N : Subgroup G} [N.Normal] (hN : Nat.card N = 27)
    {σ : G} (hσ : σ ∉ N) (s : G) : ∃ d : ℕ, d < 3 ∧ s * (σ ^ d)⁻¹ ∈ N := by
  have : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩
  have hq : Nat.card (G ⧸ N) = 3 := by
    have := N.card_mul_index
    rw [hN, h81] at this
    show N.index = 3
    omega
  have hne : (σ : G ⧸ N) ≠ 1 := fun h => hσ ((QuotientGroup.eq_one_iff σ).1 h)
  have htop := zpowers_eq_top_of_prime_card hq hne
  have hmem : (s : G ⧸ N) ∈ Subgroup.zpowers (σ : G ⧸ N) := htop ▸ Subgroup.mem_top _
  obtain ⟨k, hk⟩ := Submonoid.mem_powers_iff _ _ |>.1 (mem_powers_iff_mem_zpowers.2 hmem)
  have h3 : ((σ : G ⧸ N)) ^ 3 = 1 := by rw [← hq]; exact pow_card_eq_one'
  refine ⟨k % 3, Nat.mod_lt _ (by norm_num), ?_⟩
  rw [← QuotientGroup.eq_one_iff, QuotientGroup.mk_mul, QuotientGroup.mk_inv,
    QuotientGroup.mk_pow, pow_mod_eq_of_pow_eq_one h3, hk, mul_inv_cancel]


/-! ### The index `eidx`: `g ∈ D x^{eidx g}` -/

variable (D : Subgroup G) (x : G)

/-- The index `k ∈ ℤ/3` with `g ∈ D x^k` (`0` if there is none). -/
noncomputable def eidx (g : G) : ZMod 3 :=
  if h : ∃ k : ZMod 3, g * (x ^ k.val)⁻¹ ∈ D then Classical.choose h else 0

variable {D x}

lemma eidx_eq (hx3 : x ^ 3 = 1) (hxD : x ∉ D) {g : G} {k : ZMod 3} (h : g * (x ^ k.val)⁻¹ ∈ D) :
    eidx D x g = k := by
  have hex : ∃ k : ZMod 3, g * (x ^ k.val)⁻¹ ∈ D := ⟨k, h⟩
  unfold eidx
  rw [dif_pos hex]
  have h0 := Classical.choose_spec hex
  have h1 : x ^ (Classical.choose hex).val * (x ^ k.val)⁻¹ ∈ D := by
    have := D.mul_mem (D.inv_mem h0) h
    convert this using 1
    group
  exact ZMod.val_injective 3 (pow_sub_mem (by rw [hx3]; exact D.one_mem) hxD
    (ZMod.val_lt _) (ZMod.val_lt _) h1)

lemma eidx_spec (hx3 : x ^ 3 = 1) (hxD : x ∉ D) {g : G} (h : ∃ k : ℕ, g * (x ^ k)⁻¹ ∈ D) :
    g * (x ^ (eidx D x g).val)⁻¹ ∈ D := by
  obtain ⟨k, hk⟩ := h
  have e : x ^ ((k : ZMod 3).val) = x ^ k := by
    rw [ZMod.val_natCast, pow_mod_eq_of_pow_eq_one hx3]
  rw [eidx_eq hx3 hxD (k := (k : ZMod 3)) (by rwa [e]), e]
  exact hk

lemma eidx_mul [D.Normal] (hx3 : x ^ 3 = 1) (hxD : x ∉ D) {g h : G}
    (hg : ∃ k : ℕ, g * (x ^ k)⁻¹ ∈ D) (hh : ∃ k : ℕ, h * (x ^ k)⁻¹ ∈ D) :
    eidx D x (g * h) = eidx D x g + eidx D x h := by
  apply eidx_eq hx3 hxD
  have e : x ^ (eidx D x g + eidx D x h).val = x ^ (eidx D x g).val * x ^ (eidx D x h).val := by
    rw [ZMod.val_add, pow_mod_eq_of_pow_eq_one hx3, pow_add]
  rw [e]
  have hDn : D.Normal := inferInstance
  have := D.mul_mem (eidx_spec hx3 hxD hg)
    (hDn.conj_mem _ (eidx_spec hx3 hxD hh) (x ^ (eidx D x g).val))
  convert this using 1
  group

lemma eidx_of_mem (hx3 : x ^ 3 = 1) (hxD : x ∉ D) {d : G} (hd : d ∈ D) : eidx D x d = 0 :=
  eidx_eq hx3 hxD (by simpa using hd)

lemma eidx_x (hx3 : x ^ 3 = 1) (hxD : x ∉ D) : eidx D x x = 1 :=
  eidx_eq hx3 hxD (by
    rw [show (1 : ZMod 3).val = 1 from rfl, pow_one, mul_inv_cancel]; exact D.one_mem)

lemma mem_of_eidx_zero (hx3 : x ^ 3 = 1) (hxD : x ∉ D) {g : G}
    (hg : ∃ k : ℕ, g * (x ^ k)⁻¹ ∈ D) (h0 : eidx D x g = 0) : g ∈ D := by
  have := eidx_spec hx3 hxD hg
  rw [h0] at this
  simpa using this

lemma eidx_conj [D.Normal] (hx3 : x ^ 3 = 1) (hxD : x ∉ D) (hcomm : ∀ u v : G, u * v * u⁻¹ * v⁻¹ ∈ D)
    {g : G} (hg : ∃ k : ℕ, g * (x ^ k)⁻¹ ∈ D) (s : G) :
    eidx D x (s⁻¹ * g * s) = eidx D x g := by
  apply eidx_eq hx3 hxD
  have hDn : D.Normal := inferInstance
  have h1 := hDn.conj_mem _ (eidx_spec hx3 hxD hg) s⁻¹
  have h2 := hcomm s⁻¹ (x ^ (eidx D x g).val)
  have := D.mul_mem h1 h2
  convert this using 1
  group

end group

/-! ## The `N`-data -/

variable {P L : Type*} [Fintype P] [Fintype L] {pl : ProjectivePlane P L 26}

open Collineation

/-- A Fano element `x` and the normal subgroup `N = ⋃_k Φ x^k` of order `27` (`Φ = [S, S]`). -/
structure NData (S : Subgroup (Collineation pl)) where
  x : Collineation pl
  xS : x ∈ S
  x3 : orderOf x = 3
  xF : x.IsFano
  xD : (⟨x, xS⟩ : S) ∉ commutator S
  N : Subgroup S
  normal : N.Normal
  card : Nat.card N = 27
  DN : commutator S ≤ N
  fano : ∀ (v : Collineation pl) (hv : v ∈ S), v.IsFano → (⟨v, hv⟩ : S) ∈ N
  cover : ∀ g, g ∈ N ↔ ∃ k : ℕ, g * ((⟨x, xS⟩ : S) ^ k)⁻¹ ∈ commutator S

lemma comm_mem {S : Subgroup (Collineation pl)} (u v : S) : u * v * u⁻¹ * v⁻¹ ∈ commutator S := by
  have := Subgroup.commutator_mem_commutator (Subgroup.mem_top u) (Subgroup.mem_top v)
  rwa [commutatorElement_def] at this

lemma inc_move (h : Collineation pl) (q : P) (m : L) :
    pl.inc (h.toP q) m ↔ pl.inc q (h⁻¹.toL m) := by
  have := h.inc_iff q (h⁻¹.toL m)
  rwa [show h.toL (h⁻¹.toL m) = m by simp] at this

section ndata

variable {S : Subgroup (Collineation pl)} {z : Collineation pl} {c : P} {a : L}

lemma exists_ndata (hF : S81Frame S z c a) (hS : Nat.card S = 81) : Nonempty (NData S) := by
  obtain ⟨x, hxS, hx3, hxF, -⟩ := exists_fano hF
  obtain ⟨N, h1, h2, h3, h4, h5⟩ := exists_N' hF hS hxS hx3 hxF
  exact ⟨⟨x, hxS, hx3, hxF, fano_not_mem_commutator hF hS hxS hx3 hxF hxS hxF, N, h1, h2, h3, h4,
    h5⟩⟩

lemma cube_mem (hF : S81Frame S z c a) (hS : Nat.card S = 81) (s : S) :
    s ^ 3 ∈ commutator S :=
  cube_mem_commutator hS (not_cyclic hF hS) (card_commutator hF hS) s

namespace NData

variable (nd : NData S)

/-- `x` as an element of `S`. -/
def xs : S := ⟨nd.x, nd.xS⟩

lemma xs3 : nd.xs ^ 3 = 1 := by
  have : orderOf nd.xs = 3 := (Subgroup.orderOf_coe nd.xs).symm.trans nd.x3
  rw [← this]
  exact pow_orderOf_eq_one _

/-- `N` as a group of collineations. -/
def Nc : Subgroup (Collineation pl) := nd.N.map S.subtype

lemma mem_Nc {g : Collineation pl} : g ∈ nd.Nc ↔ ∃ h : g ∈ S, (⟨g, h⟩ : S) ∈ nd.N := by
  constructor
  · rintro ⟨s, hs, rfl⟩
    exact ⟨s.2, hs⟩
  · rintro ⟨h, hN⟩
    exact ⟨_, hN, rfl⟩

lemma Nc_le {g : Collineation pl} (hg : g ∈ nd.Nc) : g ∈ S := (nd.mem_Nc.1 hg).1

lemma D_Nc {d : Collineation pl} (hdS : d ∈ S) (hd : (⟨d, hdS⟩ : S) ∈ commutator S) :
    d ∈ nd.Nc := nd.mem_Nc.2 ⟨hdS, nd.DN hd⟩

lemma cover' {g : Collineation pl} (hg : g ∈ nd.Nc) :
    ∃ k : ℕ, (⟨g, nd.Nc_le hg⟩ : S) * (nd.xs ^ k)⁻¹ ∈ commutator S := by
  obtain ⟨h, hN⟩ := nd.mem_Nc.1 hg
  exact (nd.cover _).1 hN

/-- The index `e(g) ∈ ℤ/3` with `g ∈ Φ x^{e(g)}`. -/
noncomputable def e (g : Collineation pl) : ZMod 3 :=
  if h : g ∈ S then eidx (commutator S) nd.xs ⟨g, h⟩ else 0

lemma e_of {g : Collineation pl} (h : g ∈ S) : nd.e g = eidx (commutator S) nd.xs ⟨g, h⟩ := by
  unfold e
  rw [dif_pos h]

lemma e_mul {g h : Collineation pl} (hg : g ∈ nd.Nc) (hh : h ∈ nd.Nc) :
    nd.e (g * h) = nd.e g + nd.e h := by
  rw [nd.e_of (S.mul_mem (nd.Nc_le hg) (nd.Nc_le hh)), nd.e_of (nd.Nc_le hg),
    nd.e_of (nd.Nc_le hh)]
  exact eidx_mul nd.xs3 nd.xD (nd.cover' hg) (nd.cover' hh)

lemma e_D {d : Collineation pl} (hdS : d ∈ S) (hd : (⟨d, hdS⟩ : S) ∈ commutator S) :
    nd.e d = 0 := by
  rw [nd.e_of hdS]
  exact eidx_of_mem nd.xs3 nd.xD hd

lemma e_one : nd.e 1 = 0 := nd.e_D S.one_mem (commutator S).one_mem

lemma e_inv {g : Collineation pl} (hg : g ∈ nd.Nc) : nd.e g⁻¹ = - nd.e g := by
  have h := nd.e_mul (nd.Nc.inv_mem hg) hg
  rw [inv_mul_cancel, e_one] at h
  exact eq_neg_of_add_eq_zero_left h.symm

lemma e_x : nd.e nd.x = 1 := by
  rw [nd.e_of nd.xS]
  exact eidx_x nd.xs3 nd.xD

lemma mem_D_of_e {g : Collineation pl} (hg : g ∈ nd.Nc) (h0 : nd.e g = 0) :
    (⟨g, nd.Nc_le hg⟩ : S) ∈ commutator S := by
  rw [nd.e_of (nd.Nc_le hg)] at h0
  exact mem_of_eidx_zero nd.xs3 nd.xD (nd.cover' hg) h0

lemma conj_Nc {g s : Collineation pl} (hg : g ∈ nd.Nc) (hs : s ∈ S) : s⁻¹ * g * s ∈ nd.Nc := by
  obtain ⟨hgS, hgN⟩ := nd.mem_Nc.1 hg
  have := nd.normal.conj_mem _ hgN (⟨s, hs⟩ : S)⁻¹
  rw [inv_inv] at this
  exact nd.mem_Nc.2 ⟨_, this⟩

lemma e_conj {g s : Collineation pl} (hg : g ∈ nd.Nc) (hs : s ∈ S) :
    nd.e (s⁻¹ * g * s) = nd.e g := by
  have hm := nd.Nc_le (nd.conj_Nc hg hs)
  rw [nd.e_of hm, nd.e_of (nd.Nc_le hg)]
  exact eidx_conj nd.xs3 nd.xD (fun u v => comm_mem u v) (nd.cover' hg) ⟨s, hs⟩

/-- The character `g ↦ ω^{e(g)}` of `N`, trivial on `Φ`. -/
noncomputable def chi : nd.Nc →* ℂ where
  toFun g := S81.ω ^ (nd.e g).val
  map_one' := by
    show S81.ω ^ (nd.e 1).val = 1
    rw [e_one]
    simp
  map_mul' g h := by
    show S81.ω ^ (nd.e (g * h : Collineation pl)).val =
      S81.ω ^ (nd.e g).val * S81.ω ^ (nd.e h).val
    rw [nd.e_mul g.2 h.2, ← pow_add]
    exact Circulant.omega_pow_congr (by rw [ZMod.val_add, Nat.mod_mod])

lemma chi_apply (g : nd.Nc) : nd.chi g = S81.ω ^ (nd.e g).val := rfl

lemma chi_conj (g : nd.Nc) : nd.chi g⁻¹ = star (nd.chi g) := by
  rw [chi_apply, chi_apply, Circulant.star_omega_pow]
  show S81.ω ^ (nd.e (g : Collineation pl)⁻¹).val = _
  rw [nd.e_inv g.2]
  apply Circulant.omega_pow_congr
  generalize nd.e g = k
  fin_cases k <;> rfl

lemma omega_pow_ne_one {k : ZMod 3} (hk : k ≠ 0) : S81.ω ^ k.val ≠ 1 := by
  intro h
  rw [Circulant.omega_prim.pow_eq_one_iff_dvd] at h
  apply hk
  have := ZMod.val_lt k
  have hk0 : k.val = 0 := by omega
  exact (ZMod.val_eq_zero k).1 hk0

/-- A Fano element `y ∈ S` lies in `N` with `χ(y) ≠ 1`. -/
lemma fano_chi (hF : S81Frame S z c a) (hS : Nat.card S = 81) {y : Collineation pl} (hyS : y ∈ S)
    (hyF : y.IsFano) : ∃ hy : y ∈ nd.Nc, nd.chi ⟨y, hy⟩ ≠ 1 := by
  have hy : y ∈ nd.Nc := nd.mem_Nc.2 ⟨hyS, nd.fano y hyS hyF⟩
  refine ⟨hy, ?_⟩
  rw [chi_apply]
  apply omega_pow_ne_one
  intro h0
  exact fano_not_mem_commutator hF hS nd.xS nd.x3 nd.xF hyS hyF (nd.mem_D_of_e hy h0)


/-! ### The counts `c_e` -/

/-- `#{g ∈ N : e(g) = k, σ^u p_i ∈ g σ^v ℓ_j}`. -/
noncomputable def cnt (σ : Collineation pl) (p : Fin 8 → P) (ℓ : Fin 8 → L) (u v : ℕ)
    (i j : Fin 8) (k : ZMod 3) : ℕ :=
  (univ.filter fun g : Collineation pl => g ∈ nd.Nc ∧ nd.e g = k ∧
    pl.inc ((σ ^ u).toP (p i)) (g.toL ((σ ^ v).toL (ℓ j)))).card

lemma phi_facts (hF : S81Frame S z c a) (hS : Nat.card S = 81) {σ : Collineation pl}
    (hσ : σ ∈ S) : σ ^ 3 ∈ nd.Nc ∧ nd.e (σ ^ 3) = 0 := by
  have hφS : σ ^ 3 ∈ S := S.pow_mem hσ 3
  have hD : (⟨σ ^ 3, hφS⟩ : S) ∈ commutator S := by
    have e : (⟨σ ^ 3, hφS⟩ : S) = (⟨σ, hσ⟩ : S) ^ 3 := Subtype.ext (by simp)
    rw [e]
    exact cube_mem hF hS _
  exact ⟨nd.D_Nc hφS hD, nd.e_D hφS hD⟩

lemma cnt_succ {σ : Collineation pl} (hσ : σ ∈ S) (p : Fin 8 → P) (ℓ : Fin 8 → L)
    (u v : ℕ) (i j : Fin 8) (k : ZMod 3) :
    nd.cnt σ p ℓ (u + 1) (v + 1) i j k = nd.cnt σ p ℓ u v i j k := by
  unfold cnt
  refine card_nbij' (fun g => σ⁻¹ * g * σ) (fun g => σ * g * σ⁻¹) ?_ ?_ ?_ ?_
  · intro g hg
    simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and] at hg ⊢
    obtain ⟨h1, h2, h3⟩ := hg
    refine ⟨nd.conj_Nc h1 hσ, by rw [nd.e_conj h1 hσ, h2], ?_⟩
    rw [pow_succ', pow_succ', mul_toP, mul_toL, Equiv.Perm.mul_apply, Equiv.Perm.mul_apply,
      inc_move σ] at h3
    simpa only [mul_toL, Equiv.Perm.mul_apply] using h3
  · intro g hg
    simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and] at hg ⊢
    obtain ⟨h1, h2, h3⟩ := hg
    have hc := nd.conj_Nc h1 (S.inv_mem hσ)
    have he := nd.e_conj h1 (S.inv_mem hσ)
    rw [inv_inv] at hc he
    refine ⟨hc, by rw [he, h2], ?_⟩
    rw [pow_succ', pow_succ', mul_toP, mul_toL, Equiv.Perm.mul_apply, Equiv.Perm.mul_apply]
    simp only [mul_toL, Equiv.Perm.mul_apply, inv_toL, Equiv.Perm.inv_def, Equiv.symm_apply_apply]
    exact (σ.inc_iff _ _).2 h3
  · intro g _
    simp only
    group
  · intro g _
    simp only
    group

lemma cnt_add3_left (hF : S81Frame S z c a) (hS : Nat.card S = 81) {σ : Collineation pl}
    (hσ : σ ∈ S) (p : Fin 8 → P) (ℓ : Fin 8 → L) (u v : ℕ) (i j : Fin 8) (k : ZMod 3) :
    nd.cnt σ p ℓ (u + 3) v i j k = nd.cnt σ p ℓ u v i j k := by
  obtain ⟨hφ, heφ⟩ := nd.phi_facts hF hS hσ
  unfold cnt
  rw [show σ ^ (u + 3) = σ ^ 3 * σ ^ u by rw [← pow_add, add_comm]]
  refine card_nbij' (fun g => (σ ^ 3)⁻¹ * g) (fun g => σ ^ 3 * g) ?_ ?_ ?_ ?_
  · intro g hg
    simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and] at hg ⊢
    obtain ⟨h1, h2, h3⟩ := hg
    refine ⟨nd.Nc.mul_mem (nd.Nc.inv_mem hφ) h1, ?_, ?_⟩
    · rw [nd.e_mul (nd.Nc.inv_mem hφ) h1, nd.e_inv hφ, heφ, h2]
      simp
    · rw [mul_toP, Equiv.Perm.mul_apply, inc_move] at h3
      simpa only [mul_toL, Equiv.Perm.mul_apply] using h3
  · intro g hg
    simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and] at hg ⊢
    obtain ⟨h1, h2, h3⟩ := hg
    refine ⟨nd.Nc.mul_mem hφ h1, ?_, ?_⟩
    · rw [nd.e_mul hφ h1, heφ, h2]
      simp
    · rw [mul_toP, Equiv.Perm.mul_apply, inc_move]
      simpa only [mul_toL, Equiv.Perm.mul_apply, inv_toL, Equiv.Perm.inv_def, Equiv.symm_apply_apply] using h3
  · intro g _
    simp only
    group
  · intro g _
    simp only
    group

lemma cnt_add3_right (hF : S81Frame S z c a) (hS : Nat.card S = 81) {σ : Collineation pl}
    (hσ : σ ∈ S) (p : Fin 8 → P) (ℓ : Fin 8 → L) (u v : ℕ) (i j : Fin 8) (k : ZMod 3) :
    nd.cnt σ p ℓ u (v + 3) i j k = nd.cnt σ p ℓ u v i j k := by
  obtain ⟨hφ, heφ⟩ := nd.phi_facts hF hS hσ
  unfold cnt
  rw [show σ ^ (v + 3) = σ ^ 3 * σ ^ v by rw [← pow_add, add_comm]]
  refine card_nbij' (fun g => g * σ ^ 3) (fun g => g * (σ ^ 3)⁻¹) ?_ ?_ ?_ ?_
  · intro g hg
    simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and] at hg ⊢
    obtain ⟨h1, h2, h3⟩ := hg
    refine ⟨nd.Nc.mul_mem h1 hφ, ?_, ?_⟩
    · rw [nd.e_mul h1 hφ, heφ, h2]
      simp
    · simpa only [mul_toL, Equiv.Perm.mul_apply] using h3
  · intro g hg
    simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and] at hg ⊢
    obtain ⟨h1, h2, h3⟩ := hg
    refine ⟨nd.Nc.mul_mem h1 (nd.Nc.inv_mem hφ), ?_, ?_⟩
    · rw [nd.e_mul h1 (nd.Nc.inv_mem hφ), nd.e_inv hφ, heφ, h2]
      simp
    · simp only [mul_toL, Equiv.Perm.mul_apply, inv_toL, Equiv.Perm.inv_def, Equiv.symm_apply_apply] at h3 ⊢
      exact h3
  · intro g _
    simp only
    group
  · intro g _
    simp only
    group

lemma cnt_mod (hF : S81Frame S z c a) (hS : Nat.card S = 81) {σ : Collineation pl}
    (hσ : σ ∈ S) (p : Fin 8 → P) (ℓ : Fin 8 → L) (u v : ℕ) (i j : Fin 8) (k : ZMod 3) :
    nd.cnt σ p ℓ u v i j k = nd.cnt σ p ℓ (u % 3) (v % 3) i j k := by
  have hl : ∀ u' v' n, nd.cnt σ p ℓ (u' + 3 * n) v' i j k = nd.cnt σ p ℓ u' v' i j k := by
    intro u' v' n
    induction n with
    | zero => simp
    | succ n ih =>
      rw [show u' + 3 * (n + 1) = (u' + 3 * n) + 3 by ring, nd.cnt_add3_left hF hS hσ, ih]
  have hr : ∀ u' v' n, nd.cnt σ p ℓ u' (v' + 3 * n) i j k = nd.cnt σ p ℓ u' v' i j k := by
    intro u' v' n
    induction n with
    | zero => simp
    | succ n ih =>
      rw [show v' + 3 * (n + 1) = (v' + 3 * n) + 3 by ring, nd.cnt_add3_right hF hS hσ, ih]
  conv_lhs => rw [← Nat.mod_add_div u 3, ← Nat.mod_add_div v 3]
  rw [hl, hr]

/-- `c_e(R, T)` on the `24 × 24` index set: `R = (i, t) ↦ σ^t p_i`, `T = (j, d) ↦ σ^d ℓ_j`. -/
noncomputable def cf (σ : Collineation pl) (p : Fin 8 → P) (ℓ : Fin 8 → L)
    (A B : Fin 8 × ZMod 3) (k : ZMod 3) : ℕ :=
  nd.cnt σ p ℓ A.2.val B.2.val A.1 B.1 k

lemma cf_shift (hF : S81Frame S z c a) (hS : Nat.card S = 81) {σ : Collineation pl}
    (hσ : σ ∈ S) (p : Fin 8 → P) (ℓ : Fin 8 → L) (i : Fin 8) (t : ZMod 3) (j : Fin 8)
    (d k : ZMod 3) : nd.cf σ p ℓ (i, t + 1) (j, d + 1) k = nd.cf σ p ℓ (i, t) (j, d) k := by
  unfold cf
  simp only
  have e1 : (t + 1).val = (t.val + 1) % 3 := by rw [ZMod.val_add]; rfl
  have e2 : (d + 1).val = (d.val + 1) % 3 := by rw [ZMod.val_add]; rfl
  rw [e1, e2, ← nd.cnt_mod hF hS hσ, nd.cnt_succ hσ]


/-! ### Lemma 5.3 for `N` -/

lemma bX_eq (x : P) (m : L) :
    Unitary.bX nd.chi x m = ∑ k : ZMod 3, ((univ.filter fun g : Collineation pl =>
      g ∈ nd.Nc ∧ nd.e g = k ∧ pl.inc x (g.toL m)).card : ℂ) * S81.ω ^ k.val := by
  have h1 : ∀ g : Collineation pl, ∑ k : ZMod 3, ((if g ∈ nd.Nc ∧ nd.e g = k ∧ pl.inc x (g.toL m)
      then (1 : ℂ) else 0) * S81.ω ^ k.val) =
      if g ∈ nd.Nc then (if pl.inc x (g.toL m) then S81.ω ^ (nd.e g).val else 0) else 0 := by
    intro g
    by_cases h1 : g ∈ nd.Nc <;> by_cases h2 : pl.inc x (g.toL m) <;> simp [h1, h2]
  simp only [Finset.card_filter, Nat.cast_sum, Nat.cast_ite, Nat.cast_one, Nat.cast_zero,
    Finset.sum_mul]
  rw [Finset.sum_comm]
  simp only [h1]
  rw [← Finset.sum_filter, Finset.sum_subtype (p := fun g => g ∈ nd.Nc)
    (univ.filter fun g => g ∈ nd.Nc) (fun g => by simp)]
  rfl

/-- The points `σ^t p_i`. -/
def pt (σ : Collineation pl) (p : Fin 8 → P) (A : Fin 8 × ZMod 3) : P := (σ ^ A.2.val).toP (p A.1)

/-- The lines `σ^d ℓ_j`. -/
def ln (σ : Collineation pl) (ℓ : Fin 8 → L) (B : Fin 8 × ZMod 3) : L :=
  (σ ^ B.2.val).toL (ℓ B.1)

lemma regL_mem (hF : S81Frame S z c a) {ℓ : Fin 8 → L} (hl : RepsL81 S c a ℓ) {s : Collineation pl}
    (hs : s ∈ S) (j : Fin 8) : s.toL (ℓ j) ∈ offPL' pl c a ∧ s.toL (ℓ j) ∉ Lambda pl S c a := by
  have h := reg_mem_of (dual_frame hF) (h := s.dual) (mem_dualS.2 hs) ((repsL_iff.1 hl).mem j)
  rw [Reg81, mem_filter, ← lambda_eq, ← offPL'_eq] at h
  exact h

variable (hF : S81Frame S z c a) (hS : Nat.card S = 81) {σ : Collineation pl} (hσ : σ ∈ S)
  (hσN : (⟨σ, hσ⟩ : S) ∉ nd.N) {p : Fin 8 → P} (hp : Reps81 S c a p) {ℓ : Fin 8 → L}
  (hl : RepsL81 S c a ℓ)

include hF hS hσN in
lemma pow_eq_of_mem {t t' : ZMod 3} {g : Collineation pl} (hg : g ∈ nd.Nc)
    (hg' : g = σ ^ t.val * (σ ^ t'.val)⁻¹) : t = t' := by
  set σs : S := ⟨σ, hσ⟩
  have hN : σs ^ t.val * (σs ^ t'.val)⁻¹ ∈ nd.N := by
    obtain ⟨_, hgN⟩ := nd.mem_Nc.1 hg
    convert hgN using 1
    exact Subtype.ext (by simp [σs, hg'])
  have h3 : σs ^ 3 ∈ nd.N := nd.DN (cube_mem hF hS σs)
  exact ZMod.val_injective 3 (pow_sub_mem h3 hσN (ZMod.val_lt t) (ZMod.val_lt t') hN)

include hF hS hσN hp in
lemma hP_free : ∀ (R R' : Fin 8 × ZMod 3) (g : nd.Nc),
    (g : Collineation pl).toP (pt σ p R') = pt σ p R → R = R' ∧ g = 1 := by
  rintro ⟨i, t⟩ ⟨i', t'⟩ ⟨g, hg⟩ h
  simp only [pt] at h
  have hgS := nd.Nc_le hg
  have hσt : σ ^ t.val ∈ S := S.pow_mem hσ _
  have hq : (σ ^ t.val).toP (p i) ∈ Reg81 pl S c a := reg_mem_of hF hσt (hp.mem i)
  obtain ⟨i0, -, hu⟩ := hp.cover _ hq
  have e1 : i = i0 := hu i (mem_orbP.2 ⟨_, hσt, rfl⟩)
  have e2 : i' = i0 := hu i' (mem_orbP.2 ⟨g * σ ^ t'.val, S.mul_mem hgS (S.pow_mem hσ _), h⟩)
  have hii : i = i' := e1.trans e2.symm
  subst hii
  have hk : (σ ^ t.val)⁻¹ * g * σ ^ t'.val ∈ S ⊓ stab pl (p i) := by
    refine Subgroup.mem_inf.2 ⟨S.mul_mem (S.mul_mem (S.inv_mem hσt) hgS) (S.pow_mem hσ _),
      mem_stab.2 ?_⟩
    show (σ ^ t.val)⁻¹.toP (g.toP ((σ ^ t'.val).toP (p i))) = p i
    rw [h, inv_apply_toP]
  rw [reg_stab hF (hp.mem i), Subgroup.mem_bot] at hk
  have hg' : g = σ ^ t.val * (σ ^ t'.val)⁻¹ := by
    calc g = σ ^ t.val * ((σ ^ t.val)⁻¹ * g * σ ^ t'.val) * (σ ^ t'.val)⁻¹ := by group
      _ = _ := by rw [hk, mul_one]
  have htt := nd.pow_eq_of_mem hF hS hσ hσN hg hg'
  subst htt
  refine ⟨rfl, Subtype.ext ?_⟩
  show g = 1
  rw [hg', mul_inv_cancel]

include hF hS hσN hl in
lemma hL_free : ∀ (T T' : Fin 8 × ZMod 3) (g h : nd.Nc),
    (g : Collineation pl).toL (ln σ ℓ T) = (h : Collineation pl).toL (ln σ ℓ T') →
      T = T' ∧ g = h := by
  rintro ⟨j, d⟩ ⟨j', d'⟩ ⟨g, hg⟩ ⟨h, hh⟩ e
  simp only [ln] at e
  set k := h⁻¹ * g with hkd
  have hkN : k ∈ nd.Nc := nd.Nc.mul_mem (nd.Nc.inv_mem hh) hg
  have hkS := nd.Nc_le hkN
  have hk : k.toL ((σ ^ d.val).toL (ℓ j)) = (σ ^ d'.val).toL (ℓ j') := by
    show h⁻¹.toL (g.toL _) = _
    rw [e]
    simp [inv_toL, Equiv.Perm.inv_def]
  have hσd : σ ^ d'.val ∈ S := S.pow_mem hσ _
  obtain ⟨hm1, hm2⟩ := regL_mem hF hl hσd j'
  obtain ⟨j0, -, hu⟩ := hl.cover _ hm1 hm2
  have e1 : j' = j0 := hu j' (mem_orbL.2 ⟨_, hσd, rfl⟩)
  have e2 : j = j0 := hu j (mem_orbL.2 ⟨k * σ ^ d.val, S.mul_mem hkS (S.pow_mem hσ _), hk⟩)
  have hjj : j = j' := e2.trans e1.symm
  subst hjj
  have hk' : (σ ^ d'.val)⁻¹ * k * σ ^ d.val ∈ S ⊓ stabL pl (ℓ j) := by
    refine Subgroup.mem_inf.2 ⟨S.mul_mem (S.mul_mem (S.inv_mem hσd) hkS) (S.pow_mem hσ _),
      mem_stabL.2 ?_⟩
    show (σ ^ d'.val)⁻¹.toL (k.toL ((σ ^ d.val).toL (ℓ j))) = ℓ j
    rw [hk]
    simp [inv_toL, Equiv.Perm.inv_def]
  rw [(regular_lines hF).2 (ℓ j) (hl.mem j).1 (hl.mem j).2, Subgroup.mem_bot] at hk'
  have hg' : k = σ ^ d'.val * (σ ^ d.val)⁻¹ := by
    calc k = σ ^ d'.val * ((σ ^ d'.val)⁻¹ * k * σ ^ d.val) * (σ ^ d.val)⁻¹ := by group
      _ = _ := by rw [hk', mul_one]
  have hdd := nd.pow_eq_of_mem hF hS hσ hσN hkN hg'
  subst hdd
  refine ⟨rfl, Subtype.ext ?_⟩
  show g = h
  rw [mul_inv_cancel] at hg'
  calc g = h * k := by rw [hkd]; group
    _ = h := by rw [hg', mul_one]

include hF hS hσN hp hl in
lemma hnr_fix : ∀ (R : Fin 8 × ZMod 3) (m : L), pl.inc (pt σ p R) m →
    (¬ ∃ (T : Fin 8 × ZMod 3) (g : nd.Nc), (g : Collineation pl).toL (ln σ ℓ T) = m) →
      ∃ y : nd.Nc, (y : Collineation pl).toL m = m ∧ nd.chi y ≠ 1 := by
  rintro ⟨i, t⟩ m hm hno
  simp only [pt] at hm
  have hσt : σ ^ t.val ∈ S := S.pow_mem hσ _
  have hq := reg_mem_of hF hσt (hp.mem i)
  simp only [Reg81, offPL, mem_filter, mem_univ, true_and] at hq
  -- a Fano element of `S` fixing `m`
  have key : ∀ y : Collineation pl, y ∈ S → y.IsFano → y.toL m = m →
      ∃ y : nd.Nc, (y : Collineation pl).toL m = m ∧ nd.chi y ≠ 1 := by
    intro y hyS hyF hym
    obtain ⟨hy, hχ⟩ := nd.fano_chi hF hS hyS hyF
    exact ⟨⟨y, hy⟩, hym, hχ⟩
  rcases line_cases hF hl m with ⟨rfl, -⟩ | ⟨hcm, -⟩ | ⟨hmL, -⟩ | ⟨j, hj, -⟩
  · exact absurd hm hq.1.2
  · have hma : m ≠ a := fun e => hF.nonInc (e ▸ hcm)
    have h3 : Nat.card (S ⊓ stabL pl m : Subgroup (Collineation pl)) = 3 := by
      have := (dual_frame hF).stab3 m hcm
      rwa [inf_stab_dual, card_dualS] at this
    have : Fact (Nat.Prime 3) := ⟨by norm_num⟩
    obtain ⟨v, hv⟩ := exists_prime_orderOf_dvd_card' (G := (S ⊓ stabL pl m : Subgroup _)) 3
      (dvd_of_eq h3.symm)
    have hv3 : orderOf (v : Collineation pl) = 3 := (Subgroup.orderOf_coe v).trans hv
    have hvm := v.2
    have hvF := (hF.stabLine m hma).2 v hvm hv3
    rw [Subgroup.mem_inf, mem_stabL] at hvm
    exact key v hvm.1 hvF hvm.2
  · have hmL' := hmL
    simp only [Lambda, offPL', mem_filter, mem_univ, true_and] at hmL'
    obtain ⟨⟨hma, -⟩, v, hvS, hv1, hvm⟩ := hmL'
    have hK := hF.stabLine m hma
    have hvK : v ∈ S ⊓ stabL pl m := Subgroup.mem_inf.2 ⟨hvS, hvm⟩
    have hv3 := orderOf_eq_three hK.1 hvK hv1
    exact key v hvS (hK.2 v hvK hv3) hvm
  · exfalso
    apply hno
    obtain ⟨s, hs, rfl⟩ := mem_orbL.1 hj
    haveI := nd.normal
    obtain ⟨d, hd3, hdN⟩ := exists_coset hS nd.card hσN ⟨s, hs⟩
    have hgN : s * (σ ^ d)⁻¹ ∈ nd.Nc := nd.mem_Nc.2 ⟨_, by convert hdN using 1⟩
    refine ⟨(j, (d : ZMod 3)), ⟨s * (σ ^ d)⁻¹, hgN⟩, ?_⟩
    simp only [ln]
    rw [ZMod.val_natCast, Nat.mod_eq_of_lt hd3]
    show (s * (σ ^ d)⁻¹).toL ((σ ^ d).toL (ℓ j)) = s.toL (ℓ j)
    simp [inv_toL, Equiv.Perm.inv_def]

include hF hS hσN hp hl in
/-- **Lemmas 5.3 and 5.4 for `N`.** The `24 × 24` matrix `𝐗 = ∑_e c_e ω^e` on the
representatives `σ^t p_i`, `σ^d ℓ_j` is shift-invariant and satisfies `𝐗𝐗* = 26 I`. -/
theorem X_unitary :
    (∀ i t j d k, nd.cf σ p ℓ (i, t + 1) (j, d + 1) k = nd.cf σ p ℓ (i, t) (j, d) k) ∧
    ∀ A A' : Fin 8 × ZMod 3, ∑ B, (∑ k, (nd.cf σ p ℓ A B k : ℂ) * S81.ω ^ k.val) *
      star (∑ k, (nd.cf σ p ℓ A' B k : ℂ) * S81.ω ^ k.val) = if A = A' then 26 else 0 := by
  refine ⟨fun i t j d k => nd.cf_shift hF hS hσ p ℓ i t j d k, fun A A' => ?_⟩
  have hχ : ∃ g : nd.Nc, nd.chi g ≠ 1 := by
    obtain ⟨hy, hχ⟩ := nd.fano_chi hF hS nd.xS nd.xF
    exact ⟨_, hχ⟩
  have h := Unitary.lemma_5_3_star nd.chi (pt σ p) (ln σ ℓ) (nd.hP_free hF hS hσ hσN hp)
    (nd.hL_free hF hS hσ hσN hl) hχ (nd.hnr_fix hF hS hσ hσN hp hl) nd.chi_conj A A'
  simp only [bX_eq] at h
  exact h.trans (by norm_num)


/-! ### The `N`-matrix `b` and `∑_d b_ij(d) = A_ij` -/

/-- `b_ij(d) = m(N p_i, N σ^d ℓ_j) = #{g ∈ N : p_i ∈ g σ^d ℓ_j}`. -/
noncomputable def bN (σ : Collineation pl) (p : Fin 8 → P) (ℓ : Fin 8 → L) (i j : Fin 8)
    (d : ZMod 3) : ℕ :=
  (univ.filter fun g : Collineation pl => g ∈ nd.Nc ∧
    pl.inc (p i) (g.toL ((σ ^ d.val).toL (ℓ j)))).card

omit hF hS hσ hσN hp hl in
lemma sum_cf (σ : Collineation pl) (p : Fin 8 → P) (ℓ : Fin 8 → L) (i j : Fin 8) (d : ZMod 3) :
    ∑ k, nd.cf σ p ℓ (i, 0) (j, d) k = nd.bN σ p ℓ i j d := by
  unfold bN
  rw [card_eq_sum_card_fiberwise (f := nd.e) (t := univ) (fun _ _ => mem_univ _)]
  refine sum_congr rfl fun k _ => ?_
  unfold cf cnt
  rw [filter_filter]
  congr 1
  ext g
  simp only [mem_filter, mem_univ, true_and, ZMod.val_zero, pow_zero, one_toP,
    Equiv.Perm.coe_one, id]
  tauto

include hF hS hσN hl in
/-- **Lemma 5.2 (3), first equation.** `∑_d b_ij(d) = A_ij`. -/
theorem sum_bN (i j : Fin 8) : ∑ d, nd.bN σ p ℓ i j d = AA81 pl S p ℓ i j := by
  set Q := (univ : Finset (ZMod 3 × Collineation pl)).filter fun dg =>
    dg.2 ∈ nd.Nc ∧ pl.inc (p i) (dg.2.toL ((σ ^ dg.1.val).toL (ℓ j))) with hQ
  have h1 : Q.card = ∑ d, nd.bN σ p ℓ i j d := by
    rw [hQ, card_filter, ← univ_product_univ, sum_product]
    refine sum_congr rfl fun d _ => ?_
    unfold bN
    rw [card_filter]
  rw [← h1]
  unfold AA81
  refine card_bij (fun dg _ => dg.2.toL ((σ ^ dg.1.val).toL (ℓ j))) ?_ ?_ ?_
  · intro dg hdg
    rw [hQ, mem_filter] at hdg
    obtain ⟨-, h1, h2⟩ := hdg
    refine mem_filter.2 ⟨mem_orbL.2 ⟨dg.2 * σ ^ dg.1.val,
      S.mul_mem (nd.Nc_le h1) (S.pow_mem hσ _), rfl⟩, h2⟩
  · intro dg hdg dg' hdg' e
    rw [hQ, mem_filter] at hdg hdg'
    have := nd.hL_free hF hS hσ hσN hl (j, dg.1) (j, dg'.1) ⟨dg.2, hdg.2.1⟩ ⟨dg'.2, hdg'.2.1⟩ e
    obtain ⟨h1, h2⟩ := this
    exact Prod.ext (congrArg Prod.snd h1) (congrArg Subtype.val h2)
  · intro m hm
    rw [mem_filter] at hm
    obtain ⟨hmT, hpm⟩ := hm
    obtain ⟨s, hs, rfl⟩ := mem_orbL.1 hmT
    haveI := nd.normal
    obtain ⟨d, hd3, hdN⟩ := exists_coset hS nd.card hσN ⟨s, hs⟩
    have hgN : s * (σ ^ d)⁻¹ ∈ nd.Nc := nd.mem_Nc.2 ⟨_, by convert hdN using 1⟩
    have hval : ((d : ZMod 3)).val = d := by rw [ZMod.val_natCast, Nat.mod_eq_of_lt hd3]
    have he : (s * (σ ^ d)⁻¹).toL ((σ ^ d).toL (ℓ j)) = s.toL (ℓ j) := by
      simp [inv_toL, Equiv.Perm.inv_def]
    refine ⟨((d : ZMod 3), s * (σ ^ d)⁻¹), ?_, ?_⟩
    · rw [hQ, mem_filter]
      refine ⟨mem_univ _, hgN, ?_⟩
      simp only [hval]
      rw [he]
      exact hpm
    · simp only [hval]
      exact he

end NData

/-! ## The hypothesis with `𝐗` and `∑_d b = A` proved -/

/-- `S81.NEqs` without its first equation `∑_d b_ij(d) = A_ij` (which is `sum_bN`). -/
def NEqsRest (x : S81.Data) : Prop :=
  (∀ i, ∑ c, x.κ i c = x.c i) ∧
  (∀ j, ∑ c, x.η j c = x.w j) ∧
  (∀ t c, ∑ i, (x.κ i (c - t) : ℤ) = 3 - S81.ind (t = c) - S81.eps x.cyc c t) ∧
  (∀ c, ∑ t, ∑ i, (x.κ i (c - t) : ℤ) ^ 2 = 10 - 3 * ∑ d, S81.eps x.cyc c d) ∧
  (∀ c c', c ≠ c' → ∑ t, ∑ i, (x.κ i (c - t) : ℤ) * x.κ i (c' - t) =
      3 - 2 * (S81.eps x.cyc c c' + S81.eps x.cyc c' c)) ∧
  (∀ d c, ∑ j, (x.η j (c - d) : ℤ) = 3 - S81.ind (d = c) - S81.eps x.cyc d c) ∧
  (∀ c, ∑ d, ∑ j, (x.η j (c - d) : ℤ) ^ 2 = 10 - 3 * ∑ d, S81.eps x.cyc d c) ∧
  (∀ c c', c ≠ c' → ∑ d, ∑ j, (x.η j (c - d) : ℤ) * x.η j (c' - d) =
      3 - 2 * (S81.eps x.cyc c c' + S81.eps x.cyc c' c)) ∧
  (∀ i d, ∑ j, (x.b i j d : ℤ) = 9 - S81.ind (0 = d) - x.κ i d) ∧
  (∀ i, ∑ j, ∑ d, (x.b i j d : ℤ) ^ 2 = 50 - 3 * ∑ c, (x.κ i c : ℤ) ^ 2) ∧
  (∀ i c, ∑ j, ∑ d, (x.b i j d : ℤ) * x.η j (c - d) =
      9 - S81.ind (0 = c) - 2 * x.κ i c - 3 * ∑ c', S81.eps x.cyc c' c * x.κ i c') ∧
  (∀ i i' s, i ≠ i' → ∑ j, ∑ d, (x.b i j d : ℤ) * x.b i' j (d - s) =
      27 - 3 * S81.ind (s = 0) - 3 * ∑ c, (x.κ i c : ℤ) * x.κ i' (c - s))

lemma reps_of_mem (hF : S81Frame S z c a) {p p' : Fin 8 → P} (hp : Reps81 S c a p)
    (h : ∀ i, p' i ∈ orbP S (p i)) : Reps81 S c a p' := by
  refine ⟨fun i => orbP_sub_reg hF hp i (h i), fun q hq => ?_⟩
  obtain ⟨i, hi, hu⟩ := hp.cover q hq
  refine ⟨i, by show q ∈ orbP S (p' i); rw [orbP_eq_of_mem (h i)]; exact hi,
    fun i' hi' => hu i' ?_⟩
  change q ∈ orbP S (p' i') at hi'
  show q ∈ orbP S (p i')
  rwa [orbP_eq_of_mem (h i')] at hi'

lemma repsL_of_mem (hF : S81Frame S z c a) {ℓ ℓ' : Fin 8 → L} (hl : RepsL81 S c a ℓ)
    (h : ∀ j, ℓ' j ∈ orbL S (ℓ j)) : RepsL81 S c a ℓ' :=
  repsL_iff.2 (reps_of_mem (dual_frame hF) (repsL_iff.1 hl) (fun j => by
    rw [← orbL_eq_dual]; exact h j))

lemma AA_of_mem {p p' : Fin 8 → P} {ℓ ℓ' : Fin 8 → L} (hp : ∀ i, p' i ∈ orbP S (p i))
    (hl : ∀ j, ℓ' j ∈ orbL S (ℓ j)) (i j : Fin 8) : AA81 pl S p' ℓ' i j = AA81 pl S p ℓ i j := by
  have e : orbL S (ℓ' j) = orbL S (ℓ j) := by
    rw [orbL_eq_dual, orbL_eq_dual]
    exact orbP_eq_of_mem (by rw [← orbL_eq_dual]; exact hl j)
  unfold AA81
  rw [e]
  exact T_through_R (hp i)

end ndata

/-- `Reduction81R` where the hand argument also receives the `N`-data (`NData`: a Fano element `x`,
`N = ⋃_k Φ x^k`); it chooses `σ ∈ S ∖ N` and representatives `p'_i ∈ R_i`, `ℓ'_j ∈ T_j` (e.g. of
type `0`), and must supply `κ`, `η` with the equations of Lemma 5.2 (`NEqsRest`) for
`b = bN` (the counted `N`-matrix). `∑_d b = A` and the matrix `𝐗` (Lemmas 5.3, 5.4) are proved. -/
def Reduction81R' (pl : ProjectivePlane P L 26) : Prop :=
  ∀ S : Subgroup (Collineation pl), Nat.card S = 81 → ∀ z c a, S81Frame S z c a →
    (∀ g ∈ S, (∀ h ∈ S, Commute g h) → g ∈ Subgroup.zpowers z) →
    (univ.filter fun v => v ∈ S ∧ v.IsFano).card = 18 →
    (Omega pl S c a).card = 27 →
    (∀ q ∈ Omega pl S c a, ∀ q' ∈ Omega pl S c a, ∃ h ∈ S, h.toP q = q') →
    (∀ q ∈ offPL pl c a, q ∉ Omega pl S c a → S ⊓ stab pl q = ⊥) →
    Nat.card (commutator S) = 9 →
    (∀ v (hvS : v ∈ S), v.IsFano → (⟨v, hvS⟩ : S) ∉ commutator S) →
    (∀ x (hxS : x ∈ S), orderOf x = 3 → x.IsFano → ∀ v (hvS : v ∈ S), v.IsFano →
      (⟨v, hvS⟩ : S) * (⟨x, hxS⟩ : S)⁻¹ ∈ commutator S ∨
        (⟨v, hvS⟩ : S) * (⟨x, hxS⟩ : S) ∈ commutator S) →
    (∀ m, pl.inc c m → m ≠ a → ((Omega pl S c a).filter fun q => pl.inc q m).card = 1) →
    (Lambda pl S c a).card = 27 →
    (∀ m ∈ Lambda pl S c a, ∀ m' ∈ Lambda pl S c a, ∃ h ∈ S, h.toL m = m') →
    (∀ m ∈ offPL' pl c a, m ∉ Lambda pl S c a → S ⊓ stabL pl m = ⊥) →
    (∀ R, pl.inc R a → ((Lambda pl S c a).filter fun m => pl.inc R m).card = 1) →
    ∀ p ℓ, Reps81 S c a p → RepsL81 S c a ℓ →
    ∀ x : S81.Data, S81.OrbitEqs x → x.c = cc81 pl S c a p → x.w = ww81 pl S c a ℓ →
    x.A = AA81 pl S p ℓ → (∀ f ∈ Lambda pl S c a, (a081 pl S c a f : ℤ) = S81.a0 x.cyc) →
    ∀ nd : NData S,
    ∃ σ, ∃ hσ : σ ∈ S, (⟨σ, hσ⟩ : S) ∉ nd.N ∧ ∃ p' ℓ', (∀ i, p' i ∈ orbP S (p i)) ∧
      (∀ j, ℓ' j ∈ orbL S (ℓ j)) ∧
      ∃ y : S81.Data, y.cyc = x.cyc ∧ y.c = x.c ∧ y.w = x.w ∧ y.A = x.A ∧
        y.b = nd.bN σ p' ℓ' ∧ NEqsRest y

theorem reductionR_of_R' (h : Reduction81R' pl) : Reduction81R pl := by
  intro S hS z c a hF h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 h12 h13 h14 p ℓ hp hl x hx hxc hxw hxA
    hxa
  obtain ⟨nd⟩ := exists_ndata hF hS
  obtain ⟨σ, hσ, hσN, p', ℓ', hpp, hll, y, hyc, hyc', hyw, hyA, hyb, hrest⟩ :=
    h S hS z c a hF h1 h2 h3 h4 h5 h6 h7 h8 h10 h11 h12 h13 h14 p ℓ hp hl x hx hxc hxw hxA hxa nd
  have hp' := reps_of_mem hF hp hpp
  have hl' := repsL_of_mem hF hl hll
  obtain ⟨hshift, hunit⟩ := nd.X_unitary hF hS hσ hσN hp' hl'
  refine ⟨y, hyc, hyc', hyw, hyA, ⟨fun i j => ?_, hrest⟩, nd.cf σ p' ℓ', hshift,
    fun i j d => by rw [hyb]; exact nd.sum_cf σ p' ℓ' i j d, hunit⟩
  rw [hyb, nd.sum_bN hF hS hσ hσN hl' i j, AA_of_mem hpp hll, hyA, hxA]

/-- **Theorem 1.5** from Cigić's results, the two computations and `Reduction81R'`. -/
theorem theorem_1_5_R' (hC : Cigic pl) (hR81 : Reduction81R' pl) (hc81 : Computation81)
    (hc75 : Computation75) :
    (∃ a ≤ 3, Nat.card (Collineation pl) = 3 ^ a) ∨
      Nat.card (Collineation pl) = 5 ∨ Nat.card (Collineation pl) = 25 ∨
      Nat.card (Collineation pl) = 13 ∨
      (Nat.card (Collineation pl) = 15 ∧ IsCyclic (Collineation pl)) ∨
      (Nat.card (Collineation pl) = 39 ∧ ¬ ∀ x y : Collineation pl, Commute x y) ∨
      (Nat.card (Collineation pl) = 75 ∧ (¬ ∀ x y : Collineation pl, Commute x y) ∧
        ∀ ρ : Collineation pl, orderOf ρ = 3 → ¬ IsTypeA7 ⊤ ρ) :=
  theorem_1_5_R hC (reductionR_of_R' hR81) hc81 hc75

end Order26
