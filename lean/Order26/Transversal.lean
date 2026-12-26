import Order26.Geom75

/-!
# Equivariant orbit representatives (bookkeeping for Lemma 6.1)

Abstract setting: `E = ℤ₅²` acts on a finite type `β` by `φ`, and a permutation `r` with
`r³ = 1` acts on `E` by a fixed-point-free automorphism `a` of order `3`
(`r φ(e) = φ(a e) r`). `X` is an invariant set on which `E` acts freely.

* An `E`-orbit in `X` is `r`-invariant iff it contains a fixed point of `r`, and then exactly one
  (`fix_exists`, `fix_unique`).
* `exists_transversal`: if `|X| = 625` and `r` has `7` fixed points in `X`, there are
  representatives `g : Gen → β` of the `25` orbits with `r (g u) = g (rot u)`: the `7` fixed
  points, and six `3`-cycles `r^k y_c` (the indexing `Gen = Fin 7 ⊕ (Fin 6 × ℤ₃)`).

This is applied to the general points and to the general lines in `Order26/Rep75.lean`.
-/

open Finset
open scoped Classical

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

namespace Order26.G75

variable {β : Type*} [Fintype β]

/-- The abstract set-up. -/
structure TSet (φ : E5 → Equiv.Perm β) (r : Equiv.Perm β) (a : E5 →+ E5) (X : Finset β) :
    Prop where
  add : ∀ e f x, φ (e + f) x = φ e (φ f x)
  zero : ∀ x, φ 0 x = x
  r3 : r ^ 3 = 1
  conj : ∀ e x, r (φ e x) = φ (a e) (r x)
  fpf : IsFpf3 a
  memφ : ∀ x ∈ X, ∀ e, φ e x ∈ X
  memr : ∀ x ∈ X, r x ∈ X
  free : ∀ x ∈ X, ∀ e, φ e x = x → e = 0

/-- Points of `X` fixed by `r`. -/
noncomputable def fixSet (r : Equiv.Perm β) (X : Finset β) : Finset β := X.filter fun x => r x = x

/-- Points of `X` in `r`-invariant `E`-orbits. -/
noncomputable def invSet (φ : E5 → Equiv.Perm β) (r : Equiv.Perm β) (X : Finset β) :
    Finset β :=
  X.filter fun x => ∃ e, r x = φ e x

/-- Points of `X` in non-invariant `E`-orbits. -/
noncomputable def ySet (φ : E5 → Equiv.Perm β) (r : Equiv.Perm β) (X : Finset β) :
    Finset β :=
  X.filter fun x => ¬ ∃ e, r x = φ e x

variable {φ : E5 → Equiv.Perm β} {r : Equiv.Perm β} {a : E5 →+ E5} {X : Finset β}

namespace TSet

lemma cancel (h : TSet φ r a X) {x : β} (hx : x ∈ X) {e f : E5} (hef : φ e x = φ f x) :
    e = f := by
  have h1 : φ (-f + e) x = x := by rw [h.add, hef, ← h.add, neg_add_cancel, h.zero]
  have := h.free x hx _ h1
  rw [neg_add_eq_zero] at this
  exact this.symm

lemma rpow_phi (h : TSet φ r a X) (n : ℕ) (e : E5) (x : β) :
    (r ^ n) (φ e x) = φ ((⇑a)^[n] e) ((r ^ n) x) := by
  induction n generalizing e x with
  | zero => simp
  | succ n ih =>
    rw [pow_succ, Equiv.Perm.mul_apply, Equiv.Perm.mul_apply, h.conj, ih,
      Function.iterate_succ_apply]

lemma rpow3 (h : TSet φ r a X) (k : ℕ) (x : β) : (r ^ (3 * k)) x = x := by
  rw [pow_mul, h.r3, one_pow, Equiv.Perm.one_apply]

lemma rpow_mod (h : TSet φ r a X) (n : ℕ) (x : β) : (r ^ n) x = (r ^ (n % 3)) x := by
  conv_lhs => rw [← Nat.mod_add_div n 3, pow_add, Equiv.Perm.mul_apply, h.rpow3]

lemma memrpow (h : TSet φ r a X) {x : β} (hx : x ∈ X) (n : ℕ) : (r ^ n) x ∈ X := by
  induction n with
  | zero => simpa using hx
  | succ n ih => rw [pow_succ', Equiv.Perm.mul_apply]; exact h.memr _ ih

lemma fix_unique (h : TSet φ r a X) {x : β} (hx : x ∈ X) (hrx : r x = x) {f : E5}
    (hf : r (φ f x) = φ f x) : f = 0 := by
  rw [h.conj, hrx] at hf
  exact h.fpf.2 f (h.cancel hx hf)

lemma fix_exists (h : TSet φ r a X) {x : β} (hx : x ∈ X) {e : E5} (he : r x = φ e x) :
    ∃ f, r (φ f x) = φ f x := by
  have hinj : Function.Injective fun f : E5 => f - a f := by
    intro f g hfg
    have hfg' : f - a f = g - a g := hfg
    have : a (f - g) = f - g := by
      rw [map_sub]; exact (sub_eq_sub_iff_sub_eq_sub.1 hfg').symm
    exact sub_eq_zero.1 (h.fpf.2 _ this)
  obtain ⟨f, hf⟩ := (Finite.injective_iff_surjective.1 hinj) e
  have hf' : f - a f = e := hf
  refine ⟨f, ?_⟩
  rw [h.conj, he, ← h.add]
  exact congrArg (fun t => φ t x) (by rw [← hf']; abel)

lemma card_inv (h : TSet φ r a X) : (invSet φ r X).card = (fixSet r X).card * 25 := by
  rw [show (25 : ℕ) = (univ : Finset E5).card from rfl, ← card_product]
  symm
  refine Finset.card_bij (fun p _ => φ p.2 p.1) ?_ ?_ ?_
  · rintro ⟨x, e⟩ hp
    simp only [fixSet, mem_product, mem_filter, mem_univ, and_true] at hp
    simp only [invSet, mem_filter]
    refine ⟨h.memφ x hp.1 e, a e - e, ?_⟩
    rw [h.conj, hp.2, ← h.add, sub_add_cancel]
  · rintro ⟨x, e⟩ hp ⟨x', e'⟩ hp' heq
    simp only [fixSet, mem_product, mem_filter, mem_univ, and_true] at hp hp' heq
    have hx' : x' = φ (-e' + e) x := by
      rw [h.add, heq, ← h.add, neg_add_cancel, h.zero]
    have hfix : r (φ (-e' + e) x) = φ (-e' + e) x := by rw [← hx']; exact hp'.2
    have h0 := h.fix_unique hp.1 hp.2 hfix
    rw [neg_add_eq_zero] at h0
    subst h0
    rw [neg_add_cancel, h.zero] at hx'
    rw [hx']
  · intro y hy
    simp only [invSet, mem_filter] at hy
    obtain ⟨e, he⟩ := hy.2
    obtain ⟨f, hf⟩ := h.fix_exists hy.1 he
    refine ⟨(φ f y, -f), ?_, ?_⟩
    · simp only [fixSet, mem_product, mem_filter, mem_univ, and_true]
      exact ⟨h.memφ y hy.1 f, hf⟩
    · simp only
      rw [← h.add, neg_add_cancel, h.zero]

lemma card_y (h : TSet φ r a X) : (ySet φ r X).card + (invSet φ r X).card = X.card := by
  have := card_filter_add_card_filter_not (s := X) (p := fun x => ∃ e, r x = φ e x)
  rw [← this, add_comm]
  rfl

lemma y_mem (_h : TSet φ r a X) {y : β} (hy : y ∈ ySet φ r X) :
    y ∈ X ∧ ∀ e, r y ≠ φ e y := by
  simp only [ySet, mem_filter, not_exists] at hy
  exact hy

lemma y_phi (h : TSet φ r a X) {y : β} (hy : y ∈ ySet φ r X) (e : E5) : φ e y ∈ ySet φ r X := by
  obtain ⟨hyX, hy'⟩ := h.y_mem hy
  simp only [ySet, mem_filter, not_exists]
  refine ⟨h.memφ y hyX e, fun g hg => ?_⟩
  apply hy' (g + e - a e)
  rw [h.conj, ← h.add] at hg
  have : φ (-(a e)) (φ (a e) (r y)) = φ (-(a e)) (φ (g + e) y) := by rw [hg]
  rw [← h.add, ← h.add, neg_add_cancel, h.zero] at this
  rw [this]
  exact congrArg (fun t => φ t y) (by abel)

lemma y_r (h : TSet φ r a X) {y : β} (hy : y ∈ ySet φ r X) : r y ∈ ySet φ r X := by
  obtain ⟨hyX, hy'⟩ := h.y_mem hy
  simp only [ySet, mem_filter, not_exists]
  refine ⟨h.memr y hyX, fun g hg => ?_⟩
  -- `y = r (r (r y)) = φ (a g + g) (r y)`
  have h3 : y = φ (a g + g) (r y) := by
    have e1 : (r ^ 3) y = y := by rw [h.r3, Equiv.Perm.one_apply]
    simp only [pow_succ, pow_one, Equiv.Perm.mul_apply] at e1
    rw [hg, h.conj, hg, ← h.add] at e1
    exact e1.symm
  apply hy' (-(a g + g))
  conv_rhs => rw [h3, ← h.add, neg_add_cancel, h.zero]

lemma y_rpow (h : TSet φ r a X) {y : β} (hy : y ∈ ySet φ r X) (n : ℕ) :
    (r ^ n) y ∈ ySet φ r X := by
  induction n with
  | zero => simpa using hy
  | succ n ih => rw [pow_succ', Equiv.Perm.mul_apply]; exact h.y_r ih

lemma y_pow_mod (h : TSet φ r a X) {y : β} (hy : y ∈ ySet φ r X) {m : ℕ} {c : E5}
    (hm : (r ^ m) y = φ c y) : m % 3 = 0 := by
  obtain ⟨hyX, hy'⟩ := h.y_mem hy
  rw [h.rpow_mod] at hm
  have hlt : m % 3 < 3 := Nat.mod_lt _ (by norm_num)
  interval_cases hk : m % 3
  · rfl
  · exact absurd (by simpa using hm) (hy' c)
  · exfalso
    apply hy' ((⇑a)^[2] c + c)
    have e1 : r y = (r ^ 2) ((r ^ 2) y) := by
      rw [← Equiv.Perm.mul_apply, ← pow_add, h.rpow_mod]
      norm_num
    rw [e1, hm, h.rpow_phi, hm, ← h.add]

/-- The orbits of the group generated by `E` and `r` on the non-invariant part. -/
def ySetoid (h : TSet φ r a X) : Setoid {y // y ∈ ySet φ r X} where
  r y z := ∃ (f : E5) (k : ℕ), z.1 = φ f ((r ^ k) y.1)
  iseqv := by
    refine ⟨fun y => ⟨0, 0, by simp [h.zero]⟩, ?_, ?_⟩
    · rintro y z ⟨f, k, hz⟩
      refine ⟨-((⇑a)^[2 * k] f), 2 * k, ?_⟩
      have a2 : (r ^ (2 * k)) ((r ^ k) y.1) = y.1 := by
        rw [← Equiv.Perm.mul_apply, ← pow_add, show 2 * k + k = 3 * k by ring, h.rpow3]
      rw [hz, h.rpow_phi, a2, ← h.add, neg_add_cancel, h.zero]
    · rintro y z w ⟨f, k, hz⟩ ⟨g, j, hw⟩
      refine ⟨g + (⇑a)^[j] f, j + k, ?_⟩
      rw [hw, hz, h.rpow_phi, pow_add, Equiv.Perm.mul_apply, h.add]

lemma inj_pow (h : TSet φ r a X) {y : β} (hy : y ∈ ySet φ r X) {f f' : E5} {k k' : ℕ}
    (hk : k < 3) (hk' : k' < 3) (heq : φ f ((r ^ k) y) = φ f' ((r ^ k') y)) :
    k = k' ∧ f = f' := by
  have e1 := congrArg (r ^ (2 * k')) heq
  have a1 : (r ^ (2 * k')) ((r ^ k) y) = (r ^ (2 * k' + k)) y := by
    rw [pow_add, Equiv.Perm.mul_apply]
  have a2 : (r ^ (2 * k')) ((r ^ k') y) = y := by
    rw [← Equiv.Perm.mul_apply, ← pow_add, show 2 * k' + k' = 3 * k' by ring, h.rpow3]
  rw [h.rpow_phi, h.rpow_phi, a1, a2] at e1
  have e2 : (r ^ (2 * k' + k)) y = φ (-((⇑a)^[2 * k'] f) + (⇑a)^[2 * k'] f') y := by
    rw [h.add, ← e1, ← h.add, neg_add_cancel, h.zero]
  have hm := h.y_pow_mod hy e2
  have hkk : k = k' := by omega
  subst hkk
  exact ⟨rfl, h.cancel (h.memrpow (h.y_mem hy).1 k) heq⟩

lemma rsucc (h : TSet φ r a X) (k : ZMod 3) (x : β) : (r ^ (k + 1).val) x = r ((r ^ k.val) x) := by
  rw [ZMod.val_add, ← h.rpow_mod, show (1 : ZMod 3).val = 1 from rfl, pow_succ',
    Equiv.Perm.mul_apply]

lemma not_y (h : TSet φ r a X) {w : β} (hw : r w = w) (c : E5) : φ c w ∉ ySet φ r X := by
  intro hz
  apply (h.y_mem hz).2 (a c - c)
  rw [h.conj, hw, ← h.add, sub_add_cancel]

/-- **Equivariant representatives** (Lemma 6.1, the indexing `Gen = Fin 7 ⊕ (Fin 6 × ℤ₃)`):
the `25` orbits of `E` on `X` have representatives `g u` with `r (g u) = g (rot u)`, the `7`
fixed points `en i` of `r` and six `3`-cycles; every point of `X` is `φ f (g u)` for exactly one
`(u, f)`. -/
theorem exists_transversal (h : TSet φ r a X) (hX : X.card = 625) (en : Fin 7 → β)
    (hen : ∀ x, (x ∈ X ∧ r x = x) ↔ ∃ i, en i = x) (heninj : Function.Injective en) :
    ∃ g : Gen → β, (∀ u, g u ∈ X) ∧ (∀ u, r (g u) = g (rot u)) ∧ (∀ i, g (.inl i) = en i) ∧
      (∀ u u' f f', φ f (g u) = φ f' (g u') → u = u' ∧ f = f') ∧
      (∀ x ∈ X, ∃ u f, φ f (g u) = x) := by
  have hF : (fixSet r X).card = 7 := by
    have : fixSet r X = univ.image en := by
      ext x
      simp only [fixSet, mem_filter, mem_image, mem_univ, true_and]
      exact hen x
    rw [this, card_image_of_injective _ heninj, card_univ, Fintype.card_fin]
  have hY : (ySet φ r X).card = 450 := by
    have := h.card_y
    rw [h.card_inv, hF, hX] at this
    omega
  let s := h.ySetoid
  let Ψ : Quotient s × E5 × ZMod 3 → {y // y ∈ ySet φ r X} := fun t =>
    ⟨φ t.2.1 ((r ^ t.2.2.val) t.1.out.1), h.y_phi (h.y_rpow t.1.out.2 _) _⟩
  have hΨinj : Function.Injective Ψ := by
    rintro ⟨q, f, k⟩ ⟨q', f', k'⟩ heq
    have heq' : φ f ((r ^ k.val) q.out.1) = φ f' ((r ^ k'.val) q'.out.1) :=
      congrArg Subtype.val heq
    have hqq : q = q' := by
      rw [← Quotient.out_equiv_out]
      have h1 : q.out ≈ Ψ (q, f, k) :=
        (⟨f, k.val, rfl⟩ : ∃ (f0 : E5) (k0 : ℕ), (Ψ (q, f, k)).1 = φ f0 ((r ^ k0) q.out.1))
      have h2 : q'.out ≈ Ψ (q, f, k) :=
        (⟨f', k'.val, heq'⟩ : ∃ (f0 : E5) (k0 : ℕ), (Ψ (q, f, k)).1 = φ f0 ((r ^ k0) q'.out.1))
      exact Setoid.trans h1 (Setoid.symm h2)
    subst hqq
    obtain ⟨hk, hf⟩ := h.inj_pow q.out.2 (ZMod.val_lt k) (ZMod.val_lt k') heq'
    obtain rfl := ZMod.val_injective 3 hk
    rw [hf]
  have hΨsurj : Function.Surjective Ψ := by
    intro y
    obtain ⟨f, k, hk⟩ : ∃ (f : E5) (k : ℕ), y.1 = φ f ((r ^ k) (⟦y⟧ : Quotient s).out.1) :=
      Quotient.mk_out y
    refine ⟨(⟦y⟧, f, (k : ZMod 3)), Subtype.ext ?_⟩
    show φ f ((r ^ (k : ZMod 3).val) (⟦y⟧ : Quotient s).out.1) = y.1
    rw [ZMod.val_natCast, ← h.rpow_mod, hk]
  have hQ : Fintype.card (Quotient s) = 6 := by
    have := Fintype.card_of_bijective ⟨hΨinj, hΨsurj⟩
    rw [Fintype.card_prod, Fintype.card_prod, Fintype.card_coe, hY,
      show Fintype.card E5 = 25 from rfl, ZMod.card] at this
    omega
  let e := Fintype.equivFinOfCardEq hQ
  let g : Gen → β := Sum.elim en fun ck => (r ^ ck.2.val) (e.symm ck.1).out.1
  refine ⟨g, ?_, ?_, fun i => rfl, ?_, ?_⟩
  · rintro (i | ⟨c, k⟩)
    · exact ((hen _).2 ⟨i, rfl⟩).1
    · exact (h.y_mem (h.y_rpow (e.symm c).out.2 _)).1
  · rintro (i | ⟨c, k⟩)
    · exact ((hen _).2 ⟨i, rfl⟩).2
    · show r ((r ^ k.val) (e.symm c).out.1) = (r ^ (k + 1).val) (e.symm c).out.1
      rw [h.rsucc]
  · rintro (i | ⟨c, k⟩) (i' | ⟨c', k'⟩) f f' heq
    · have wi := (hen _).2 ⟨i, rfl⟩
      have wi' := (hen _).2 ⟨i', rfl⟩
      change φ f (en i) = φ f' (en i') at heq
      have hx : en i' = φ (-f' + f) (en i) := by
        rw [h.add, heq, ← h.add, neg_add_cancel, h.zero]
      have hfix : r (φ (-f' + f) (en i)) = φ (-f' + f) (en i) := by rw [← hx]; exact wi'.2
      have h0 := h.fix_unique wi.1 wi.2 hfix
      rw [neg_add_eq_zero] at h0
      subst h0
      rw [neg_add_cancel, h.zero] at hx
      exact ⟨by rw [heninj hx], rfl⟩
    · exfalso
      change φ f (en i) = φ f' ((r ^ k'.val) (e.symm c').out.1) at heq
      have hz := h.y_rpow (e.symm c').out.2 k'.val
      have hx : (r ^ k'.val) (e.symm c').out.1 = φ (-f' + f) (en i) := by
        rw [h.add, heq, ← h.add, neg_add_cancel, h.zero]
      rw [hx] at hz
      exact h.not_y ((hen _).2 ⟨i, rfl⟩).2 _ hz
    · exfalso
      change φ f ((r ^ k.val) (e.symm c).out.1) = φ f' (en i') at heq
      have hz := h.y_rpow (e.symm c).out.2 k.val
      have hx : (r ^ k.val) (e.symm c).out.1 = φ (-f + f') (en i') := by
        rw [h.add, ← heq, ← h.add, neg_add_cancel, h.zero]
      rw [hx] at hz
      exact h.not_y ((hen _).2 ⟨i', rfl⟩).2 _ hz
    · have := @hΨinj (e.symm c, f, k) (e.symm c', f', k') (Subtype.ext heq)
      simp only [Prod.mk.injEq] at this
      obtain ⟨h1, h2, h3⟩ := this
      exact ⟨by rw [e.symm.injective h1, h3], h2⟩
  · intro x hx
    by_cases hinv : ∃ e, r x = φ e x
    · obtain ⟨e0, he0⟩ := hinv
      obtain ⟨f, hf⟩ := h.fix_exists hx he0
      obtain ⟨i, hi⟩ := (hen _).1 ⟨h.memφ x hx f, hf⟩
      refine ⟨.inl i, -f, ?_⟩
      show φ (-f) (en i) = x
      rw [hi, ← h.add, neg_add_cancel, h.zero]
    · have hy : x ∈ ySet φ r X := mem_filter.2 ⟨hx, hinv⟩
      obtain ⟨⟨q, f, k⟩, hq⟩ := hΨsurj ⟨x, hy⟩
      refine ⟨.inr (e q, k), f, ?_⟩
      have := congrArg Subtype.val hq
      show φ f ((r ^ k.val) (e.symm (e q)).out.1) = x
      rw [e.symm_apply_apply]
      exact this

/-- **One `3`-cycle of orbits** (the side orbits, the pencils): if `|X| = 75` and `r` has no
fixed point in `X`, every point of `X` is uniquely `φ f (r^k y)`, for any `y ∈ X`. -/
theorem exists_cycle (h : TSet φ r a X) (hX : X.card = 75) (hfix : ∀ x ∈ X, r x ≠ x) {y : β}
    (hy : y ∈ X) :
    (∀ x ∈ X, ∃ (f : E5) (k : ZMod 3), φ f ((r ^ k.val) y) = x) ∧
      ∀ (f f' : E5) (k k' : ZMod 3), φ f ((r ^ k.val) y) = φ f' ((r ^ k'.val) y) →
        k = k' ∧ f = f' := by
  have hyY : y ∈ ySet φ r X := by
    simp only [ySet, mem_filter]
    refine ⟨hy, fun ⟨e, he⟩ => ?_⟩
    obtain ⟨f, hf⟩ := h.fix_exists hy he
    exact hfix _ (h.memφ y hy f) hf
  have hinj : ∀ (f f' : E5) (k k' : ZMod 3), φ f ((r ^ k.val) y) = φ f' ((r ^ k'.val) y) →
      k = k' ∧ f = f' := by
    intro f f' k k' heq
    obtain ⟨hk, hf⟩ := h.inj_pow hyY (ZMod.val_lt k) (ZMod.val_lt k') heq
    exact ⟨ZMod.val_injective 3 hk, hf⟩
  refine ⟨fun x hx => ?_, hinj⟩
  set O := (univ : Finset (E5 × ZMod 3)).image fun p => φ p.1 ((r ^ p.2.val) y)
  have hO : O.card = 75 := by
    rw [card_image_of_injective _ fun p q hpq => ?_]
    · rfl
    · obtain ⟨h1, h2⟩ := hinj p.1 q.1 p.2 q.2 hpq
      exact Prod.ext h2 h1
  have hsub : O ⊆ X := by
    intro z hz
    obtain ⟨p, -, rfl⟩ := mem_image.1 hz
    exact h.memφ _ (h.memrpow hy _) _
  have heq := eq_of_subset_of_card_le hsub (by rw [hO, hX])
  rw [← heq] at hx
  obtain ⟨p, -, hp⟩ := mem_image.1 hx
  exact ⟨p.1, p.2, hp⟩

end TSet

end Order26.G75
