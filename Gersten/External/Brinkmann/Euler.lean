module

public import Gersten.External.Brinkmann.Merge
public import Gersten.External.Brinkmann.Retract
public import Mathlib.Data.ZMod.Basic
import Mathlib.Data.Fintype.BigOperators
import Mathlib.GroupTheory.FreeGroup.NielsenSchreier
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Tactic.Ring
import Mathlib.Algebra.Field.ZMod
import Mathlib.Algebra.Order.BigOperators.Group.Finset

/-!
# The number of types

The number of types of edges is at most `k - 1` plus the number of orbits of fibers with trivial
stabilizer. We count homomorphisms to `ℤ/2`.
-/

@[expose] public section

namespace Gersten.Brinkmann

variable {F V ι : Type*} [Group F] [MulAction F V] {d : V → V → ℕ} {n : ι → V → V → ℕ}
  {N : ι → ι → ℕ} {α : MulAut F} {h : V → V}

namespace IsRep

lemma isEdgeCount_sum [Fintype ι] (hR : IsRep α d n N h) :
    IsEdgeCount F d fun x y ↦ ∑ i, n i x y where
  comm x y := Finset.sum_congr rfl fun i _ ↦ (hR.count i).comm x y
  smul γ x y := Finset.sum_congr rfl fun i _ ↦ (hR.count i).smul γ x y
  le_one x y hxy := by
    by_cases h0 : ∀ i, n i x y = 0
    · simp [h0]
    · push Not at h0
      obtain ⟨i, hi⟩ := h0
      rw [Finset.sum_eq_single i (fun j _ hj ↦ by
        by_contra hj'; exact hj (hR.disjoint x y j i hxy hj' hi)) (by simp)]
      exact (hR.count i).le_one x y hxy
  add a x b hx := by
    rw [← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun i _ ↦ (hR.count i).add a x b hx

lemma sum_eq_zero_iff [Fintype ι] {x y : V} : ∑ i, n i x y = 0 ↔ SameFiber n x y := by
  simp [SameFiber]

/-- Fibers up to translation. -/
def fiberSetoid (hR : IsRep α d n N h) : Setoid V where
  r x y := ∃ γ : F, SameFiber n x (γ • y)
  iseqv :=
    { refl x := ⟨1, by rw [one_smul]; exact hR.sameFiber_refl x⟩
      symm {x y} := fun ⟨γ, hγ⟩ ↦ ⟨γ⁻¹, by
        rw [← hR.sameFiber_smul γ, smul_inv_smul]; exact hR.sameFiber_symm hγ⟩
      trans {x y z} := fun ⟨γ, hγ⟩ ⟨δ, hδ⟩ ↦ ⟨γ * δ, by
        rw [mul_smul]; exact hR.sameFiber_trans hγ ((hR.sameFiber_smul γ).mpr hδ)⟩ }

lemma finite_quotient (hR : IsRep α d n N h) : Finite (Quotient hR.fiberSetoid) := by
  obtain ⟨S, hS, hS'⟩ := hR.action.exists_finite
  have := hS.to_subtype
  refine Finite.of_surjective (fun x : S ↦ Quotient.mk hR.fiberSetoid x) fun q ↦ ?_
  obtain ⟨x, rfl⟩ := Quotient.exists_rep q
  obtain ⟨γ, hγ⟩ := hS' x
  exact ⟨⟨_, hγ⟩, Quotient.sound ⟨γ, hR.sameFiber_refl _⟩⟩

/-- The fiber of `v` has trivial stabilizer. -/
def IsFreeFiber (F : Type*) [Group F] [MulAction F V] (n : ι → V → V → ℕ) (v : V) : Prop :=
  ∀ γ : F, SameFiber n v (γ • v) → γ = 1

end IsRep

lemma exists_hom_ne_one {k : ℕ} (A : Subgroup (FreeGroup (Fin k))) (hA : A ≠ ⊥) :
    ∃ (ψ : A →* Multiplicative (ZMod 2)) (a : A), ψ a ≠ 1 := by
  let b := IsFreeGroup.basis A
  by_cases hI : IsEmpty (IsFreeGroup.Generators A)
  · refine absurd ((Subgroup.eq_bot_iff_forall A).mpr fun x hx ↦ ?_) hA
    have h1 : b.repr ⟨x, hx⟩ = b.repr 1 := Subsingleton.elim _ _
    exact congrArg Subtype.val (b.repr.injective h1)
  · obtain ⟨g⟩ := not_isEmpty_iff.mp hI
    refine ⟨b.lift fun _ ↦ .ofAdd 1, b g, ?_⟩
    simp

theorem IsRep.card_add_le {k : ℕ} [MulAction (FreeGroup (Fin k)) V] [Fintype ι]
    {α : MulAut (FreeGroup (Fin k))} (hR : IsRep α d n N h) (hV : Nonempty V)
    [Fintype (Quotient hR.fiberSetoid)]
    [Fintype {q : Quotient hR.fiberSetoid // IsFreeFiber (FreeGroup (Fin k)) n q.out}] :
    Fintype.card ι + 1 ≤
      k + Fintype.card
        {q : Quotient hR.fiberSetoid // IsFreeFiber (FreeGroup (Fin k)) n q.out} := by
  classical
  have hd := hR.dist
  have hF := hR.action
  have he := hR.isEdgeCount_sum
  set Q := Quotient hR.fiberSetoid with hQ
  obtain ⟨o⟩ := hV
  -- Labels for the fibers with nontrivial stabilizer.
  have hlab (q : {q : Q // ¬IsFreeFiber (FreeGroup (Fin k)) n q.out}) :
      ∃ (a : FreeGroup (Fin k)) (f : V → ZMod 2) (χ : V → V → ZMod 2),
        SameFiber n q.1.out (a • q.1.out) ∧ f (a • q.1.out) ≠ f q.1.out ∧
        (∀ x y, SameFiber n q.1.out x → SameFiber n q.1.out y → χ x y = f y - f x) ∧
        (∀ x y, χ y x = -χ x y) ∧ (∀ (δ : FreeGroup (Fin k)) x y, χ (δ • x) (δ • y) = χ x y) ∧
        ∀ x y, (¬∃ γ : FreeGroup (Fin k), SameFiber n q.1.out (γ • x) ∧
          SameFiber n q.1.out (γ • y)) → χ x y = 0 := by
    obtain ⟨l, c, hl, hc1, hc2, hc3, hc4⟩ := exists_fiberLabel he hd hF q.1.out
    simp only [sum_eq_zero_iff] at hc1 hc4
    obtain ⟨ψ, a, ha⟩ := exists_hom_ne_one (fiberStab he hd q.1.out) fun h1 ↦ q.2 fun γ hγ ↦ by
      have h2 : γ ∈ fiberStab he hd q.1.out := mem_fiberStab.mpr (sum_eq_zero_iff.mpr hγ)
      rwa [h1, Subgroup.mem_bot] at h2
    refine ⟨a, fun x ↦ (ψ (l x)).toAdd, fun x y ↦ (ψ (c x y)).toAdd,
      sum_eq_zero_iff.mp (mem_fiberStab.mp a.2), fun h1 ↦ ha ?_, fun x y hx hy ↦ ?_, fun x y ↦ ?_,
      fun δ x y ↦ by simp only [hc3], fun x y hxy ↦ by simp [hc4 x y hxy]⟩
    · have h2 := hl a q.1.out
      rw [Subgroup.smul_def] at h2
      beta_reduce at h1
      rw [h2, map_mul, toAdd_mul] at h1
      exact Multiplicative.toAdd.injective (by simpa using h1)
    · simp only [hc1 x y hx hy, map_mul, map_inv, toAdd_mul, toAdd_inv]; ring
    · simp only [hc2 x y, map_inv, toAdd_inv]
  choose a f χ ha hfa hχ1 hχ2 hχ3 hχ4 using hlab
  let A := (ι → ZMod 2) × ({q : Q // ¬IsFreeFiber (FreeGroup (Fin k)) n q.out} → ZMod 2)
  let lab (c : A) (x y : V) : ZMod 2 := ∑ i, c.1 i * n i x y + ∑ q, c.2 q * χ q x y
  have hlab2 (c : A) (x y : V) : lab c y x = -lab c x y := by
    simp only [lab, neg_add, ← Finset.sum_neg_distrib]
    refine congrArg₂ _ (Finset.sum_congr rfl fun i _ ↦ ?_) (Finset.sum_congr rfl fun q _ ↦ ?_)
    · rw [(hR.count i).comm, ZModModule.neg_eq_self]
    · rw [hχ2, mul_neg]
  have hpot (c : A) : ∃ g : V → ZMod 2, g o = 0 ∧ ∀ x y, d x y = 1 → g y = g x + lab c x y := by
    obtain ⟨g, h1, h2⟩ := hd.exists_potential (G := Multiplicative (ZMod 2))
      (fun x y ↦ .ofAdd (lab c x y)) (fun x y ↦ by rw [hlab2, ofAdd_neg]) o
    exact ⟨fun x ↦ (g x).toAdd, by simp [h1], fun x y hxy ↦ by simp [h2 x y hxy]⟩
  choose g hg0 hg using hpot
  let z (q : Q) : V := if q = Quotient.mk _ o then o else q.out
  have hz (x : V) : ∃ γ : FreeGroup (Fin k), SameFiber n x (γ • z (Quotient.mk _ x)) := by
    by_cases hx : (Quotient.mk hR.fiberSetoid x) = Quotient.mk _ o
    · simp only [z, hx, ite_true]
      exact Quotient.exact hx
    · simp only [z, hx, ite_false]
      exact hR.fiberSetoid.symm (Quotient.mk_out x)
  let Φ (c : A) : (Fin k → ZMod 2) × ({q : Q // q ≠ Quotient.mk _ o} → ZMod 2) :=
    (fun j ↦ g c (FreeGroup.of j • o), fun q ↦ g c (z q))
  have hΦ : Function.Injective Φ := by
    intro c c' hcc'
    simp only [Φ, Prod.mk.injEq, funext_iff, Subtype.forall] at hcc'
    set G : V → ZMod 2 := fun x ↦ g c x - g c' x with hG
    set D : A := c - c' with hD
    have hG0 : G o = 0 := by simp [hG, hg0]
    have hG1 (x y : V) (hxy : d x y = 1) : G y = G x + lab D x y := by
      have : lab D x y = lab c x y - lab c' x y := by
        have h1 : ∑ i, D.1 i * n i x y = ∑ i, c.1 i * n i x y - ∑ i, c'.1 i * n i x y := by
          rw [← Finset.sum_sub_distrib]; exact Finset.sum_congr rfl fun i _ ↦ sub_mul _ _ _
        have h2 : ∑ q, D.2 q * χ q x y = ∑ q, c.2 q * χ q x y - ∑ q, c'.2 q * χ q x y := by
          rw [← Finset.sum_sub_distrib]; exact Finset.sum_congr rfl fun i _ ↦ sub_mul _ _ _
        simp only [lab, h1, h2]; ring
      simp only [hG, hg c x y hxy, hg c' x y hxy, this]; ring
    have hlabs (γ : FreeGroup (Fin k)) (x y : V) : lab D (γ • x) (γ • y) = lab D x y := by
      simp only [lab, (hR.count _).smul, hχ3]
    have hG2 (γ : FreeGroup (Fin k)) (x : V) : G (γ • x) = G (γ • o) + G x := by
      induction x using hd.induction_on o with
      | h0 => rw [hG0, add_zero]
      | h x y hxy _ ih =>
        rw [hG1 _ _ ((hF.dist_smul γ x y).trans hxy), hlabs, ih, hG1 _ _ hxy, add_assoc]
    -- The function is invariant, because it is invariant under the generators.
    have hG3 (γ : FreeGroup (Fin k)) : G (γ • o) = 0 := by
      let r : FreeGroup (Fin k) →* Multiplicative (ZMod 2) :=
        MonoidHom.mk' (fun γ ↦ .ofAdd (G (γ • o))) fun γ δ ↦ by rw [mul_smul, hG2, ofAdd_add]
      have hr : r = 1 := FreeGroup.ext_hom _ _ fun j ↦ by
        have := hcc'.1 j
        simp [r, hG, this]
      have := DFunLike.congr_fun hr γ
      simpa [r] using this
    have hG4 (q : Q) : G (z q) = 0 := by
      by_cases hq : q = Quotient.mk _ o
      · simp only [z, hq, ite_true, hG0]
      · simp only [hG, hcc'.2 q hq, sub_self]
    -- The labels of the stabilizers vanish.
    have hlab0 (q : {q : Q // ¬IsFreeFiber (FreeGroup (Fin k)) n q.out}) (x y : V)
        (hx : SameFiber n q.1.out x) (hy : SameFiber n q.1.out y) :
        lab D x y = D.2 q * (f q y - f q x) := by
      have hxy := hR.sameFiber_trans (hR.sameFiber_symm hx) hy
      simp only [lab, hxy _, Nat.cast_zero, mul_zero, Finset.sum_const_zero, zero_add]
      rw [Finset.sum_eq_single q (fun q' _ hq' ↦ ?_) (by simp), hχ1 q x y hx hy]
      rw [hχ4 q' x y fun ⟨γ, h1, _⟩ ↦ hq' (Subtype.ext ?_), mul_zero]
      rw [← Quotient.out_eq q'.1, ← Quotient.out_eq q.1]
      exact Quotient.sound ⟨γ, hR.sameFiber_trans h1
        ((hR.sameFiber_smul γ).mpr (hR.sameFiber_symm hx))⟩
    have hD2 (q : {q : Q // ¬IsFreeFiber (FreeGroup (Fin k)) n q.out}) : D.2 q = 0 := by
      have h1 (x : V) : SameFiber n q.1.out x →
          G x = G q.1.out + D.2 q * (f q x - f q q.1.out) := by
        induction x using hd.induction_on q.1.out with
        | h0 => intro; simp
        | h x y hxy hb ih =>
          intro hy
          have hx : SameFiber n q.1.out x := fun i ↦ by
            have := (hR.count i).add _ _ _ hb; have := hy i; omega
          rw [hG1 x y hxy, ih hx, hlab0 q x y hx hy]; ring
      have h2 := h1 _ (ha q)
      rw [hG2, hG3, zero_add, left_eq_add] at h2
      exact (mul_eq_zero.mp h2).resolve_right (sub_ne_zero.mpr (hfa q))
    have hlab1 (x y : V) : lab D x y = ∑ i, D.1 i * n i x y := by
      simp only [lab, hD2, zero_mul, Finset.sum_const_zero, add_zero]
    have hG5 (x : V) : G x = 0 := by
      have h1 (x y : V) : SameFiber n x y → G y = G x := by
        induction y using hd.induction_on x with
        | h0 => intro; rfl
        | h y y' hyy' hb ih =>
          intro hy
          have h2 (i : ι) : n i x y = 0 ∧ n i y y' = 0 := by
            have := (hR.count i).add _ _ _ hb; have := hy i; omega
          rw [hG1 y y' hyy', ih fun i ↦ (h2 i).1, hlab1]
          simp [h2]
      obtain ⟨γ, hγ⟩ := hz x
      rw [← h1 _ _ hγ, hG2, hG3, hG4, add_zero]
    have hD1 (i : ι) : D.1 i = 0 := by
      obtain ⟨x, y, hxy, hi⟩ := hR.exists_edge i
      have h1 := hG1 x y hxy
      rw [hG5, hG5, zero_add, hlab1, Finset.sum_eq_single i (fun j _ hj ↦ by
        have : n j x y = 0 := by
          by_contra hj'; exact hj (hR.disjoint x y j i hxy hj' hi)
        simp [this]) (by simp)] at h1
      have h2 : n i x y = 1 := by have := (hR.count i).le_one x y hxy; omega
      simpa [h2] using h1.symm
    exact sub_eq_zero.mp (Prod.ext (funext hD1) (funext hD2))
  have hcard := Fintype.card_le_of_injective Φ hΦ
  simp only [A, Fintype.card_prod, Fintype.card_fun, ZMod.card, Fintype.card_fin, ← pow_add]
    at hcard
  have h1 := (Nat.pow_le_pow_iff_right (by omega)).mp hcard
  have h2 := Fintype.card_subtype_compl
    fun q : Q ↦ IsFreeFiber (FreeGroup (Fin k)) n q.out
  have h3 := Fintype.card_subtype_le fun q : Q ↦ IsFreeFiber (FreeGroup (Fin k)) n q.out
  have h4 : Fintype.card {q : Q // q ≠ Quotient.mk _ o} = Fintype.card Q - 1 := by
    rw [← Fintype.card_subtype_eq (Quotient.mk hR.fiberSetoid o)]
    exact Fintype.card_subtype_compl _
  have h5 : 0 < Fintype.card Q := Fintype.card_pos_iff.mpr ⟨Quotient.mk _ o⟩
  simp only [← Nat.card_eq_fintype_card] at h1 h2 h3 h4 h5 ⊢
  generalize hj : Nat.card {q : Q // IsFreeFiber (FreeGroup (Fin k)) n q.out} = j at h2 h3
  have hj' : Nat.card {q : Q // IsFreeFiber (FreeGroup (Fin k)) n (Quotient.out q)} = j := hj
  clear hcard
  omega

end Gersten.Brinkmann
