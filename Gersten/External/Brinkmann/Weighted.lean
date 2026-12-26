module

public import Gersten.External.Brinkmann.Rep
public import Gersten.External.Brinkmann.Weight
public import Mathlib.Basic.Real.Basic
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Data.Fintype.Quotient
import Mathlib.Data.Set.Finite.Lattice

/-!
# Types of edges from a weight

An invariant weight on the edges of a tree has finitely many orbits of positive edges.
-/

@[expose] public section

namespace Gersten.Brinkmann

universe u

variable {F : Type*} {V : Type u} [Group F] [MulAction F V] {d : V → V → ℕ} {α : MulAut F}
  {h : V → V}

lemma isTreeAction_of_finite (hd : IsTreeDist d)
    (h1 : ∀ (γ : F) x y, d x y = 1 → d (γ • x) (γ • y) = 1)
    (hfree : ∀ (γ : F) (x : V), γ • x = x → γ = 1)
    (hS : ∃ S : Set V, S.Finite ∧ ∀ x, ∃ γ : F, γ • x ∈ S) {R : Set (V × V)} (hR : R.Finite)
    (hR' : ∀ x y, d x y = 1 → ∃ γ : F, (γ • x, γ • y) ∈ R) : IsTreeAction F d where
  dist_smul γ x y := by
    have key (γ : F) (x y : V) : d (γ • x) (γ • y) ≤ d x y := by
      simpa using hd.le_mul_of_step hd.self hd.triangle (γ • ·) (K := 1)
        (fun u v huv ↦ (h1 γ u v huv).le) x y
    exact (key γ x y).antisymm (by simpa using key γ⁻¹ (γ • x) (γ • y))
  free := hfree
  exists_finite := hS
  finite_ball x n := by
    classical
    have hsphere (x : V) : {y | d x y = 1}.Finite := by
      let f (p : V × V) : V := if h : ∃ γ : F, γ • x = p.1 then h.choose⁻¹ • p.2 else x
      refine (hR.image f).subset fun y hy ↦ ?_
      obtain ⟨γ, hγ⟩ := hR' x y hy
      refine ⟨_, hγ, ?_⟩
      have h : ∃ γ' : F, γ' • x = γ • x := ⟨γ, rfl⟩
      have h2 : h.choose = γ := by
        have h3 : (γ⁻¹ * h.choose) • x = x := by
          rw [mul_smul, h.choose_spec, inv_smul_smul]
        exact (inv_mul_eq_one.mp (hfree _ _ h3)).symm
      simp only [f, dite_eq_left h, h2, inv_smul_smul]
    induction n with
    | zero => exact (Set.finite_singleton x).subset fun y hy ↦
        ((hd.eq_zero_iff x y).mp (Nat.le_zero.mp hy)).symm
    | succ n ih =>
      refine (ih.union (ih.biUnion fun y _ ↦ hsphere y)).subset fun y (hy : d x y ≤ n + 1) ↦ ?_
      by_cases h2 : d x y ≤ n
      · exact .inl h2
      · obtain ⟨z, h3, h4⟩ := hd.exists_step y x fun h ↦ by rw [h, hd.self] at h2; omega
        refine .inr (Set.mem_biUnion (x := z) ?_ ((hd.comm z y).trans h3))
        have := hd.comm x y; have := hd.comm x z
        change d x z ≤ n
        unfold Btw at h4; omega

theorem exists_isRep_of_weight {W : V → V → ℝ} (hd : IsTreeDist d) (hF : IsTreeAction F d)
    (hW : IsAdditive d W) (h0 : ∀ x, W x x = 0) (hs : ∀ x y, W x y = W y x)
    (hinv : ∀ (γ : F) x y, W (γ • x) (γ • y) = W x y) (hpos : ∀ x y, d x y = 1 → 0 ≤ W x y)
    (hh : ∀ (γ : F) x, h (γ • x) = α γ • h x)
    (hz : ∀ x y, d x y = 1 → W x y = 0 → W (h x) (h y) = 0)
    (hm : ∀ v, ∃ γ : F, W v (γ • v) ≠ 0) :
    ∃ (ι : Type u) (_ : Fintype ι) (n : ι → V → V → ℕ) (N : ι → ι → ℕ) (w : ι → ℝ),
      IsRep α d n N h ∧ (∀ i, 0 < w i) ∧ ∀ x y, W x y = ∑ i, w i * n i x y := by
  classical
  let T := {g : V × V // d g.1 g.2 = 1 ∧ W g.1 g.2 ≠ 0}
  let s : Setoid T :=
    { r g g' := ∃ γ : F, (γ • g.1.1 = g'.1.1 ∧ γ • g.1.2 = g'.1.2) ∨
        (γ • g.1.1 = g'.1.2 ∧ γ • g.1.2 = g'.1.1)
      iseqv :=
        { refl g := ⟨1, .inl ⟨one_smul _ _, one_smul _ _⟩⟩
          symm {g g'} := fun ⟨γ, h⟩ ↦ ⟨γ⁻¹, by
            rcases h with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> simp [← h1, ← h2]⟩
          trans {g g' g''} := fun ⟨γ, h⟩ ⟨δ, h'⟩ ↦ ⟨δ * γ, by
            rcases h with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> rcases h' with ⟨h3, h4⟩ | ⟨h3, h4⟩ <;>
              simp [mul_smul, h1, h2, h3, h4]⟩ } }
  let ι := Quotient s
  have hmk {g g' : T} (γ : F) (h : (γ • g.1.1 = g'.1.1 ∧ γ • g.1.2 = g'.1.2) ∨
      (γ • g.1.1 = g'.1.2 ∧ γ • g.1.2 = g'.1.1)) : Quotient.mk s g = Quotient.mk s g' :=
    Quotient.sound ⟨γ, h⟩
  have hfin : Finite ι := by
    obtain ⟨S, hS, hS'⟩ := hF.exists_finite
    have h1 : {g : T | g.1.1 ∈ S}.Finite := by
      refine Set.Finite.of_finite_image (f := Subtype.val) ?_ Subtype.val_injective.injOn
      refine (hS.prod (hS.biUnion fun x _ ↦ hF.finite_ball x 1)).subset ?_
      rintro _ ⟨g, hg, rfl⟩
      exact ⟨hg, Set.mem_biUnion hg g.2.1.le⟩
    have := h1.to_subtype
    refine Finite.of_surjective (fun g : {g : T | g.1.1 ∈ S} ↦ (Quotient.mk s g : ι)) fun q ↦ ?_
    obtain ⟨g, rfl⟩ := Quotient.exists_rep q
    obtain ⟨γ, hγ⟩ := hS' g.1.1
    exact ⟨⟨⟨(γ • g.1.1, γ • g.1.2), by rw [hF.dist_smul, hinv]; exact g.2⟩, hγ⟩,
      Quotient.sound ⟨γ⁻¹, .inl ⟨inv_smul_smul _ _, inv_smul_smul _ _⟩⟩⟩
  have := Fintype.ofFinite ι
  let E (i : ι) (x y : V) : Prop := ∃ hxy : d x y = 1 ∧ W x y ≠ 0, Quotient.mk s ⟨(x, y), hxy⟩ = i
  have hE (i : ι) (x y : V) : E i x y → E i y x := fun ⟨hxy, h1⟩ ↦
    ⟨by rwa [hd.comm, hs], (hmk 1 (.inr ⟨one_smul _ _, one_smul _ _⟩)).trans h1⟩
  have hE' (i : ι) (γ : F) (x y : V) : E i x y → E i (γ • x) (γ • y) := fun ⟨hxy, h1⟩ ↦
    ⟨by rwa [hF.dist_smul, hinv],
      (hmk γ⁻¹ (.inl ⟨inv_smul_smul _ _, inv_smul_smul _ _⟩)).trans h1⟩
  choose n hn hn' using fun i ↦ exists_isEdgeCount hd hF (E i) (hE i) (hE' i)
  have hnE {i : ι} {x y : V} (hxy : d x y = 1) (hi : n i x y ≠ 0) : E i x y := by
    by_contra h1; exact hi ((hn' i x y hxy).2 h1)
  let w (i : ι) : ℝ := W i.out.1.1 i.out.1.2
  have hw (i : ι) : 0 < w i := (hpos _ _ i.out.2.1).lt_of_ne i.out.2.2.symm
  have hwE {i : ι} {x y : V} (h1 : E i x y) : W x y = w i := by
    obtain ⟨hxy, rfl⟩ := h1
    obtain ⟨γ, ⟨h1, h2⟩ | ⟨h1, h2⟩⟩ := Quotient.mk_out (s := s) ⟨(x, y), hxy⟩
    · exact (congrArg₂ W h1 h2).symm.trans (hinv γ _ _)
    · exact ((congrArg₂ W h2 h1).symm.trans (hinv γ _ _)).trans (hs _ _)
  have hsum (x y : V) : W x y = ∑ i, w i * n i x y := by
    refine hd.eq_of_isAdditive (W' := fun x y ↦ ∑ i, w i * (n i x y : ℝ)) hW h0 (fun a x b hx ↦ ?_)
      (fun x ↦ ?_) (fun x y hxy ↦ ?_) x y
    · rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [← mul_add, ← (hn i).add a x b hx]
      push_cast; rfl
    · simp [(hn _).self hd]
    · by_cases h1 : W x y = 0
      · rw [h1]
        refine (Finset.sum_eq_zero fun i _ ↦ ?_).symm
        rw [(hn' i x y hxy).2 fun ⟨h2, _⟩ ↦ h2.2 h1]
        simp
      · obtain ⟨i, h2⟩ : ∃ i, E i x y := ⟨_, ⟨hxy, h1⟩, rfl⟩
        rw [Finset.sum_eq_single i (fun j _ hj ↦ by
          rw [(hn' j x y hxy).2 fun ⟨_, h3⟩ ↦ hj (h3.symm.trans h2.2)]; simp) (by simp),
          (hn' _ x y hxy).1 h2, hwE h2]
        simp
  have hzero {x y : V} : W x y = 0 ↔ ∀ i, n i x y = 0 := by
    rw [hsum, Finset.sum_eq_zero_iff_of_nonneg
      fun i _ ↦ mul_nonneg (hw i).le (Nat.cast_nonneg _)]
    simp [(hw _).ne']
  have horb (i : ι) (x y x' y' : V) (hxy : d x y = 1) (hxy' : d x' y' = 1) (hi : n i x y ≠ 0)
      (hi' : n i x' y' ≠ 0) : ∃ γ : F, (γ • x = x' ∧ γ • y = y') ∨ (γ • x = y' ∧ γ • y = x') := by
    obtain ⟨_, h1⟩ := hnE hxy hi
    obtain ⟨_, h2⟩ := hnE hxy' hi'
    exact Quotient.exact (h1.trans h2.symm)
  have hex (i : ι) : d i.out.1.1 i.out.1.2 = 1 ∧ n i i.out.1.1 i.out.1.2 ≠ 0 := by
    refine ⟨i.out.2.1, ?_⟩
    rw [(hn' i _ _ i.out.2.1).1 ⟨i.out.2, Quotient.out_eq i⟩]
    exact one_ne_zero
  refine ⟨ι, this, n, fun i j ↦ n i (h j.out.1.1) (h j.out.1.2), w,
    ⟨hd, hF, hn, fun x y i j hxy hi hj ↦ ?_, horb, fun i ↦ ⟨_, _, hex i⟩, hh,
      fun x y hxy h1 ↦ hzero.mp (hz x y hxy (hzero.mpr h1)), fun i j x y hxy hj ↦ ?_, fun v ↦ ?_⟩,
    hw, hsum⟩
  · obtain ⟨_, h1⟩ := hnE hxy hi
    obtain ⟨_, h2⟩ := hnE hxy hj
    exact h1.symm.trans h2
  · obtain ⟨γ, ⟨h1, h2⟩ | ⟨h1, h2⟩⟩ := horb j _ _ x y (hex j).1 hxy (hex j).2 hj
    · rw [← h1, ← h2, hh, hh, (hn i).smul]
    · rw [← h1, ← h2, hh, hh, (hn i).smul, (hn i).comm]
  · obtain ⟨γ, hγ⟩ := hm v
    by_contra! h1
    exact hγ (hzero.mpr (h1 γ))

end Gersten.Brinkmann
