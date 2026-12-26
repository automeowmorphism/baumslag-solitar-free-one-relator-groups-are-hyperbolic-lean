module

public import Gersten.External.Brinkmann.Euler
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Fintype.BigOperators
import Mathlib.GroupTheory.FreeGroup.CyclicallyReduced

/-!
# Few types

If all types are essential and there are more than `3 * k - 3` of them, then two types can be
merged.
-/

@[expose] public section

namespace Gersten.Brinkmann

variable {F V ι : Type*} [Group F] [MulAction F V] {d : V → V → ℕ} {n : ι → V → V → ℕ}
  {N : ι → ι → ℕ} {α : MulAut F} {h : V → V}

/-- We can remove the type `e₂` by adding its image to the image of `e₁`. -/
def CanMerge (α : MulAut F) (d : V → V → ℕ) (n : ι → V → V → ℕ) (N : ι → ι → ℕ) (e₁ e₂ : ι) :
    Prop :=
  ∃ (N' : ({e₂}ᶜ : Set ι) → ({e₂}ᶜ : Set ι) → ℕ) (h' : V → V),
    IsRep α d (fun i : ({e₂}ᶜ : Set ι) ↦ n i) N' h' ∧
      ∀ i j, N' i j ≤ N i j + N i e₂ ∧ ((j : ι) ≠ e₁ → N' i j ≤ N i j)

namespace IsRep

variable (hR : IsRep α d n N h)

include hR

/-- A segment that leaves a fiber crosses an edge that leaves it. -/
lemma exists_exit {v : V} (x : V) (hx : ¬SameFiber n v x) : ∃ y z i, SameFiber n v y ∧
    d y z = 1 ∧ n i y z ≠ 0 ∧ Btw d v y x ∧ Btw d y z x := by
  have hd := hR.dist
  induction x using hd.induction_on v with
  | h0 => exact absurd (hR.sameFiber_refl v) hx
  | h x x' hxx' hb ih =>
    by_cases h1 : SameFiber n v x
    · have h2 : ¬SameFiber n x x' := fun h2 ↦ hx (hR.sameFiber_trans h1 h2)
      unfold SameFiber at h2
      push Not at h2
      obtain ⟨i, hi⟩ := h2
      exact ⟨x, x', i, h1, hxx', hi, hb, hd.right _ _⟩
    · obtain ⟨y, z, i, h2, h3, h4, h5, h6⟩ := ih h1
      obtain ⟨h7, h8⟩ := hd.trans_left hb h5
      exact ⟨y, z, i, h2, h3, h4, h8, (hd.trans_left h7 h6).2⟩

/-- A segment with edges of type `i` crosses such an edge. -/
lemma exists_edge_of_ne_zero {i : ι} {x x' : V} (hx : n i x x' ≠ 0) : ∃ r r', d r r' = 1 ∧
    n i r r' ≠ 0 ∧ Btw d x r x' ∧ Btw d r r' x' := by
  have hd := hR.dist
  induction x' using hd.induction_on x with
  | h0 => exact absurd ((hR.count i).self hd x) hx
  | h y y' hyy' hb ih =>
    by_cases h1 : n i x y = 0
    · exact ⟨y, y', hyy', by have := (hR.count i).add _ _ _ hb; omega, hb, hd.right _ _⟩
    · obtain ⟨r, r', h2, h3, h4, h5⟩ := ih h1
      obtain ⟨h6, h7⟩ := hd.trans_left hb h4
      exact ⟨r, r', h2, h3, h7, (hd.trans_left h6 h5).2⟩

theorem exists_canMerge_of_fiber (hinv : ∀ (γ : F) x y, d x y = 1 → γ • x = y → γ • y ≠ x)
    (hess : ∀ i, IsEssential F n i) (hι : ∀ i : ι, ∃ j, j ≠ i) [Nonempty ι] {v : V}
    (hv : IsFreeFiber F n v)
    {S T : ι × Bool → V} (hST : ∀ p, d (S p) (T p) = 1 ∧ n p.1 (S p) (T p) ≠ 0)
    (hflip : ∀ i b, T (i, b) = S (i, !b)) (P : Finset (ι × Bool))
    (hP : ∀ p, p ∈ P ↔ ∃ γ : F, SameFiber n v (γ • S p)) (hcard : P.card ≤ 2) :
    ∃ e₁ e₂, e₁ ≠ e₂ ∧ CanMerge α d n N e₁ e₂ ∧ CanMerge α d n N e₂ e₁ := by
  classical
  have hd := hR.dist
  have hF := hR.action
  have huniq {x : V} {γ δ : F} (h1 : SameFiber n v (γ • x)) (h2 : SameFiber n v (δ • x)) :
      γ = δ := by
    have h3 : SameFiber n v ((γ * δ⁻¹) • v) := by
      refine hR.sameFiber_trans h1 (hR.sameFiber_symm ?_)
      have := (hR.sameFiber_smul (γ * δ⁻¹)).mpr h2
      rwa [smul_smul, inv_mul_cancel_right] at this
    exact mul_inv_eq_one.mp (hv _ h3)
  choose! g hg using fun p ↦ (hP p).mp
  -- The edges that leave the fiber of `v`.
  have hleave {i : ι} {y z : V} (hy : SameFiber n v y) (hyz : d y z = 1) (hi : n i y z ≠ 0) :
      ∃ p ∈ P, p.1 = i ∧ y = g p • S p ∧ z = g p • T p := by
    have key (b : Bool) (γ : F) (h1 : γ • S (i, b) = y) (h2 : γ • T (i, b) = z) :
        ∃ p ∈ P, p.1 = i ∧ y = g p • S p ∧ z = g p • T p := by
      have h3 : (i, b) ∈ P := (hP _).mpr ⟨γ, h1 ▸ hy⟩
      have h4 := huniq (hg _ h3) (h1 ▸ hy)
      exact ⟨_, h3, rfl, by rw [h4, h1], by rw [h4, h2]⟩
    obtain ⟨γ, ⟨h1, h2⟩ | ⟨h1, h2⟩⟩ := hR.orbit i _ _ y z (hST (i, true)).1 hyz
      (hST (i, true)).2 hi
    · exact key true γ h1 h2
    · rw [hflip] at h2
      exact key false γ h2 (by rw [hflip]; exact h1)
  have hedge {p : ι × Bool} (hp : p ∈ P) : SameFiber n v (g p • S p) ∧
      d (g p • S p) (g p • T p) = 1 ∧ n p.1 (g p • S p) (g p • T p) ≠ 0 :=
    ⟨hg p hp, (hF.dist_smul _ _ _).trans (hST p).1, by
      rw [(hR.count p.1).smul]; exact (hST p).2⟩
  -- Some edge leaves the fiber.
  obtain ⟨p, hp⟩ : P.Nonempty := by
    by_contra hne
    have hall (x : V) : SameFiber n v x := by
      by_contra hx
      obtain ⟨y, z, i, h1, h2, h3, -⟩ := hR.exists_exit x hx
      obtain ⟨p, hp, -⟩ := hleave h1 h2 h3
      exact hne ⟨p, hp⟩
    obtain ⟨i⟩ := ‹Nonempty ι›
    exact (hST (i, true)).2 (hR.sameFiber_trans (hR.sameFiber_symm (hall _)) (hall _) i)
  -- A second edge leaves the fiber.
  obtain ⟨p', hp', hne⟩ : ∃ p' ∈ P, p' ≠ p := by
    by_contra! honly
    obtain ⟨hy, hyz, hi⟩ := hedge hp
    set y := g p • S p with hydef
    set z := g p • T p with hzdef
    have hleave' {j : ι} {δ : F} {y' z' : V} (h1 : SameFiber n (δ • y) y') (h2 : d y' z' = 1)
        (h3 : n j y' z' ≠ 0) : y' = δ • y ∧ z' = δ • z := by
      have h4 : SameFiber n v (δ⁻¹ • y') := hR.sameFiber_trans hy (by
        rwa [← hR.sameFiber_smul δ, smul_inv_smul])
      obtain ⟨p', hp', -, h5, h6⟩ := hleave h4 ((hF.dist_smul δ⁻¹ y' z').trans h2)
        (by rwa [(hR.count j).smul])
      rw [honly p' hp'] at h5 h6
      exact ⟨inv_smul_eq_iff.mp h5, inv_smul_eq_iff.mp h6⟩
    have hz (γ δ : F) : ¬SameFiber n (δ • y) (γ • z) := fun h1 ↦ by
      obtain ⟨h2, h3⟩ := hleave' (j := p.1) h1
        (by rw [hF.dist_smul, hd.comm, hyz] : d (γ • z) (γ • y) = 1)
        (by rwa [(hR.count p.1).smul, (hR.count p.1).comm])
      refine hinv (δ⁻¹ * γ) y z hyz ?_ ?_
      · rw [mul_smul, h3, inv_smul_smul]
      · rw [mul_smul, h2, inv_smul_smul]
    have hexit (δ γ : F) : Btw d (δ • y) (δ • z) (γ • z) := by
      obtain ⟨y', z', j, h1, h2, h3, h4, h5⟩ := hR.exists_exit _ (hz γ δ)
      obtain ⟨rfl, rfl⟩ := hleave' h1 h2 h3
      exact h5
    obtain ⟨γ, hγ⟩ := hess p.1 z
    obtain ⟨r, r', h1, h2, h3, h4⟩ := hR.exists_edge_of_ne_zero hγ
    obtain ⟨δ, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩⟩ := hR.orbit p.1 y z r r' hyz h1 hi h2
    · have h5 := hexit δ 1
      have h6 := (hd.trans_right h3 h4).1
      rw [one_smul] at h5
      have := hd.comm z (δ • y); have := hd.comm z (δ • z)
      unfold Btw at h5 h6; omega
    · have h5 := hexit δ γ
      have := hd.comm (δ • y) (δ • z)
      unfold Btw at h5 h4; omega
  have hPeq (p'' : ι × Bool) (h1 : p'' ∈ P) : p'' = p ∨ p'' = p' := by
    by_contra! h2
    have h3 : ({p'', p, p'} : Finset (ι × Bool)) ⊆ P := by
      intro x hx
      simp only [Finset.mem_insert, Finset.mem_singleton] at hx
      rcases hx with rfl | rfl | rfl <;> assumption
    have h4 := Finset.card_le_card h3
    rw [Finset.card_eq_three.mpr ⟨p'', p, p', h2.1, h2.2, hne.symm, rfl⟩] at h4
    omega
  -- The two edges have different types.
  have htypes : p.1 ≠ p'.1 := by
    intro h1
    have hflip' : p' = (p.1, !p.2) := by
      refine Prod.ext h1.symm ?_
      have : p'.2 ≠ p.2 := fun h2 ↦ hne (Prod.ext h1.symm h2)
      revert this; cases p'.2 <;> cases p.2 <;> simp
    have hT (p'' : ι × Bool) (h2 : p'' ∈ P) : ∃ γ : F, SameFiber n v (γ • T p'') := by
      rcases hPeq p'' h2 with rfl | rfl
      · rw [show T p'' = S p' by rw [hflip']; exact hflip _ _]
        exact ⟨_, hg _ hp'⟩
      · rw [show T p'' = S p by rw [hflip', hflip]; simp]
        exact ⟨_, hg _ hp⟩
    have hall (x : V) : ∃ γ : F, SameFiber n v (γ • x) := by
      induction x using hd.induction_on v with
      | h0 => exact ⟨1, by rw [one_smul]; exact hR.sameFiber_refl v⟩
      | h x x' hxx' _ ih =>
        obtain ⟨γ, hγ⟩ := ih
        by_cases h2 : SameFiber n x x'
        · exact ⟨γ, hR.sameFiber_trans hγ ((hR.sameFiber_smul γ).mpr h2)⟩
        · unfold SameFiber at h2
          push Not at h2
          obtain ⟨j, hj⟩ := h2
          obtain ⟨p'', h3, -, -, h4⟩ := hleave hγ ((hF.dist_smul γ x x').trans hxx')
            (by rwa [(hR.count j).smul])
          obtain ⟨δ, hδ⟩ := hT p'' h3
          refine ⟨δ * (g p'')⁻¹ * γ, ?_⟩
          rwa [mul_smul, h4, mul_smul, inv_smul_smul]
    obtain ⟨j, hj⟩ := hι p.1
    obtain ⟨γ, hγ⟩ := hall (S (j, true))
    have h2 := (hP _).mpr ⟨γ, hγ⟩
    rcases hPeq _ h2 with h3 | h3
    · exact hj (congrArg Prod.fst h3)
    · exact hj ((congrArg Prod.fst h3).trans h1.symm)
  obtain ⟨hy, hyz, hi⟩ := hedge hp
  obtain ⟨hy', hyz', hi'⟩ := hedge hp'
  refine ⟨p.1, p'.1, htypes, ?_, ?_⟩
  · refine hR.exists_merge hyz hi hyz' hi' hy hy' htypes hv (fun i y z h1 h2 h3 ↦ ?_) hinv
      (hess _)
    obtain ⟨p'', h4, -, h5, h6⟩ := hleave h1 h2 h3
    rcases hPeq p'' h4 with rfl | rfl
    · exact .inl ⟨h5, h6⟩
    · exact .inr ⟨h5, h6⟩
  · refine hR.exists_merge hyz' hi' hyz hi hy' hy htypes.symm hv (fun i y z h1 h2 h3 ↦ ?_) hinv
      (hess _)
    obtain ⟨p'', h4, -, h5, h6⟩ := hleave h1 h2 h3
    rcases hPeq p'' h4 with rfl | rfl
    · exact .inr ⟨h5, h6⟩
    · exact .inl ⟨h5, h6⟩

end IsRep

lemma smul_ne_of_smul_eq {ι' : Type*} [MulAction (FreeGroup ι') V] (hd : IsTreeDist d)
    (hF : IsTreeAction (FreeGroup ι') d) (γ : FreeGroup ι') (x y : V) (hxy : d x y = 1)
    (h1 : γ • x = y) : γ • y ≠ x := fun h2 ↦ by
  have h3 : γ ^ 2 = 1 := hF.free _ x (by rw [pow_two, mul_smul, h1, h2])
  have h4 : γ = 1 := (pow_eq_one_iff_left two_ne_zero).mp h3
  rw [h4, one_smul] at h1
  rw [h1, hd.self] at hxy
  omega

theorem IsRep.exists_canMerge {k : ℕ} [MulAction (FreeGroup (Fin k)) V] [Fintype ι]
    {α : MulAut (FreeGroup (Fin k))} (hR : IsRep α d n N h) (hV : Nonempty V)
    (hess : ∀ i, IsEssential (FreeGroup (Fin k)) n i) (h1 : 1 < Fintype.card ι)
    (hk : 3 * k - 3 < Fintype.card ι) :
    ∃ e₁ e₂, e₁ ≠ e₂ ∧ CanMerge α d n N e₁ e₂ ∧ CanMerge α d n N e₂ e₁ := by
  classical
  by_contra hno
  have := hR.finite_quotient
  have := Fintype.ofFinite (Quotient hR.fiberSetoid)
  have hle := hR.card_add_le hV
  choose u w huw huw' using hR.exists_edge
  let S (p : ι × Bool) : V := if p.2 then u p.1 else w p.1
  let T (p : ι × Bool) : V := if p.2 then w p.1 else u p.1
  have hST (p : ι × Bool) : d (S p) (T p) = 1 ∧ n p.1 (S p) (T p) ≠ 0 := by
    obtain ⟨i, b⟩ := p
    cases b
    · simp only [S, T, Bool.false_eq_true, ite_false]
      rw [hR.dist.comm, (hR.count i).comm]
      exact ⟨huw i, huw' i⟩
    · simpa only [S, T, ite_true] using ⟨huw i, huw' i⟩
  have hflip (i : ι) (b : Bool) : T (i, b) = S (i, !b) := by cases b <;> simp [S, T]
  let src (p : ι × Bool) : Quotient hR.fiberSetoid := Quotient.mk _ (S p)
  have h3 (q : {q : Quotient hR.fiberSetoid // IsFreeFiber (FreeGroup (Fin k)) n q.out}) :
      3 ≤ (Finset.univ.filter fun p ↦ src p = q).card := by
    by_contra! h3
    have hne : Nonempty ι := Fintype.card_pos_iff.mp (by omega)
    refine hno (hR.exists_canMerge_of_fiber (smul_ne_of_smul_eq hR.dist hR.action) hess
      (fun i ↦ Fintype.exists_ne_of_one_lt_card h1 i) q.2 hST hflip _ (fun p ↦ ?_)
      (Nat.lt_succ_iff.mp h3))
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, src]
    exact ⟨fun h ↦ hR.fiberSetoid.symm (Quotient.exact (h.trans (Quotient.out_eq q.1).symm)),
      fun h ↦ (Quotient.sound (hR.fiberSetoid.symm h)).trans (Quotient.out_eq q.1)⟩
  have h4 : ∑ q : {q : Quotient hR.fiberSetoid // IsFreeFiber (FreeGroup (Fin k)) n q.out},
      (Finset.univ.filter fun p ↦ src p = q).card ≤ Fintype.card (ι × Bool) := by
    rw [← Finset.card_biUnion fun q _ q' _ hqq' ↦ Finset.disjoint_left.mpr fun p hp hp' ↦ hqq'
      (Subtype.ext ((Finset.mem_filter.mp hp).2.symm.trans (Finset.mem_filter.mp hp').2))]
    exact Finset.card_le_univ _
  have h5 := (Finset.card_nsmul_le_sum Finset.univ _ 3 fun q _ ↦ h3 q).trans h4
  rw [Finset.card_univ, Fintype.card_prod, Fintype.card_bool, smul_eq_mul] at h5
  simp only [← Nat.card_eq_fintype_card] at *
  omega

end Gersten.Brinkmann
