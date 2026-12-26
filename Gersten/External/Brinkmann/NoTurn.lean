module

public import Gersten.External.Brinkmann.FoldMap
public import Gersten.External.Brinkmann.Least
import Gersten.External.Brinkmann.Retract
import Gersten.External.Brinkmann.Weighted
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.Archimedean.Real.Basic
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# No turns for the least factor

If `L > 1` is the least factor, then no power of the map folds the image of an edge.
This is the minimality argument of Bestvina and Handel, with all folds done in one step.
-/

@[expose] public section

namespace Gersten.Brinkmann

universe u

variable {F ι : Type*} {V : Type u} [Group F] [MulAction F V] [Fintype ι] {α : MulAut F}
  {d : V → V → ℕ} {n : ι → V → V → ℕ} {N : ι → ι → ℕ} {h : V → V} {w : ι → ℝ} {L : ℝ}

/-- Every edge of type `i` has weight `w i`. -/
def weight (w : ι → ℝ) (n : ι → V → V → ℕ) (x y : V) : ℝ := ∑ i, w i * n i x y

section

variable (hR : IsRep α d n N h) (hw : ∀ i, 0 < w i)

include hR in
lemma IsRep.weight_eq {x y : V} {j : ι} (hxy : d x y = 1) (hj : n j x y ≠ 0) :
    weight w n x y = w j ∧ weight w n (h x) (h y) = ∑ i, w i * N i j := by
  refine ⟨?_, Finset.sum_congr rfl fun i _ ↦ by rw [hR.matrix i j x y hxy hj]⟩
  unfold weight
  rw [Finset.sum_eq_single j (fun i _ hi ↦ by
    rw [show n i x y = 0 by by_contra h1; exact hi (hR.disjoint x y i j hxy h1 hj)]; simp)
    (by simp)]
  have := (hR.count j).le_one x y hxy
  rw [show n j x y = 1 by omega]
  simp

include hw in
omit [Group F] [MulAction F V] in
lemma weight_eq_zero {x y : V} : weight w n x y = 0 ↔ ∀ i, n i x y = 0 := by
  unfold weight
  rw [Finset.sum_eq_zero_iff_of_nonneg fun i _ ↦ mul_nonneg (hw i).le (Nat.cast_nonneg _)]
  simp [(hw _).ne']

include hR hw

lemma IsRep.isTight (hN : ∀ j, ∑ i, w i * N i j = L * w j) : IsTight α d (weight w n) h L where
  dist := hR.dist
  action := hR.action
  additive a x b hx := by
    unfold weight
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [← mul_add, ← (hR.count i).add a x b hx]; push_cast; rfl
  self x := by simp [weight, (hR.count _).self hR.dist]
  symm x y := Finset.sum_congr rfl fun i _ ↦ by rw [(hR.count i).comm]
  inv γ x y := Finset.sum_congr rfl fun i _ ↦ by rw [(hR.count i).smul]
  nonneg x y := Finset.sum_nonneg fun i _ ↦ mul_nonneg (hw i).le (Nat.cast_nonneg _)
  triangle x y z := by
    unfold weight
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_le_sum fun i _ ↦ ?_
    rw [← mul_add]
    exact mul_le_mul_of_nonneg_left (by exact_mod_cast (hR.count i).triangle hR.dist x y z)
      (hw i).le
  smul := hR.smul
  tight x y hxy := by
    by_cases h0 : ∀ i, n i x y = 0
    · rw [(weight_eq_zero hw).mpr h0, (weight_eq_zero hw).mpr (hR.zero x y hxy h0), mul_zero]
    · push Not at h0
      obtain ⟨j, hj⟩ := h0
      rw [(hR.weight_eq hxy hj).1, (hR.weight_eq hxy hj).2, hN]
  bounded := by
    refine ⟨∑ i, w i, fun x y hxy ↦ Finset.sum_le_sum fun i _ ↦ ?_⟩
    exact mul_le_of_le_one_right (hw i).le (by exact_mod_cast (hR.count i).le_one x y hxy)

end

lemma IsTight.exists_isDirs {W : V → V → ℝ} (hT : IsTight α d W h L) (hL : 0 < L) :
    ∃ (A : Type u) (_ : MulAction F A) (org : A → V) (rev D : A → A),
      IsDirs α d W h org rev D := by
  have hd := hT.dist
  let S : SubMulAction F (V × V) :=
    { carrier := {g | d g.1 g.2 = 1 ∧ W g.1 g.2 ≠ 0}
      smul_mem' := fun γ g hg ↦ ⟨(hT.action.dist_smul γ _ _).trans hg.1, by
        rw [Prod.smul_fst, Prod.smul_snd, hT.inv]; exact hg.2⟩ }
  have hfirst (x y : V) (hxy : W x y ≠ 0) : ∃ g : S, W x g.1.1 = 0 ∧ Btw d x g.1.1 y ∧
      Btw d g.1.1 g.1.2 y := by
    induction y using hd.induction_on x with
    | h0 => exact absurd (hT.self x) hxy
    | h y y' hyy' hb ih =>
      by_cases h1 : W x y = 0
      · refine ⟨⟨(y, y'), hyy', fun h2 ↦ hxy ?_⟩, h1, hb, hd.right _ _⟩
        rw [← hT.additive _ _ _ hb, h1, h2, add_zero]
      · obtain ⟨g, h2, h3, h4⟩ := ih h1
        obtain ⟨h5, h6⟩ := hd.trans_left hb h3
        exact ⟨g, h2, h6, (hd.trans_left h5 h4).2⟩
  have hD (g : S) := hfirst (h g.1.1) (h g.1.2) (by
    rw [hT.tight _ _ g.2.1]; exact mul_ne_zero hL.ne' g.2.2)
  choose D hD using hD
  exact ⟨S, inferInstance, fun g ↦ g.1.1,
    fun g ↦ ⟨(g.1.2, g.1.1), (hd.comm _ _).trans g.2.1, by rw [hT.symm]; exact g.2.2⟩, D,
    fun _ _ ↦ rfl, fun _ _ ↦ rfl, fun _ ↦ rfl, fun g ↦ g.2,
    fun x y h1 h2 ↦ ⟨⟨(x, y), h1, h2⟩, rfl, rfl⟩,
    fun g g' h1 h2 ↦ Subtype.ext (Prod.ext h1 h2), hD⟩

section

variable {k : ℕ} {V A : Type} [MulAction (FreeGroup (Fin k)) V] [MulAction (FreeGroup (Fin k)) A]
  {α : MulAut (FreeGroup (Fin k))} {d : V → V → ℕ} {n : ι → V → V → ℕ} {h : V → V}
  {org : A → V} {rev D : A → A}

lemma IsDirs.smul_ne_rev {W : V → V → ℝ} (hS : IsDirs α d W h org rev D) (hT : IsTight α d W h L)
    (γ : FreeGroup (Fin k)) (g : A) : γ • g ≠ rev g := fun h1 ↦ by
  refine smul_ne_of_smul_eq hT.dist hT.action γ (org g) (org (rev g)) (hS.edge g).1 ?_ ?_
  · rw [← hS.org_smul, h1]
  · rw [← hS.org_smul, ← hS.rev_smul, h1, hS.rev_rev]

theorem IsRep.no_turn (hR : IsRep α d n N h) (hw : ∀ i, 0 < w i) (hV : Nonempty V)
    (hS : IsDirs α d (weight w n) h org rev D) (hT : IsTight α d (weight w n) h L) (hL : 1 < L)
    (hess : ∀ i, IsEssential (FreeGroup (Fin k)) n i)
    (hmin : ∀ L' m, HasFactor α L' m → L ≤ L') {g t t' : A} {j : ℕ}
    (ht : IsDirs.IsTurn d (weight w n) h org rev g t t') (htt : D^[j] t = D^[j] t') : False := by
  classical
  have hinv := hS.smul_ne_rev hT
  obtain ⟨K, σ, s, p, hK, hM, hp⟩ := hS.exists_isMarker hT hinv hL t (j + 1)
  have hK0 : 0 < K := by omega
  replace htt : D^[K] t = D^[K] t' := by
    obtain ⟨l, rfl⟩ := Nat.exists_eq_add_of_le' (show j ≤ K by omega)
    rw [Function.iterate_add_apply, htt, Function.iterate_add_apply]
  -- We can choose the orientation of `g`.
  obtain ⟨g, t, t', hg, ht, htt, hp⟩ : ∃ g t t', σ g ∧
      IsDirs.IsTurn d (weight w n) h org rev g t t' ∧ D^[K] t = D^[K] t' ∧ 0 < p (D^[K] t) := by
    rcases hM.or_rev g with hg | hg
    · exact ⟨g, t, t', hg, ht, htt, hp⟩
    · exact ⟨rev g, t', t, hg, ht.symm hS hT.dist hT.symm, htt.symm, htt ▸ hp⟩
  obtain ⟨X, _, node, hN, hsm⟩ := hS.exists_isNodes hT K
  obtain ⟨root, hrs, hroot⟩ := hN.exists_root hS hT hsm
  have he := hR.isEdgeCount_sum
  have heW (x y : V) : ∑ i, n i x y = 0 ↔ weight w n x y = 0 := by
    rw [weight_eq_zero hw]; exact sum_eq_zero_iff
  obtain ⟨δ, hδ, hδF, hadj⟩ := hN.exists_tree hS hT hsm he heW hV hrs hroot
  obtain ⟨U, hU⟩ := exists_isFoldWeight hS hT hL hM hN hsm hδ hδF hadj
  obtain ⟨f, hf⟩ := hN.exists_isFoldMap hS hT s
  have hle (a b : V ⊕ X) (hab : δ a b = 1) : U (f a) (f b) ≤ L * U a b := by
    rcases (hadj a b).mp hab with h1 | h1
    · exact hf.le hS hT hL hM hroot hU hK0 h1
    · rw [hU.symm, hU.symm a]; exact hf.le hS hT hL hM hroot hU hK0 h1
  have hlt := hf.lt hS hT hL hM hroot hU hK0 hN hg ht htt hp
  have hedge : δ (.inr (node 0 g)) (.inr (node 1 g)) = 1 := (hadj _ _).mpr (.inl (.up 0 g hK0))
  have hU0 : U (.inr (node 0 g)) (.inr (node 1 g)) ≠ 0 := fun h0 ↦ by
    rw [h0, mul_zero] at hlt; exact hlt.not_ge (hU.nonneg _ _)
  -- The first piece of `g` is essential.
  obtain ⟨i, hi⟩ : ∃ i, n i (org g) (org (rev g)) ≠ 0 := by
    by_contra! h1; exact (hS.edge g).2 ((weight_eq_zero hw).mpr h1)
  obtain ⟨ρ, hρ, hρ'⟩ := hN.exists_collapse hS hT hsm hinv hrs hroot hK0 g (hR.count i)
    (fun x y h1 ↦ (weight_eq_zero hw).mp h1 i) fun g' hg' ↦ by
      obtain ⟨γ, ⟨h1, h2⟩ | ⟨h1, h2⟩⟩ := hR.orbit i _ _ _ _ (hS.edge g).1 (hS.edge g').1 hi hg'
      · exact ⟨γ, .inl (hS.ext _ _ (by rw [hS.org_smul, h1])
          (by rw [hS.rev_smul, hS.org_smul, h2]))⟩
      · exact ⟨γ, .inr (hS.ext _ _ (by rw [hS.org_smul, h1])
          (by rw [hS.rev_smul, hS.org_smul, h2, hS.rev_rev]))⟩
  have hcross (Z : V ⊕ X → V ⊕ X → ℝ) (hZ : IsAdditive δ Z) (hZ0 : ∀ a b, 0 ≤ Z a b)
      (hZs : ∀ a b, Z a b = Z b a) (hZF : ∀ (γ : FreeGroup (Fin k)) a b, Z (γ • a) (γ • b) = Z a b)
      (hZg : Z (.inr (node 0 g)) (.inr (node 1 g)) ≠ 0) (a : V ⊕ X) :
      ∃ γ : FreeGroup (Fin k), Z a (γ • a) ≠ 0 := by
    have h1 (b : V ⊕ X) : Z a b = 0 → n i (ρ a) (ρ b) = 0 := by
      induction b using hδ.induction_on a with
      | h0 => intro; exact (hR.count i).self hR.dist _
      | h b b' hbb' hb ih =>
        intro h1
        have h2 := hZ _ _ _ hb
        have h3 := hZ0 a b; have h4 := hZ0 b b'
        have h5 : Z b b' = 0 := by linarith
        have h6 := ih (by linarith)
        have h7 : n i (ρ b) (ρ b') = 0 := by
          by_contra h7
          rcases (hadj b b').mp hbb' with h8 | h8
          · obtain ⟨γ, rfl, rfl⟩ := hρ' b b' h8 h7
            exact hZg (by rwa [hZF] at h5)
          · obtain ⟨γ, rfl, rfl⟩ := hρ' b' b h8 (by rwa [(hR.count i).comm])
            exact hZg (by rwa [hZF, hZs] at h5)
        have := (hR.count i).triangle hR.dist (ρ a) (ρ b) (ρ b')
        omega
    obtain ⟨γ, hγ⟩ := hess i (ρ a)
    exact ⟨γ, fun h2 ↦ hγ (by rw [← hρ]; exact h1 _ h2)⟩
  obtain ⟨κ, _, n', N', w', hR', hw', hUw⟩ := exists_isRep_of_weight (α := α) (h := f) hδ hδF
    hU.additive hU.self hU.symm hU.inv (fun a b _ ↦ hU.nonneg a b)
    (hf.map_smul hS hT hN hM.s_smul hsm)
    (fun a b hab h0 ↦ (by simpa [h0] using hle a b hab : U (f a) (f b) ≤ 0).antisymm
      (hU.nonneg _ _)) (hcross U hU.additive hU.nonneg hU.symm hU.inv hU0)
  have hUw' : U = weight w' n' := funext fun a ↦ funext fun b ↦ hUw a b
  have hfac : IsFactor N' L w' := ⟨hw', fun j ↦ by
    obtain ⟨a, b, hab, hj⟩ := hR'.exists_edge j
    have h1 := hR'.weight_eq (w := w') hab hj
    rw [← h1.1, ← h1.2, ← hUw']
    exact hle a b hab⟩
  obtain ⟨j', hj'⟩ : ∃ j', n' j' (.inr (node 0 g)) (.inr (node 1 g)) ≠ 0 := by
    by_contra! h1; exact hU0 (by rw [hUw', weight_eq_zero hw']; exact h1)
  have h1 := hR'.sum_eq ⟨.inr (node 0 g)⟩ hfac hmin (t := j') fun a ↦ by
    obtain ⟨γ, hγ⟩ := hcross (fun a b ↦ (n' j' a b : ℝ))
      (fun a x b hx ↦ by beta_reduce; exact_mod_cast (hR'.count j').add a x b hx)
      (fun _ _ ↦ Nat.cast_nonneg _)
      (fun a b ↦ by rw [(hR'.count j').comm]) (fun γ a b ↦ by rw [(hR'.count j').smul])
      (by exact_mod_cast hj') a
    exact ⟨γ, by exact_mod_cast hγ⟩
  have h2 := hR'.weight_eq (w := w') hedge hj'
  rw [← hUw'] at h2
  rw [← h2.1, ← h2.2] at h1
  exact hlt.ne h1

end

end Gersten.Brinkmann
