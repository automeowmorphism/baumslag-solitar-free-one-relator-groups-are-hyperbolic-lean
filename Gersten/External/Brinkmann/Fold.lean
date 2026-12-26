module

public import Gersten.External.Brinkmann.Nodes
import Gersten.External.Brinkmann.Retract
import Mathlib.Algebra.Order.Archimedean.Real.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# The weight of the folded tree

The node `node m g` lies at distance `mark p D L m g` from the start of `g`.
-/

@[expose] public section

namespace Gersten.Brinkmann

universe u

variable {F : Type*} {V A X : Type u} [Group F] [MulAction F V] [MulAction F A] [MulAction F X]
  {α : MulAut F} {d : V → V → ℕ} {W : V → V → ℝ} {h : V → V} {L : ℝ} {org : A → V}
  {rev D s : A → A} {σ : A → Prop} {p : A → ℝ} {n : ℕ} {node : ℕ → A → X} {root : X → V}
  {δ : V ⊕ X → V ⊕ X → ℕ} {U : V ⊕ X → V ⊕ X → ℝ}

/-- The distance from the start of `g` to the node of level `m`. -/
noncomputable def mark (p : A → ℝ) (D : A → A) (L : ℝ) (m : ℕ) (g : A) : ℝ := p (D^[m] g) / L ^ m

lemma mark_zero (g : A) : mark p D L 0 g = p g := by simp [mark]

/-- The weight on the folded tree. -/
structure IsFoldWeight (F : Type*) [Group F] [MulAction F V] [MulAction F X] (W : V → V → ℝ)
    (rev : A → A) (n : ℕ) (node : ℕ → A → X) (root : X → V) (μ : ℕ → A → ℝ)
    (δ : V ⊕ X → V ⊕ X → ℕ) (U : V ⊕ X → V ⊕ X → ℝ) : Prop where
  additive : IsAdditive δ U
  self a : U a a = 0
  symm a b : U a b = U b a
  inv (γ : F) a b : U (γ • a) (γ • b) = U a b
  nonneg a b : 0 ≤ U a b
  triangle a b c : U a c ≤ U a b + U b c
  zero x y : W x y = 0 → U (.inl x) (.inl y) = 0
  up m g : m < n → U (.inr (node m g)) (.inr (node (m + 1) g)) = μ m g - μ (m + 1) g
  top g : U (.inr (node n g)) (.inl (root (node n g))) = μ n g
  tip g : U (.inr (node 0 g)) (.inr (node 0 (rev g))) = 0

section

variable (hS : IsDirs α d W h org rev D) (hT : IsTight α d W h L) (hL : 1 < L)
  (hM : IsDirs.IsMarker α W L org rev D σ s p)

include hS hT hL hM

omit hL in
lemma IsDirs.IsMarker.map_D_le (g : A) : p (D g) ≤ L * p g := by
  by_cases hg : σ g
  · have h1 := hM.mul_pos g hg
    have h2 := hM.s_pos g hg
    have h3 := hM.add_rev (s g)
    rw [h2] at h1 h3
    rw [hS.rev_rev] at h3
    have h4 := hM.nonneg (rev (D (rev g)))
    have h5 := hS.len_rev hT (D (rev g))
    rcases hS.D_eq_or hT g with h6 | h6
    · rw [← h6] at h1 h3 h4 h5
      have := hS.len_D_le hT g
      linarith
    · have := hM.add_rev (D g); have := hM.nonneg (rev (D g))
      linarith
  · exact (hM.mul_neg g hg).ge

lemma mark_succ_le (m : ℕ) (g : A) : mark p D L (m + 1) g ≤ mark p D L m g := by
  have hL0 : 0 < L := by linarith
  have h1 := hM.map_D_le hS hT (D^[m] g)
  unfold mark
  rw [Function.iterate_succ_apply', div_le_div_iff₀ (by positivity) (by positivity), pow_succ]
  have := mul_le_mul_of_nonneg_right h1 (pow_pos hL0 m).le
  linarith

omit [MulAction F V] hS hT in
lemma mark_nonneg (m : ℕ) (g : A) : 0 ≤ mark p D L m g :=
  div_nonneg (hM.nonneg _) (pow_nonneg (by linarith) m)

theorem exists_isFoldWeight (hN : IsNodes W org D n node)
    (hsm : ∀ (γ : F) m g, γ • node m g = node m (γ • g)) (hδ : IsTreeDist δ)
    (hδF : IsTreeAction F δ)
    (hadj : ∀ a b, δ a b = 1 ↔
      FoldEdge d W rev n node root a b ∨ FoldEdge d W rev n node root b a) :
    ∃ U, IsFoldWeight F W rev n node root (mark p D L) δ U := by
  classical
  choose lv hlv dir hdir using hN.exists_node
  let H : V ⊕ X → ℝ := Sum.elim (fun _ ↦ 0) fun x ↦ mark p D L (lv x) (dir x)
  have hH {m : ℕ} (hm : m ≤ n) (g : A) : H (.inr (node m g)) = mark p D L m g := by
    obtain ⟨h1, h2, -⟩ := (hN.node_iff _ _ _ _ (hlv _) hm).mp (hdir (node m g))
    simp only [H, Sum.elim_inr, mark, h2]
    rw [h1]
  let z (a : V ⊕ X) : Prop := ∃ g, a = .inr (node 0 g)
  have hz {m : ℕ} (hm : m ≤ n) (g : A) (hz : z (.inr (node m g))) : m = 0 := by
    obtain ⟨g', hg'⟩ := hz
    exact ((hN.node_iff _ _ _ _ hm (Nat.zero_le n)).mp (Sum.inr.inj hg')).1
  let ω (a b : V ⊕ X) : ℝ := if z a ∧ z b then 0 else |H a - H b|
  have hω0 (a b : V ⊕ X) : 0 ≤ ω a b := by
    simp only [ω]; split_ifs
    · exact le_rfl
    · exact abs_nonneg _
  have hHs (γ : F) (a : V ⊕ X) : H (γ • a) = H a := by
    cases a with
    | inl x => rfl
    | inr x =>
      obtain ⟨m, hm, g, rfl⟩ := hN.exists_node x
      rw [Sum.smul_inr, hsm, hH hm, hH hm, mark, mark, hS.iterate_smul hT, hM.p_smul]
  have hzs (γ : F) (a : V ⊕ X) : z (γ • a) ↔ z a := by
    constructor
    · rintro ⟨g, hg⟩
      exact ⟨γ⁻¹ • g, by rw [← hsm, ← Sum.smul_inr, ← hg, inv_smul_smul]⟩
    · rintro ⟨g, rfl⟩
      exact ⟨γ • g, by rw [← hsm]; rfl⟩
  obtain ⟨U, h1, h2, h3, h4⟩ := hδ.exists_isAdditive ω fun a b ↦ by
    simp only [ω, and_comm, abs_sub_comm (H a)]
  have h5 (a b : V ⊕ X) : 0 ≤ U a b :=
    hδ.le_of_isAdditive h1 h2 (f := fun _ _ ↦ 0) (fun _ ↦ rfl) (fun _ _ _ ↦ by simp)
      (fun a b hab ↦ by rw [h4 a b hab]; exact hω0 a b) a b
  have h6 (a b c : V ⊕ X) : U a c ≤ U a b + U b c := by
    obtain ⟨m, h7, h8, h9⟩ := hδ.exists_median a b c
    have := h1 _ _ _ h7; have := h1 _ _ _ h8; have := h1 _ _ _ h9
    have := h5 b m; have := h5 m b
    linarith
  refine ⟨U, h1, h2, h3, fun γ a b ↦ ?_, h5, h6, fun x y hxy ↦ ?_, fun m g hm ↦ ?_, fun g ↦ ?_,
    fun g ↦ ?_⟩
  · refine hδ.eq_of_isAdditive (W := fun a b ↦ U (γ • a) (γ • b)) (fun a x b hx ↦ h1 _ _ _ ?_)
      (fun x ↦ h2 _) h1 h2 (fun a b hab ↦ ?_) a b
    · simpa only [Btw, hδF.dist_smul] using hx
    · rw [h4 a b hab, h4 _ _ ((hδF.dist_smul γ a b).trans hab)]
      simp only [ω, hzs, hHs]
  · have hd := hT.dist
    induction y using hd.induction_on x with
    | h0 => exact h2 _
    | h y y' hyy' hb ih =>
      have h7 := hT.additive _ _ _ hb
      have h8 := hT.nonneg x y; have h9 := hT.nonneg y y'
      have h10 : W y y' = 0 := by linarith
      have h11 := h4 _ _ ((hadj _ _).mpr (.inl (FoldEdge.zero y y' hyy' h10)))
      have h12 : ω (.inl y) (.inl y') = 0 := by simp [ω, H]
      have := ih (by linarith)
      have := h6 (.inl x) (.inl y) (.inl y')
      exact le_antisymm (by linarith) (h5 _ _)
  · rw [h4 _ _ ((hadj _ _).mpr (.inl (.up m g hm))), show ω _ _ = _ from
      ite_eq_right fun h ↦ absurd (hz hm g h.2) (by omega), hH hm.le, hH hm]
    exact abs_of_nonneg (sub_nonneg.mpr (mark_succ_le hS hT hL hM m g))
  · rw [h4 _ _ ((hadj _ _).mpr (.inl (.top g))), show ω _ _ = _ from
      ite_eq_right fun h ↦ (by obtain ⟨g', hg'⟩ := h.2; cases hg'), hH le_rfl,
      show H (.inl _) = 0 from rfl, sub_zero]
    exact abs_of_nonneg (mark_nonneg hL hM n g)
  · rw [h4 _ _ ((hadj _ _).mpr (.inl (.tip g)))]
    exact ite_eq_left ⟨⟨g, rfl⟩, rev g, rfl⟩

end

section

variable (hS : IsDirs α d W h org rev D) (hT : IsTight α d W h L) (hL : 1 < L)
  (hM : IsDirs.IsMarker α W L org rev D σ s p)
  (hroot : ∀ m ≤ n, ∀ g, W (root (node m g)) (org g) = 0 ∧ root (node m g) = root (node n g))
  (hU : IsFoldWeight F W rev n node root (mark p D L) δ U)

include hU

omit [MulAction F A] in
lemma IsFoldWeight.node_le {m j : ℕ} (hj : m + j ≤ n) (g : A) :
    U (.inr (node m g)) (.inr (node (m + j) g)) ≤ mark p D L m g - mark p D L (m + j) g := by
  induction j with
  | zero => simp [hU.self]
  | succ j ih =>
    have := ih (by omega)
    have := hU.up (m + j) g (by omega)
    have := hU.triangle (.inr (node m g)) (.inr (node (m + j) g)) (.inr (node (m + j + 1) g))
    rw [← add_assoc]
    linarith

include hroot

omit [MulAction F A] in
lemma IsFoldWeight.org_le {m : ℕ} (hm : m ≤ n) (g : A) :
    U (.inr (node m g)) (.inl (org g)) ≤ mark p D L m g := by
  obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le hm
  have := hU.node_le le_rfl g
  have := hU.top g
  have := hU.zero _ _ (hroot (m + j) le_rfl g).1
  have := hU.triangle (.inr (node m g)) (.inr (node (m + j) g)) (.inl (org g))
  have := hU.triangle (.inr (node (m + j) g)) (.inl (root (node (m + j) g))) (.inl (org g))
  linarith

include hS hT hM

/-- The folded tree is not larger than the old tree. -/
lemma IsFoldWeight.le (x y : V) : U (.inl x) (.inl y) ≤ W x y := by
  refine hT.dist.le_of_isAdditive (f := fun x y ↦ U (.inl x) (.inl y)) hT.additive hT.self
    (fun x ↦ hU.self _) (fun x y z ↦ hU.triangle _ _ _) (fun x y hxy ↦ ?_) x y
  by_cases h0 : W x y = 0
  · rw [hU.zero x y h0, h0]
  · obtain ⟨g, rfl, rfl⟩ := hS.exists_dir x y hxy h0
    have h1 := hU.org_le hroot (Nat.zero_le n) g
    have h2 := hU.org_le hroot (Nat.zero_le n) (rev g)
    rw [mark_zero] at h1 h2
    have := hU.tip g
    have h3 : p g + p (rev g) = W (org g) (org (rev g)) := hM.add_rev g
    have := hU.symm (.inl (org g)) (.inr (node 0 g))
    have := hU.triangle (.inl (org g)) (.inr (node 0 g)) (.inl (org (rev g)))
    have := hU.triangle (.inr (node 0 g)) (.inr (node 0 (rev g))) (.inl (org (rev g)))
    linarith

/-- The distance between two markers on a segment. -/
lemma IsFoldWeight.marker_le {g g' : A} {y : V} (h1 : g = g' ∨ OnSeg d org rev g' (org (rev g)) y)
    (hy : OnSeg d org rev g (org g) y) :
    U (.inr (node 0 g)) (.inr (node 0 g')) ≤ W (org g) (org g') + p g' - p g := by
  rcases h1 with rfl | h1
  · rw [hU.self, hT.self]; linarith
  · have h2 := (hT.dist.trans_right hy.2 h1.1).1
    have h3 := hT.additive _ _ _ h2
    have h4 := hU.org_le hroot (Nat.zero_le n) g'
    have h5 := hU.org_le hroot (Nat.zero_le n) (rev g)
    rw [mark_zero] at h4 h5
    have := hU.tip g
    have h6 : p g + p (rev g) = W (org g) (org (rev g)) := hM.add_rev g
    have := hU.le hS hT hM hroot (org (rev g)) (org g')
    have := hU.symm (.inl (org g')) (.inr (node 0 g'))
    have := hU.triangle (.inr (node 0 g)) (.inr (node 0 (rev g))) (.inr (node 0 g'))
    have := hU.triangle (.inr (node 0 (rev g))) (.inl (org (rev g))) (.inr (node 0 g'))
    have := hU.triangle (.inl (org (rev g))) (.inl (org g')) (.inr (node 0 g'))
    linarith

end

end Gersten.Brinkmann
