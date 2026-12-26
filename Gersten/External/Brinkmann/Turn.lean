module

public import Gersten.External.Brinkmann.Weight
import Gersten.External.Brinkmann.Retract
public import Mathlib.Basic.Real.Basic
import Mathlib.Algebra.Order.Archimedean.Real.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Directions and turns

The map `h` multiplies the weight of every edge by `L`. If the weights do not grow like `L ^ n`,
then the image of an edge contains a turn that some power of `h` folds.
-/

@[expose] public section

namespace Gersten.Brinkmann

variable {F V A : Type*} [Group F] [MulAction F V] [MulAction F A] {α : MulAut F} {d : V → V → ℕ}
  {W : V → V → ℝ} {h : V → V} {L : ℝ}

/-- An invariant weight that `h` multiplies by `L`. -/
structure IsTight (α : MulAut F) (d : V → V → ℕ) (W : V → V → ℝ) (h : V → V) (L : ℝ) : Prop where
  dist : IsTreeDist d
  action : IsTreeAction F d
  additive : IsAdditive d W
  self x : W x x = 0
  symm x y : W x y = W y x
  inv (γ : F) x y : W (γ • x) (γ • y) = W x y
  nonneg x y : 0 ≤ W x y
  triangle x y z : W x z ≤ W x y + W y z
  smul (γ : F) x : h (γ • x) = α γ • h x
  tight x y : d x y = 1 → W (h x) (h y) = L * W x y
  bounded : ∃ C, ∀ x y, d x y = 1 → W x y ≤ C

/-- The oriented edges of positive weight. The direction `D g` is the first one on the image of
`g`. -/
structure IsDirs (α : MulAut F) (d : V → V → ℕ) (W : V → V → ℝ) (h : V → V) (org : A → V)
    (rev D : A → A) : Prop where
  org_smul (γ : F) g : org (γ • g) = γ • org g
  rev_smul (γ : F) g : rev (γ • g) = γ • rev g
  rev_rev g : rev (rev g) = g
  edge g : d (org g) (org (rev g)) = 1 ∧ W (org g) (org (rev g)) ≠ 0
  exists_dir x y : d x y = 1 → W x y ≠ 0 → ∃ g, org g = x ∧ org (rev g) = y
  ext g g' : org g = org g' → org (rev g) = org (rev g') → g = g'
  first g : W (h (org g)) (org (D g)) = 0 ∧ Btw d (h (org g)) (org (D g)) (h (org (rev g))) ∧
    Btw d (org (D g)) (org (rev (D g))) (h (org (rev g)))

/-- The direction `g` lies on the segment from `x` to `y`. -/
def OnSeg (d : V → V → ℕ) (org : A → V) (rev : A → A) (g : A) (x y : V) : Prop :=
  Btw d x (org g) y ∧ Btw d (org g) (org (rev g)) y

namespace IsTight

variable (hT : IsTight α d W h L) {x y z a b m : V}

include hT

lemma mono (hx : Btw d a x b) : W a x ≤ W a b ∧ W x b ≤ W a b := by
  have := hT.additive a x b hx; have := hT.nonneg a x; have := hT.nonneg x b
  constructor <;> linarith

lemma le_mul (x y : V) : W (h x) (h y) ≤ L * W x y :=
  hT.dist.le_of_isAdditive (W := fun x y ↦ L * W x y) (f := fun x y ↦ W (h x) (h y))
    (fun a x b hx ↦ by beta_reduce; rw [← hT.additive a x b hx]; ring)
    (fun x ↦ by simp [hT.self]) (fun x ↦ hT.self _) (fun x y z ↦ hT.triangle _ _ _)
    (fun x y hxy ↦ (hT.tight x y hxy).le) x y

lemma iterate_le (hL : 0 ≤ L) (n : ℕ) (x y : V) : W (h^[n] x) (h^[n] y) ≤ L ^ n * W x y := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply']
    calc _ ≤ L * W (h^[n] x) (h^[n] y) := hT.le_mul _ _
      _ ≤ L * (L ^ n * W x y) := mul_le_mul_of_nonneg_left ih hL
      _ = L ^ (n + 1) * W x y := by ring

lemma eq_zero (h1 : W x y ≤ 0) : W x y = 0 := h1.antisymm (hT.nonneg x y)

lemma congr_left (h1 : W x y = 0) (z : V) : W x z = W y z := by
  have := hT.triangle x y z; have := hT.triangle y x z; have := hT.symm x y
  linarith

end IsTight

namespace IsDirs

variable {org : A → V} {rev D : A → A} (hS : IsDirs α d W h org rev D) (hT : IsTight α d W h L)
  {x x' y z a b m : V} {g g' : A}

include hS

lemma pos (hT : IsTight α d W h L) (g : A) : 0 < W (org g) (org (rev g)) :=
  (hT.nonneg _ _).lt_of_ne (hS.edge g).2.symm

lemma onSeg_rev (hd : IsTreeDist d) (h1 : OnSeg d org rev g x y) :
    OnSeg d org rev (rev g) y x := by
  obtain ⟨h2, h3⟩ := hd.trans_right h1.1 h1.2
  exact ⟨hd.symm h3, by rw [hS.rev_rev]; exact hd.symm h2⟩

omit [MulAction F A] hS in
lemma onSeg_mono (hd : IsTreeDist d) (h1 : OnSeg d org rev g x m) (hm : Btw d x m y) :
    OnSeg d org rev g x y := by
  obtain ⟨h2, h3⟩ := hd.trans_left hm h1.1
  exact ⟨h3, (hd.trans_left h2 h1.2).2⟩

omit [MulAction F A] hS in
lemma onSeg_mono' (hd : IsTreeDist d) (h1 : OnSeg d org rev g m y) (hm : Btw d x m y) :
    OnSeg d org rev g x y := ⟨(hd.trans_right hm h1.1).2, h1.2⟩

/-- A point on a segment splits it, and `g` lies on one side. -/
lemma onSeg_or (hd : IsTreeDist d) (h1 : OnSeg d org rev g x y) (hm : Btw d x m y) :
    OnSeg d org rev g x m ∨ OnSeg d org rev g m y := by
  obtain ⟨h2, h3⟩ := hd.trans_right h1.1 h1.2
  rcases le_or_gt (d x m) (d x (org g)) with h4 | h4
  · exact .inr ⟨(hd.trans_left h1.1 (hd.btw_of_le hm h1.1 h4)).1, h1.2⟩
  · have h5 := hd.btw_of_le h3 hm (by have := (hS.edge g).1; unfold Btw at h2; omega)
    exact .inl ⟨hd.btw_of_le h1.1 hm h4.le, (hd.trans_left h5 h2).1⟩

include hT

omit [MulAction F A] hS in
lemma le_of_onSeg (h1 : OnSeg d org rev g x y) :
    W x (org g) + W (org g) (org (rev g)) + W (org (rev g)) y = W x y := by
  rw [← hT.additive _ _ _ h1.1, ← hT.additive _ _ _ h1.2]; ring

/-- Another direction on the segment is equal to the first one or comes after it. -/
lemma eq_or_onSeg (h1 : OnSeg d org rev g x y) (h0 : W x (org g) = 0)
    (h2 : OnSeg d org rev g' x y) :
    g = g' ∨ OnSeg d org rev g' (org (rev g)) y := by
  have hd := hT.dist
  obtain ⟨h3, h4⟩ := hd.trans_right h1.1 h1.2
  obtain ⟨h5, h6⟩ := hd.trans_right h2.1 h2.2
  have hg := (hS.edge g).1
  have hg' := (hS.edge g').1
  rcases hS.onSeg_or hd h2 h4 with h7 | h7
  · refine .inl ?_
    rcases hS.onSeg_or hd h7 h3 with h8 | h8
    · have := le_of_onSeg hT h8; have := hS.pos hT g'
      have := hT.nonneg x (org g'); have := hT.nonneg (org (rev g')) (org g)
      linarith
    · have h9 := (hd.trans_right h8.1 h8.2).2
      have h10 := h8.1
      have := hd.triangle (org g) (org g') (org (rev g))
      refine hS.ext g g' ((hd.eq_zero_iff _ _).mp ?_) ((hd.eq_zero_iff _ _).mp ?_)
      · have h11 := h8.2; unfold Btw at h10 h11; omega
      · have h11 := h8.2; unfold Btw at h10 h11; rw [hd.comm]; omega
  · exact .inr h7

lemma eq_of_first (h1 : OnSeg d org rev g x y) (h0 : W x (org g) = 0)
    (h1' : OnSeg d org rev g' x y) (h0' : W x (org g') = 0) : g = g' := by
  refine (hS.eq_or_onSeg hT h1 h0 h1').resolve_right fun h2 ↦ ?_
  have h3 := (hT.dist.trans_right h1.1 h1.2).2
  have h4 := (hT.dist.trans_right h3 h2.1).1
  have := hT.mono h4; have h5 := hS.pos hT g
  have h6 := hT.mono (hT.dist.trans_right h1.1 h1.2).1
  have := hT.congr_left h0 (org (rev g))
  linarith

lemma exists_first (hxy : W x y ≠ 0) : ∃ g, W x (org g) = 0 ∧ OnSeg d org rev g x y := by
  have hd := hT.dist
  induction y using hd.induction_on x with
  | h0 => exact absurd (hT.self x) hxy
  | h y y' hyy' hb ih =>
    by_cases h1 : W x y = 0
    · obtain ⟨g, rfl, rfl⟩ := hS.exists_dir y y' hyy' fun h2 ↦ hxy (by
        rw [← hT.additive _ _ _ hb, h1, h2, add_zero])
      exact ⟨g, h1, hb, hd.right _ _⟩
    · obtain ⟨g, h2, h3⟩ := ih h1
      exact ⟨g, h2, onSeg_mono hd h3 hb⟩

/-- The start of the segment can move in its fiber. -/
lemma first_congr (h1 : OnSeg d org rev g x y) (h0 : W x (org g) = 0) (hx : W x' x = 0) :
    W x' (org g) = 0 ∧ OnSeg d org rev g x' y := by
  have hd := hT.dist
  refine ⟨by rw [hT.congr_left hx, h0], ?_⟩
  obtain ⟨m, h2, h3, h4⟩ := hd.exists_median x' x y
  refine onSeg_mono' hd ((hS.onSeg_or hd h1 h3).resolve_left fun h5 ↦ ?_) h4
  have h6 := le_of_onSeg hT h5
  have := (hT.mono h2).2; have := hT.symm m x; have := hS.pos hT g
  have := hT.nonneg x (org g); have := hT.nonneg (org (rev g)) m
  linarith

/-- The first direction of the image of a segment. -/
lemma first_map (h1 : OnSeg d org rev g x y) (h0 : W x (org g) = 0)
    (h2 : W (h x) (h y) = L * W x y) :
    W (h x) (org (D g)) = 0 ∧ OnSeg d org rev (D g) (h x) (h y) := by
  have hd := hT.dist
  obtain ⟨h3, h4, h5⟩ := hS.first g
  have h6 : W (h x) (h (org g)) = 0 := hT.eq_zero (by simpa [h0] using hT.le_mul x (org g))
  refine hS.first_congr hT ?_ h3 h6
  obtain ⟨m, h7, h8, h9⟩ := hd.exists_median (h (org g)) (h (org (rev g))) (h y)
  refine onSeg_mono hd ((hS.onSeg_or hd ⟨h4, h5⟩ h7).resolve_right fun h10 ↦ ?_) h9
  have h11 := le_of_onSeg hT h10
  have h12 := hS.pos hT (D g)
  have h13 := le_of_onSeg hT h1
  have h14 := hT.tight _ _ (hS.edge g).1
  have h15 := hT.le_mul (org (rev g)) y
  have h16 := hT.additive _ _ _ h7; have h17 := hT.additive _ _ _ h8
  have h18 := hT.additive _ _ _ h9
  have h19 := hT.congr_left h6 (h y)
  have h20 := hT.symm (h (org (rev g))) m
  have := hT.nonneg m (org (D g)); have := hT.nonneg (org (rev (D g))) (h (org (rev g)))
  rw [← h13, h0] at h2
  linarith

/-- Two segments that cancel at the start have the same first direction. -/
lemma first_eq_of_lt (h1 : OnSeg d org rev g z x) (h0 : W z (org g) = 0)
    (h1' : OnSeg d org rev g' z y) (h0' : W z (org g') = 0) (hlt : W x y < W x z + W z y) :
    g = g' := by
  have hd := hT.dist
  obtain ⟨m, h2, h3, h4⟩ := hd.exists_median z x y
  have h5 : W z m ≠ 0 := fun h5 ↦ by
    have := hT.additive _ _ _ h2; have := hT.additive _ _ _ h3; have := hT.additive _ _ _ h4
    have := hT.symm x m; have := hT.symm x z
    linarith
  obtain ⟨g'', h6, h7⟩ := hS.exists_first hT h5
  exact (hS.eq_of_first hT h1 h0 (onSeg_mono hd h7 h2) h6).trans
    (hS.eq_of_first hT (onSeg_mono hd h7 h4) h6 h1' h0')

omit [MulAction F A] hS hT in
lemma _root_.Gersten.Brinkmann.IsTreeDist.exists_change (hd : IsTreeDist d) {P : V → Prop}
    (hx : P x) (hy : ¬P y) : ∃ z z', d z z' = 1 ∧ Btw d x z y ∧ Btw d z z' y ∧ P z ∧ ¬P z' := by
  induction y using hd.induction_on x with
  | h0 => exact absurd hx hy
  | h y y' hyy' hb ih =>
    by_cases h1 : P y
    · exact ⟨y, y', hyy', hb, hd.right _ _, h1, hy⟩
    · obtain ⟨z, z', h2, h3, h4, h5⟩ := ih h1
      obtain ⟨h6, h7⟩ := hd.trans_left hb h3
      exact ⟨z, z', h2, h7, (hd.trans_left h6 h4).2, h5⟩

/-- The directions `t` and `t'` leave one fiber on the image of the edge `g`. -/
structure IsTurn (d : V → V → ℕ) (W : V → V → ℝ) (h : V → V) (org : A → V) (rev : A → A)
    (g t t' : A) : Prop where
  left : OnSeg d org rev (rev t) (h (org g)) (h (org (rev g)))
  right : OnSeg d org rev t' (h (org g)) (h (org (rev g)))
  fiber : W (org t) (org t') = 0

omit hT in
lemma IsTurn.symm {t t' : A} (hd : IsTreeDist d) (hs : ∀ x y, W x y = W y x)
    (ht : IsTurn d W h org rev g t t') : IsTurn d W h org rev (rev g) t' t := by
  have h1 := hS.onSeg_rev hd ht.left
  have h2 := hS.onSeg_rev hd ht.right
  rw [hS.rev_rev] at h1
  exact ⟨by rwa [hS.rev_rev], by rwa [hS.rev_rev], by rw [hs]; exact ht.fiber⟩

theorem exists_turn (hL : 0 ≤ L) :
    (∀ n x y, d x y = 1 → W (h^[n] x) (h^[n] y) = L ^ n * W x y) ∨
      ∃ g t t' k, IsTurn d W h org rev g t t' ∧ D^[k] t = D^[k] t' := by
  classical
  by_contra! hno
  obtain ⟨hex, hno⟩ := hno
  have hd := hT.dist
  obtain ⟨u, v, huv, hbad⟩ := Nat.find_spec hex
  have hgood (j : ℕ) (hj : j < Nat.find hex) (x y : V) (hxy : d x y = 1) :
      W (h^[j] x) (h^[j] y) = L ^ j * W x y := by
    have h1 := Nat.find_min hex hj
    push Not at h1
    exact h1 x y hxy
  obtain ⟨k, hk⟩ : ∃ k, Nat.find hex = k + 1 := Nat.exists_eq_succ_of_ne_zero fun h0 ↦ by
    rw [h0] at hbad; simp at hbad
  rw [hk] at hbad hgood
  have huv0 : W u v ≠ 0 := fun h0 ↦ hbad <| by
    rw [h0, mul_zero]; exact hT.eq_zero (by simpa [h0] using hT.iterate_le hL (k + 1) u v)
  obtain ⟨g, rfl, rfl⟩ := hS.exists_dir u v huv huv0
  set X := h (org g) with hX
  set Y := h (org (rev g)) with hY
  obtain ⟨z, z', hzz', h1, h2, h3, h4⟩ := hd.exists_change (x := X) (y := Y)
    (P := fun z ↦ W (h^[k] X) (h^[k] z) = L ^ k * W X z) (by simp [hT.self]) fun h1 ↦ hbad (by
      rw [Function.iterate_succ_apply, Function.iterate_succ_apply, h1, hT.tight _ _ huv]; ring)
  have h5 := hgood k (by omega) z z' hzz'
  have h6 := hT.additive X z z' (hd.trans_right h1 h2).1
  have hlt : W (h^[k] X) (h^[k] z') < W (h^[k] X) (h^[k] z) + W (h^[k] z) (h^[k] z') := by
    refine (hT.triangle _ _ _).lt_of_ne fun h7 ↦ h4 ?_
    rw [h7, h3, h5, ← h6]; ring
  have hz' : W z z' ≠ 0 := fun h0 ↦ by
    rw [h0, mul_zero] at h5
    have := hT.triangle (h^[k] X) (h^[k] z') (h^[k] z)
    have := hT.symm (h^[k] z) (h^[k] z')
    linarith
  have hXz : W z X ≠ 0 := fun h0 ↦ by
    rw [hT.symm X z, h0, mul_zero] at h3
    have := hT.congr_left h3 (h^[k] z')
    linarith
  obtain ⟨t', rfl, rfl⟩ := hS.exists_dir z z' hzz' hz'
  obtain ⟨t, h7, h8⟩ := hS.exists_first hT hXz
  -- No cancellation before the power `k`.
  have hle (j : ℕ) (hj : j ≤ k) :
      W (h^[j] (org t')) (h^[j] X) = L ^ j * W (org t') X := by
    refine (hT.iterate_le hL j _ _).antisymm ?_
    have h9 := hT.iterate_le hL (k - j) (h^[j] (org t')) (h^[j] X)
    rw [← Function.iterate_add_apply, ← Function.iterate_add_apply, Nat.sub_add_cancel hj,
      hT.symm, h3, hT.symm X] at h9
    rcases hL.eq_or_lt with rfl | hL'
    · by_cases hj0 : j = 0
      · subst hj0; simp
      · rw [zero_pow hj0, zero_mul]; exact hT.nonneg _ _
    · refine le_of_mul_le_mul_left ?_ (pow_pos hL' (k - j))
      rwa [← mul_assoc, ← pow_add, Nat.sub_add_cancel hj]
  have key (j : ℕ) (hj : j ≤ k) :
      (W (h^[j] (org t')) (org (D^[j] t)) = 0 ∧
        OnSeg d org rev (D^[j] t) (h^[j] (org t')) (h^[j] X)) ∧
      W (h^[j] (org t')) (org (D^[j] t')) = 0 ∧
        OnSeg d org rev (D^[j] t') (h^[j] (org t')) (h^[j] (org (rev t'))) := by
    induction j with
    | zero => exact ⟨⟨h7, h8⟩, hT.self _, hd.left _ _, hd.right _ _⟩
    | succ j ih =>
      obtain ⟨⟨h9, h10⟩, h11, h12⟩ := ih (by omega)
      have h13 := hle j (by omega)
      have h14 := hle (j + 1) hj
      have h15 := hgood j (by omega) _ _ hzz'
      have h16 := hgood (j + 1) (by omega) _ _ hzz'
      simp only [Function.iterate_succ_apply'] at h14 h16 ⊢
      exact ⟨hS.first_map hT h10 h9 (by rw [h14, h13]; ring),
        hS.first_map hT h12 h11 (by rw [h16, h15]; ring)⟩
  obtain ⟨⟨h9, h10⟩, h11, h12⟩ := key k le_rfl
  refine hno g t t' k ⟨onSeg_mono hd (hS.onSeg_rev hd h8) h1, ⟨h1, h2⟩, ?_⟩
    (hS.first_eq_of_lt hT h10 h9 h12 h11 hlt)
  rw [hT.symm]; exact h7

end IsDirs

end Gersten.Brinkmann
