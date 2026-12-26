module

public import Gersten.External.Flaring.Side
public import Gersten.Combination
import Gersten.Hyperbolic
import Mathlib.Tactic.Linarith

/-!
# Word distances in the vertex group

The word distance of a hyperbolic group with quasiconvex free edge groups has the properties that
are used in the other files.
-/

public section

open HNNExtension
open scoped Pointwise

namespace Gersten

variable {H : Type} [Group H]

private lemma isHypDist {S : Set H} (hS : Group.IsFiniteSymmGenSet S)
    (hH : TauCeti.IsWordHyperbolicGroup H) : ∃ δ, IsHypDist (Group.cayleyWordDist S) δ := by
  let _ : MetricSpace H := hS.wordMetricSpace
  have : Metric.IsGromovHyperbolic H := hH.isGromovHyperbolic hS
  obtain ⟨δ, hδ⟩ := Metric.IsGromovHyperbolic.exists_isGromovHyperbolicWith (X := H)
  refine ⟨⌈δ⌉₊, hS.cayleyWordDist_eq_zero_iff, hS.cayleyWordDist_comm, hS.cayleyWordDist_triangle,
    fun x y k hk ↦ ?_, fun x y z w ↦ ?_⟩
  · obtain ⟨p, hp⟩ := hS.connected_mulCayley.exists_walk_length_eq_dist x y
    have hp' : p.IsGeodesic := hp
    rw [hS.dist_mulCayley_eq_cayleyWordDist] at hp
    refine ⟨p.getVert k, ?_, ?_⟩
    · have := hp'.dist_getVert (Nat.zero_le k) (by omega)
      rwa [SimpleGraph.Walk.getVert_zero, hS.dist_mulCayley_eq_cayleyWordDist] at this
    · have := hp'.dist_getVert (i := k) (j := p.length) (by omega) le_rfl
      rwa [SimpleGraph.Walk.getVert_length, hS.dist_mulCayley_eq_cayleyWordDist, hp] at this
  · have h₁ : (Group.cayleyWordDist S x y : ℝ) + Group.cayleyWordDist S z w - 2 * δ ≤
        max (Group.cayleyWordDist S x z + Group.cayleyWordDist S y w : ℝ)
          (Group.cayleyWordDist S x w + Group.cayleyWordDist S y z) :=
      sub_le_iff_le_add.mpr (hδ.dist_add_dist_le x y z w)
    have h₂ := Nat.le_ceil δ
    have h₃ : (Group.cayleyWordDist S x y : ℝ) + Group.cayleyWordDist S z w ≤
        max (Group.cayleyWordDist S x z + Group.cayleyWordDist S y w : ℝ)
          (Group.cayleyWordDist S x w + Group.cayleyWordDist S y z) + 2 * ⌈δ⌉₊ := by linarith
    exact_mod_cast h₃

/-- A free quasiconvex subgroup is undistorted. -/
private lemma exists_norm_le {ι : Type} [DecidableEq ι] {S : Set H}
    (hS : Group.IsFiniteSymmGenSet S) (hH : TauCeti.IsWordHyperbolicGroup H) (f : FreeGroup ι →* H)
    (hf : Function.Injective f) (hqc : f.range.IsWordQuasiconvex) :
    ∃ κ : ℕ, ∀ w, w.norm ≤ κ * Group.cayleyWordDist S 1 (f w) := by
  obtain ⟨-, T, hT, L, hL, -, -, hqi⟩ := hqc.fg_and_exists_isQuasiIsometricEmbedding hH hS
  let g := MonoidHom.ofInjective hf
  obtain ⟨κ, hκ⟩ : ∃ κ, ∀ x ∈ T, (g.symm x).norm ≤ κ := by
    obtain ⟨κ, hκ⟩ := (hT.1.image fun x ↦ (g.symm x).norm).bddAbove
    exact ⟨κ, fun x hx ↦ hκ ⟨x, hx, rfl⟩⟩
  have h₁ (n : ℕ) (x) (hx : x ∈ T ^ n) : (g.symm x).norm ≤ κ * n := by
    induction n generalizing x with
    | zero =>
      rw [pow_zero, Set.mem_one] at hx
      simp [hx]
    | succ n ih =>
      rw [pow_succ] at hx
      obtain ⟨y, hy, z, hz, rfl⟩ := Set.mem_mul.mp hx
      rw [map_mul]
      have := FreeGroup.norm_mul_le (g.symm y) (g.symm z)
      have := ih y hy
      have := hκ z hz
      rw [mul_add, mul_one]
      omega
  refine ⟨κ * ⌈L⌉₊, fun w ↦ ?_⟩
  have h₂ : w.norm ≤ κ * Group.cayleyWordDist T 1 (g w) := by
    have h₃ : g w ∈ Group.cayleyBall T (Group.cayleyWordDist T 1 (g w)) := by
      rw [Group.cayleyWordDist_one_left]
      exact hT.cayleyWordLength_le_iff.mp le_rfl
    have := h₁ _ _ (by rwa [Group.cayleyBall_def] at h₃)
    rwa [MulEquiv.symm_apply_apply] at this
  have h₄ : L⁻¹ * (Group.cayleyWordDist T 1 (g w) : ℝ) - 0 ≤ Group.cayleyWordDist S 1 (f w) :=
    (hqi 1 (g w)).1
  have h₅ : (Group.cayleyWordDist T 1 (g w) : ℝ) ≤ L * Group.cayleyWordDist S 1 (f w) := by
    rwa [sub_zero, inv_mul_le_iff₀ (by linarith)] at h₄
  have h₆ : Group.cayleyWordDist T 1 (g w) ≤ ⌈L⌉₊ * Group.cayleyWordDist S 1 (f w) := by
    have := h₅.trans (mul_le_mul_of_nonneg_right (Nat.le_ceil L) (Nat.cast_nonneg _))
    exact_mod_cast this
  rw [mul_assoc]
  exact h₂.trans (Nat.mul_le_mul_left κ h₆)

/-- Word distances satisfy `IsEdgeDist`. -/
theorem exists_isEdgeDist {A B : Subgroup H} (φ : A ≃* B) {ι : Type} [Finite ι] [DecidableEq ι]
    (e : FreeGroup ι ≃* A) (hH : IsHyperbolic H) (hA : A.IsWordQuasiconvex)
    (hB : B.IsWordQuasiconvex) : ∃ S : Set H, Group.IsFiniteSymmGenSet S ∧
      ∃ δ M κ, IsEdgeDist φ e (Group.cayleyWordDist S) δ M κ := by
  have hG := isHyperbolic_iff.mp hH
  obtain ⟨-, S, hS, -⟩ := id hG
  obtain ⟨δ, hδ⟩ := isHypDist hS hG
  have hκ (ε : Bool) := exists_norm_le hS hG (edge φ e ε) (edge_injective φ e ε) (by
    cases ε
    · rwa [range_edge_false]
    · rwa [range_edge_true])
  choose κ hκ using hκ
  obtain ⟨M, hM⟩ := (Set.finite_range fun p : Bool × ι × Bool ↦
    Group.cayleyWordDist S 1 (edge φ e p.1 (.mk [p.2]))).bddAbove
  refine ⟨S, hS, δ, M, κ true + κ false + 1, hδ, fun g x y ↦ Group.cayleyWordDist_mul_left S g x y,
    fun r ↦ ?_, by omega, fun ε a ↦ hM ⟨(ε, a), rfl⟩, fun ε w ↦ (hκ ε w).trans
      (Nat.mul_le_mul_right _ (by cases ε <;> omega))⟩
  refine (hS.finite_closedBall_wordMetricSpace 1 r).subset fun x hx ↦ ?_
  change (Group.cayleyWordDist S x 1 : ℝ) ≤ r
  rw [hS.cayleyWordDist_comm]
  exact_mod_cast hx

end Gersten
