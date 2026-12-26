module

public import Gersten
public import PaperLib.Topology.GeodesicQuasiIsometry

/-!
# Two definitions of a hyperbolic group

`Gersten.IsHyperbolic` uses mathlib's word metric. PaperLib has its own, `IsWordHyperbolicGroup`.
We show that they agree.
-/

public section

open scoped Pointwise

namespace Gersten

variable {G : Type*} [Group G] {ι : Type*}

private lemma cayleyWordLength_eq (P : Group.Generators G ι) {S : Set G}
    (hS : Group.IsFiniteSymmGenSet S) (hP : S = Set.range P.val ∪ (Set.range P.val)⁻¹ ∪ {1})
    (g : G) : Group.cayleyWordLength S g = P.wordLength g := by
  apply le_antisymm
  · obtain ⟨l, hl, rfl⟩ := P.exists_isGeodesic g
    rw [hl.eq]
    apply Group.cayleyWordLength_le_of_mem
    clear hl
    induction l with
    | nil => simp
    | cons a l ih =>
      obtain ⟨i, b⟩ := a
      rw [P.wordProd_cons, List.length_cons, Group.cayleyBall_def, pow_succ']
      refine Set.mul_mem_mul ?_ ih
      rw [hP]
      cases b <;> simp
  · rw [P.wordLength_le_iff]
    have h := hS.mem_cayleyBall_cayleyWordLength g
    generalize Group.cayleyWordLength S g = n at h
    induction n generalizing g with
    | zero => exact ⟨[], by simp, by simpa [eq_comm] using h⟩
    | succ n ih =>
      rw [Group.cayleyBall_def, pow_succ'] at h
      obtain ⟨s, hs, x, hx, rfl⟩ := h
      obtain ⟨l, hl, rfl⟩ := ih x hx
      rw [hP] at hs
      rcases hs with (⟨i, rfl⟩ | ⟨i, hi⟩) | rfl
      · exact ⟨(i, true) :: l, by simpa using hl, by simp [P.wordProd_cons]⟩
      · exact ⟨(i, false) :: l, by simpa using hl, by simp [P.wordProd_cons, hi]⟩
      · exact ⟨l, by omega, by simp⟩

private lemma isGromovHyperbolic_iff (P : Group.Generators G ι) {S : Set G}
    (hS : Group.IsFiniteSymmGenSet S) (hP : S = Set.range P.val ∪ (Set.range P.val)⁻¹ ∪ {1}) :
    @Metric.IsGromovHyperbolic G hS.wordMetricSpace.toPseudoMetricSpace ↔
      ∃ δ : ℝ, let _ := P.normedGroup
        ∀ w x y z : G, min (Metric.gromovProduct w x y) (Metric.gromovProduct w y z) - δ ≤
          Metric.gromovProduct w x z := by
  have key (w x y : G) : @Metric.gromovProduct G hS.wordMetricSpace.toPseudoMetricSpace w x y =
      @Metric.gromovProduct G P.normedGroup.toPseudoMetricSpace w x y := by
    have hd (x y : G) : @dist G hS.wordMetricSpace.toDist x y =
        @dist G P.normedGroup.toPseudoMetricSpace.toDist x y := by
      change ((Group.cayleyWordLength S (x⁻¹ * y) : ℕ) : ℝ) = _
      rw [cayleyWordLength_eq P hS hP]
      rfl
    simp only [Metric.gromovProduct_eq, hd]
  constructor
  · rintro ⟨δ, -, h⟩
    exact ⟨δ, fun w x y z ↦ by simpa only [key] using h w x y z⟩
  · rintro ⟨δ, h⟩
    let _ := hS.wordMetricSpace.toPseudoMetricSpace
    refine ⟨max δ 0, le_max_right _ _, fun w x y z ↦ ?_⟩
    simp only [key]
    exact (sub_le_sub_left (le_max_left δ 0) _).trans (h w x y z)

/-- Our definition of a hyperbolic group agrees with PaperLib's. -/
theorem isHyperbolic_iff : IsHyperbolic G ↔ TauCeti.IsWordHyperbolicGroup G := by
  constructor
  · rintro ⟨k, P, h⟩
    have hS : Group.IsFiniteSymmGenSet (Set.range P.val ∪ (Set.range P.val)⁻¹ ∪ {1}) := by
      refine ⟨?_, by simp, ?_, ?_⟩
      · exact ((Set.finite_range _).union (Set.finite_range _).inv).union (Set.finite_singleton 1)
      · simp [Set.union_comm]
      · refine top_le_iff.mp (P.closure_eq_top.symm.le.trans (Subgroup.closure_mono ?_))
        intro x hx
        exact .inl (.inl hx)
    exact (TauCeti.isWordHyperbolicGroup_iff_of_isFiniteSymmGenSet hS).mpr
      ((isGromovHyperbolic_iff P hS rfl).mpr h)
  · rintro ⟨-, S, hS, h⟩
    have := hS.1.to_subtype
    obtain ⟨k, ⟨e⟩⟩ := Finite.exists_equiv_fin S
    have hr : Set.range (fun i ↦ (e.symm i : G)) = S := by
      ext x
      exact ⟨by rintro ⟨i, rfl⟩; exact (e.symm i).2, fun hx ↦ ⟨e ⟨x, hx⟩, by simp⟩⟩
    let P : Group.Generators G (Fin k) := ⟨fun i ↦ (e.symm i : G), by rw [hr]; exact hS.2.2.2⟩
    refine ⟨k, P, (isGromovHyperbolic_iff P hS ?_).mp h⟩
    have hP : Set.range P.val = S := hr
    rw [hP, hS.2.2.1, Set.union_self, Set.union_eq_self_of_subset_right]
    simpa using hS.2.1

end Gersten
