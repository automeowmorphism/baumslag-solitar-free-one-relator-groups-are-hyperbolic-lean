module

public import Gersten.External.Brinkmann.Return
public import TauCeti.Combinatorics.Graph.Serre.Between
public import Mathlib.GroupTheory.FreeGroup.Reduce
import TauCeti.Combinatorics.Graph.Serre.Cayley
import Mathlib.Data.Set.Finite.List

/-!
# Trees of Serre graphs and the Cayley tree of a free group
-/

@[expose] public section

open TauCeti

namespace Gersten.Brinkmann

lemma isTreeDist_of_isTree {Γ : SerreGraph} (h : Γ.IsTree) : IsTreeDist Γ.dist := by
  have hbtw {a x b : Γ.V} : Btw Γ.dist a x b ↔ Γ.IsBetween a x b :=
    ⟨fun hx ↦ SerreGraph.isBetween_iff.mpr ⟨h.nonempty_path _ _, h.nonempty_path _ _, hx⟩,
      fun hx ↦ hx.dist_add_dist⟩
  constructor
  · exact fun a b ↦ SerreGraph.dist_eq_zero_iff (h.nonempty_path a b)
  · exact SerreGraph.dist_comm
  · exact fun a b c ↦ SerreGraph.dist_triangle (h.nonempty_path a b) (h.nonempty_path b c)
  · intro a b c
    simp only [hbtw]
    exact (h.existsUnique_isBetween a b c).exists
  · intro a b c x
    simp only [hbtw]
    exact fun hx ↦ h.isAcyclic.isBetween_or_isBetween hx (h.nonempty_path a c)
  · intro a b hab
    obtain ⟨p, hp⟩ := SerreGraph.exists_length_eq_dist (h.nonempty_path a b)
    have h0 : Γ.dist a b ≠ 0 := fun h' ↦
      hab ((SerreGraph.dist_eq_zero_iff (h.nonempty_path a b)).mp h')
    obtain ⟨x, e, q, hq, rfl⟩ := p.eq_toPath_comp_of_length_eq_succ (n := p.length - 1) (by omega)
    have h1 := SerreGraph.length_eq_dist_of_comp_left hp
    exact ⟨x, by rw [← h1]; simp, hbtw.mpr (SerreGraph.isBetween_of_length_comp_eq_dist hp)⟩

/-- The distance of the Cayley tree. -/
def wordDist {ι : Type*} [DecidableEq ι] (a b : FreeGroup ι) : ℕ := (a⁻¹ * b).norm

lemma isTreeDist_wordDist {ι : Type*} [DecidableEq ι] :
    IsTreeDist (wordDist : FreeGroup ι → _ → ℕ) := by
  have h := isTreeDist_of_isTree (SerreGraph.cayley_isTree (α := ι))
  have key (a b : FreeGroup ι) : wordDist a b = (SerreGraph.cayley ι).dist
      (SerreGraph.cayleyVertexEquiv.symm a) (SerreGraph.cayleyVertexEquiv.symm b) := by
    simp [SerreGraph.cayley_dist, wordDist]
  have hbtw {a x b : FreeGroup ι} : Btw wordDist a x b ↔ Btw (SerreGraph.cayley ι).dist
      (SerreGraph.cayleyVertexEquiv.symm a) (SerreGraph.cayleyVertexEquiv.symm x)
      (SerreGraph.cayleyVertexEquiv.symm b) := by simp only [Btw, key]
  constructor
  · intro a b
    rw [key, h.eq_zero_iff, EmbeddingLike.apply_eq_iff_eq]
  · exact fun a b ↦ by rw [key, key, h.comm]
  · exact fun a b c ↦ by rw [key, key, key]; exact h.triangle _ _ _
  · intro a b c
    obtain ⟨m, hm⟩ := h.exists_median (SerreGraph.cayleyVertexEquiv.symm a)
      (SerreGraph.cayleyVertexEquiv.symm b) (SerreGraph.cayleyVertexEquiv.symm c)
    exact ⟨SerreGraph.cayleyVertexEquiv m, by simpa only [hbtw, Equiv.symm_apply_apply]⟩
  · intro a b c x
    simp only [hbtw]
    exact h.btw_or _ _ _ _
  · intro a b hab
    obtain ⟨x, h1, h2⟩ := h.exists_step (SerreGraph.cayleyVertexEquiv.symm a)
      (SerreGraph.cayleyVertexEquiv.symm b) (by simpa using hab)
    exact ⟨SerreGraph.cayleyVertexEquiv x, by simpa only [key, Equiv.symm_apply_apply],
      by simpa only [hbtw, Equiv.symm_apply_apply]⟩

lemma isTreeAction_wordDist {ι : Type*} [DecidableEq ι] [Finite ι] :
    IsTreeAction (FreeGroup ι) (wordDist : FreeGroup ι → _ → ℕ) where
  dist_smul γ x y := by simp [wordDist, mul_assoc]
  free γ x h := by simpa using h
  finite_ball x n := by
    have h1 : {y : FreeGroup ι | y.norm ≤ n}.Finite := by
      have h2 : {l : List (ι × Bool) | l.length ≤ n}.Finite := List.finite_length_le _ _
      exact h2.preimage FreeGroup.toWord_injective.injOn
    exact h1.preimage (mul_right_injective x⁻¹).injOn
  exists_finite := ⟨{1}, Set.finite_singleton 1, fun x ↦ ⟨x⁻¹, by simp⟩⟩

end Gersten.Brinkmann
