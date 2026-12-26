module

public import Mathlib.GroupTheory.FreeGroup.CyclicallyReduced
public import Mathlib.GroupTheory.PresentedGroup
public import Mathlib.GroupTheory.QuotientGroup.Basic
import Mathlib.Tactic.Group

/-!
# Cyclically reducing a relator
-/

public section

namespace Gersten

variable {ι : Type*} [DecidableEq ι]

/-- Every relator can be cyclically reduced without changing the group. -/
lemma exists_isCyclicallyReduced (r : FreeGroup ι) :
    ∃ s : FreeGroup ι, FreeGroup.IsCyclicallyReduced s.toWord ∧
      Nonempty (PresentedGroup {s} ≃* PresentedGroup {r}) := by
  have hs := FreeGroup.reduceCyclically.isCyclicallyReduced (FreeGroup.isReduced_toWord (x := r))
  refine ⟨.mk (FreeGroup.reduceCyclically r.toWord), ?_, ⟨QuotientGroup.quotientMulEquivOfEq ?_⟩⟩
  · rwa [FreeGroup.toWord_mk, hs.isReduced.reduce_eq]
  · set g := FreeGroup.mk (FreeGroup.reduceCyclically.conjugator r.toWord)
    set s := FreeGroup.mk (FreeGroup.reduceCyclically r.toWord)
    have h : r = g * s * g⁻¹ := by
      conv_lhs => rw [← r.mk_toWord,
        ← FreeGroup.reduceCyclically.conj_conjugator_reduceCyclically r.toWord]
      simp only [g, s, FreeGroup.inv_mk, FreeGroup.mul_mk]
    refine le_antisymm ?_ ?_ <;> refine Subgroup.normalClosure_le_normal ?_ <;>
      rw [Set.singleton_subset_iff, SetLike.mem_coe]
    · have := Subgroup.normalClosure_normal.conj_mem r
        (Subgroup.subset_normalClosure (Set.mem_singleton r)) g⁻¹
      rwa [h, show g⁻¹ * (g * s * g⁻¹) * g⁻¹⁻¹ = s by group, ← h] at this
    · rw [h]
      exact Subgroup.normalClosure_normal.conj_mem s
        (Subgroup.subset_normalClosure (Set.mem_singleton s)) g

/-- The powers of a cyclically reduced word are obtained by repeating it. -/
lemma toWord_pow {w : FreeGroup ι} (hw : FreeGroup.IsCyclicallyReduced w.toWord) (n : ℕ) :
    (w ^ n).toWord = (List.replicate n w.toWord).flatten := by
  conv_lhs => rw [← w.mk_toWord, FreeGroup.pow_mk, FreeGroup.toWord_mk]
  exact (hw.flatten_replicate n).isReduced.reduce_eq

lemma norm_pow {w : FreeGroup ι} (hw : FreeGroup.IsCyclicallyReduced w.toWord) (n : ℕ) :
    (w ^ n).norm = n * w.norm := by
  simp [FreeGroup.norm, toWord_pow hw]

/-- A root of a cyclically reduced word is cyclically reduced. -/
lemma isCyclicallyReduced_of_pow {w : FreeGroup ι} {n : ℕ} (hn : n ≠ 0)
    (hw : FreeGroup.IsCyclicallyReduced (w ^ n).toWord) :
    FreeGroup.IsCyclicallyReduced w.toWord := by
  have hred := FreeGroup.isReduced_toWord (x := w)
  have h := FreeGroup.reduceCyclically.reduce_flatten_replicate hred n
  rw [← FreeGroup.toWord_mk, ← FreeGroup.pow_mk, w.mk_toWord] at h
  have hw' := FreeGroup.reduceCyclically.conj_conjugator_reduceCyclically w.toWord
  rcases hc : FreeGroup.reduceCyclically.conjugator w.toWord with _ | ⟨a, l⟩
  · rw [hc] at hw'
    simp only [List.nil_append, FreeGroup.invRev_empty, List.append_nil] at hw'
    rw [← hw']
    exact FreeGroup.reduceCyclically.isCyclicallyReduced hred
  · simp only [h, hn, hc, ite_false] at hw
    have hlast : (a.1, !a.2) ∈ (a :: l ++ (List.replicate n
        (FreeGroup.reduceCyclically w.toWord)).flatten ++ FreeGroup.invRev (a :: l)).getLast? := by
      rw [FreeGroup.invRev, List.map_cons, List.reverse_cons, ← List.append_assoc]
      exact List.getLast?_concat
    have := hw.2 _ hlast a (by simp) rfl
    simp at this

end Gersten
