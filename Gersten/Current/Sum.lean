module

public import Gersten.Current.Map

/-!
# Finite sums of currents

Induction along an injection commutes with finite sums.
-/

@[expose] public section

open MeasureTheory
open scoped ENNReal NNReal

namespace Gersten.Current

variable {ι κ α : Type*} [Finite ι] [DecidableEq ι] [Finite κ] [DecidableEq κ]

omit [Finite ι] [DecidableEq ι] in
private lemma map_toMeasure_sum {T : Flow ι × Flow ι → Flow ι × Flow ι} (hT : Measurable T)
    (s : Finset α) (μ : α → Current ι) (h : ∀ a, (μ a).toMeasure.map T = (μ a).toMeasure) :
    (∑ a ∈ s, (μ a).toMeasure).map T = ∑ a ∈ s, (μ a).toMeasure := by
  ext K hK
  rw [Measure.map_apply hT hK, _root_.sum_apply, _root_.sum_apply]
  exact Finset.sum_congr rfl fun a _ ↦ by rw [← Measure.map_apply hT hK, h]

/-- The sum of finitely many currents. -/
noncomputable def sum (s : Finset α) (μ : α → Current ι) : Current ι where
  toMeasure := ∑ a ∈ s, (μ a).toMeasure
  ae_mem_through := (ae_finsetSum_measure_iff).mpr fun a _ ↦ (μ a).ae_mem_through
  map_smul g := by exact map_toMeasure_sum (by fun_prop) s μ fun a ↦ (μ a).map_smul g
  map_swap := by exact map_toMeasure_sum measurable_swap s μ fun a ↦ (μ a).map_swap
  through_one_lt_top := by
    rw [_root_.sum_apply]
    exact ENNReal.sum_lt_top.mpr fun a _ ↦ (μ a).mass_lt_top

variable (s : Finset α)

omit [DecidableEq ι] in
lemma sum_apply (μ : α → Current ι) (K : Set (Flow ι × Flow ι)) :
    (sum s μ).toMeasure K = ∑ a ∈ s, (μ a).toMeasure K := _root_.sum_apply ..

omit [DecidableEq ι] in
lemma isLine_sum {μ : α → Current ι} (h : ∀ a ∈ s, (μ a).IsLine) : (sum s μ).IsLine :=
  ae_finsetSum_measure_iff.mpr h

lemma map_sum {θ : FreeGroup κ →* FreeGroup ι} (hθ : Function.Injective θ) (μ : α → Current κ) :
    (sum s μ).map θ hθ = sum s fun a ↦ (μ a).map θ hθ := by
  have hm (g : FreeGroup ι) : Measurable
      fun p : Flow κ × Flow κ ↦ g • p.map (Flow.map θ hθ) (Flow.map θ hθ) :=
    (((Flow.continuous_map hθ).prodMap (Flow.continuous_map hθ)).const_smul g).measurable
  refine ext_of_isClopen fun v K hK _ ↦ ?_
  have hK := hK.isOpen.measurableSet
  simp only [sum_apply, map, Measure.sum_apply _ hK, Measure.map_apply (hm _) hK]
  exact Summable.tsum_finsetSum fun _ _ ↦ by exact CompleteLattice.summable

end Gersten.Current
