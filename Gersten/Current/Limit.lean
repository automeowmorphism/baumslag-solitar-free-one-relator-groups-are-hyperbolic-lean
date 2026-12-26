module

public import Mathlib.MeasureTheory.Measure.FiniteMeasure
public import Mathlib.Topology.InductiveDimension.Classes
import Mathlib.MeasureTheory.Measure.Prokhorov

/-!
# Limits of locally bounded measures

`X` is a compact space with a countable basis of clopen sets, and `U 0, U 1, …` are clopen subsets.
We consider measures that are finite on each `U i` and vanish off their union.
-/

public section

open MeasureTheory Filter Topology
open scoped ENNReal NNReal BoundedContinuousFunction

namespace Gersten

variable {X : Type*} [TopologicalSpace X] [MeasurableSpace X] [BorelSpace X]

/-- Such a measure is determined by its values on the clopen subsets of the `U i`. -/
lemma measure_ext_of_isClopen [SecondCountableTopology X] [ZeroDimensionalSpace X] {μ ν : Measure X}
    (U : ℕ → Set X) (hU : ∀ i, IsClopen (U i)) (hμ : μ (⋃ i, U i)ᶜ = 0) (hν : ν (⋃ i, U i)ᶜ = 0)
    (hfin : ∀ i, μ (U i) ≠ ∞) (h : ∀ i K, IsClopen K → K ⊆ U i → μ K = ν K) : μ = ν := by
  have hgen : ‹MeasurableSpace X› = .generateFrom {s | IsClopen s} :=
    (BorelSpace.measurable_eq).trans isTopologicalBasis_isClopen.borel_eq_generateFrom
  refine Measure.ext_of_generateFrom_of_cover hgen
    (T := insert (⋃ i, U i)ᶜ (Set.range U)) ((Set.countable_range U).insert _)
    (fun s hs t ht _ ↦ hs.inter ht) ?_ ?_ ?_ ?_
  · rw [Set.sUnion_insert, Set.sUnion_range, Set.compl_union_self]
  · rintro _ (rfl | ⟨i, rfl⟩)
    · rw [hμ]
      exact ENNReal.zero_ne_top
    · exact hfin i
  · rintro _ (rfl | ⟨i, rfl⟩) s hs
    · rw [measure_mono_null Set.inter_subset_right hμ, measure_mono_null Set.inter_subset_right hν]
    · exact h i _ (IsClopen.inter hs (hU i)) Set.inter_subset_right
  · rintro _ (rfl | ⟨i, rfl⟩)
    · rw [hμ, hν]
    · exact h i _ (hU i) subset_rfl

private lemma exists_finite_limit [T2Space X] [CompactSpace X] {α : Type*} (u : Ultrafilter α)
    (m : α → Measure X) {A : Set X} {C : ℝ≥0} (hC : ∀ᶠ n in u, m n A ≤ C) :
    ∃ μ : Measure X, ∀ K, IsClopen K → Tendsto (fun n ↦ m n (K ∩ A)) u (𝓝 (μ K)) := by
  classical
  let f (n : α) : FiniteMeasure X :=
    if h : m n A ≤ C then
      ⟨(m n).restrict A, ⟨by simpa using h.trans_lt ENNReal.coe_lt_top⟩⟩ else 0
  have hf : ∀ᶠ n in u, (f n : Measure X) = (m n).restrict A := by
    filter_upwards [hC] with n hn
    simp [f, hn]
  have hmem : ∀ n, f n ∈ {μ : FiniteMeasure X | μ.mass ≤ C} := by
    intro n
    by_cases h : m n A ≤ C
    · have : ((f n).mass : ℝ≥0∞) ≤ C := by
        rw [FiniteMeasure.ennreal_mass]
        simp [f, h]
      exact_mod_cast this
    · simp [f, h]
  obtain ⟨μ, -, hμ⟩ := (isCompact_setOfPred_finiteMeasure_le_of_compactSpace X C).ultrafilter_le_nhds
    (u.map f) (le_principal_iff.mpr (u.toFilter.mem_of_superset univ_mem fun n _ ↦ hmem n))
  refine ⟨μ, fun K hK ↦ ?_⟩
  have hlim : Tendsto f u (𝓝 μ) := hμ
  rw [FiniteMeasure.tendsto_iff_forall_lintegral_tendsto] at hlim
  let χ : X →ᵇ ℝ≥0 := .mkOfCompact ⟨K.indicator 1, hK.continuous_indicator continuous_one⟩
  have hχ (ν : Measure X) : ∫⁻ x, χ x ∂ν = ν K := by
    rw [← lintegral_indicator_one hK.isOpen.measurableSet]
    refine lintegral_congr fun x ↦ ?_
    by_cases hx : x ∈ K <;> simp [χ, hx]
  have h := hlim χ
  simp only [hχ] at h
  refine h.congr' ?_
  filter_upwards [hf] with n hn
  rw [hn, Measure.restrict_apply hK.isOpen.measurableSet]

/-- Measures that are bounded on each `U i` have a limit along any ultrafilter. -/
theorem exists_measure_tendsto [T2Space X] [CompactSpace X] {α : Type*} (u : Ultrafilter α)
    (m : α → Measure X) (U : ℕ → Set X) (hU : ∀ i, IsClopen (U i))
    (hb : ∀ i, ∃ C : ℝ≥0, ∀ᶠ n in u, m n (U i) ≤ C) :
    ∃ μ : Measure X, μ (⋃ i, U i)ᶜ = 0 ∧
      ∀ i K, IsClopen K → K ⊆ U i → Tendsto (fun n ↦ m n K) u (𝓝 (μ K)) := by
  have hA i : IsClopen (disjointed U i) := disjointedRec (fun _ j ht ↦ ht.diff (hU j)) (hU i)
  have hlim i : ∃ μ : Measure X, ∀ K, IsClopen K →
      Tendsto (fun n ↦ m n (K ∩ disjointed U i)) u (𝓝 (μ K)) := by
    obtain ⟨C, hC⟩ := hb i
    exact exists_finite_limit u m
      (hC.mono fun n hn ↦ (measure_mono (disjointed_subset U i)).trans hn)
  choose μ hμ using hlim
  have hzero i {K : Set X} (hK : IsClopen K) (h : K ∩ disjointed U i = ∅) : μ i K = 0 := by
    have := hμ i K hK
    simp only [h, measure_empty] at this
    exact tendsto_nhds_unique this tendsto_const_nhds
  refine ⟨Measure.sum μ, ?_, fun i K hK hKi ↦ ?_⟩
  · rw [Measure.sum_apply_eq_zero]
    exact fun i ↦ measure_mono_null
      (Set.compl_subset_compl.mpr ((disjointed_subset U i).trans (Set.subset_iUnion U i)))
      (hzero i (hA i).compl (Set.compl_inter_self _))
  · have hKj j (hj : j ∉ Finset.range (i + 1)) : K ∩ disjointed U j = ∅ := by
      have hij : i < j := by simpa using hj
      refine Set.disjoint_iff_inter_eq_empty.mp (Set.disjoint_of_subset_left hKi ?_)
      rw [disjointed_eq_inter_compl]
      exact Set.disjoint_left.mpr fun x hx hx' ↦ (Set.mem_iInter₂.mp hx'.2 i hij) hx
    rw [Measure.sum_apply _ hK.isOpen.measurableSet,
      tsum_eq_sum fun j hj ↦ hzero j hK (hKj j hj)]
    have hcover : K = ⋃ j ∈ Finset.range (i + 1), K ∩ disjointed U j := by
      refine subset_antisymm (fun x hx ↦ ?_) (by simp)
      have hx' : x ∈ ⋃ j, disjointed U j := by
        rw [iUnion_disjointed]
        exact Set.mem_iUnion.mpr ⟨i, hKi hx⟩
      obtain ⟨j, hj⟩ := Set.mem_iUnion.mp hx'
      refine Set.mem_iUnion₂.mpr ⟨j, ?_, hx, hj⟩
      by_contra hc
      have : x ∈ K ∩ disjointed U j := ⟨hx, hj⟩
      rwa [hKj j hc] at this
    have hsum n : m n K = ∑ j ∈ Finset.range (i + 1), m n (K ∩ disjointed U j) := by
      conv_lhs => rw [hcover]
      refine measure_biUnion_finset (fun j _ k _ hjk ↦ ?_)
        fun j _ ↦ (hK.inter (hA j)).isOpen.measurableSet
      exact (disjoint_disjointed U hjk).mono Set.inter_subset_right Set.inter_subset_right
    simp only [hsum]
    exact tendsto_finsetSum _ fun j _ ↦ hμ j K hK

end Gersten
