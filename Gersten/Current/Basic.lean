module

public import Gersten.Tree.Ray
public import Mathlib.MeasureTheory.Group.Action
public import Mathlib.MeasureTheory.Constructions.BorelSpace.Basic
public import Mathlib.Order.Filter.Ultrafilter.Basic
import Gersten.Current.Limit

/-!
# Currents on a free group

A current is an invariant measure on the oriented geodesics of the Cayley tree. We store it as a
measure on pairs of flows. The geodesics may be finite, so that a word defines a current directly.
The currents of the paper are the ones carried by lines.
-/

@[expose] public section

open MeasureTheory Filter Topology
open scoped ENNReal NNReal

namespace Gersten

variable {ι : Type*}

namespace Flow

instance : MeasurableSpace (Flow ι) := borel _

instance : BorelSpace (Flow ι) := ⟨rfl⟩

instance [Finite ι] : SecondCountableTopology (Flow ι) := by
  have : Countable (FreeGroup ι) := inferInstanceAs (Countable (Quot _))
  refine TopologicalSpace.secondCountableTopology_iInf fun v ↦ ?_
  let _ : TopologicalSpace (Option (Letter ι)) := ⊥
  have : DiscreteTopology (Option (Letter ι)) := ⟨rfl⟩
  exact TopologicalSpace.secondCountableTopology_induced _ _ _

instance : TotallySeparatedSpace (Flow ι) where
  isTotallySeparated_univ f _ g _ hfg := by
    obtain ⟨v, hv⟩ : ∃ v, f v ≠ g v := by
      by_contra! hc
      exact hfg (Flow.ext' hc)
    exact ⟨_, _, isOpen_setOf_apply v {f v}, isOpen_setOf_apply v {f v}ᶜ, rfl, hv.symm,
      fun _ _ ↦ em _, Set.disjoint_left.mpr fun _ h h' ↦ h' h⟩

/-- The pairs of flows whose geodesic passes through `v`. -/
def through (v : FreeGroup ι) : Set (Flow ι × Flow ι) := {p | v ∈ hull p.1 p.2}

/-- A line is a pair of distinct ends. -/
def IsLine (p : Flow ι × Flow ι) : Prop := p.1.IsEnd ∧ p.2.IsEnd ∧ p.1 ≠ p.2

lemma isClopen_through (v : FreeGroup ι) : IsClopen (through v) := by
  have h (s : Set (Option (Letter ι) × Option (Letter ι))) :
      IsClopen {p : Flow ι × Flow ι | (p.1 v, p.2 v) ∈ s} := by
    let _ : TopologicalSpace (Option (Letter ι)) := ⊥
    have : DiscreteTopology (Option (Letter ι)) := ⟨rfl⟩
    have hc : Continuous fun f : Flow ι ↦ f v := continuous_iInf_dom continuous_induced_dom
    exact (isClopen_discrete s).preimage
      ((hc.comp continuous_fst).prodMk (hc.comp continuous_snd))
  exact h {a | a.1 = none ∨ a.1 ≠ a.2}

lemma smul_through (g v : FreeGroup ι) : (g • ·) ⁻¹' through (g * v) = through v := by
  ext p
  simp [through, mem_hull]

end Flow

variable (ι) in
/-- A current is a measure on oriented geodesics that is invariant under translation and under
reversing the geodesics, and gives finite mass to the geodesics through a vertex. -/
structure Current where
  toMeasure : Measure (Flow ι × Flow ι)
  ae_mem_through : ∀ᵐ p ∂toMeasure, ∃ v, p ∈ Flow.through v
  map_smul : ∀ g : FreeGroup ι, toMeasure.map (g • ·) = toMeasure
  map_swap : toMeasure.map Prod.swap = toMeasure
  through_one_lt_top : toMeasure (Flow.through 1) < ∞

namespace Current

variable (μ : Current ι)

/-- The mass of the geodesics through a vertex. This is twice the norm in the paper. -/
def mass : ℝ≥0∞ := μ.toMeasure (Flow.through 1)

lemma mass_lt_top : μ.mass < ∞ := μ.through_one_lt_top

/-- A current is carried by lines if almost no geodesic has an end vertex. -/
def IsLine : Prop := ∀ᵐ p ∂μ.toMeasure, Flow.IsLine p

lemma measure_through [Finite ι] (v : FreeGroup ι) :
    μ.toMeasure (Flow.through v) = μ.mass := by
  have h := Flow.smul_through v (1 : FreeGroup ι)
  rw [mul_one] at h
  rw [mass, ← h, ← Measure.map_apply (by fun_prop) (Flow.isClopen_through v).isOpen.measurableSet,
    μ.map_smul]

private lemma measure_compl_iUnion : μ.toMeasure (⋃ v, Flow.through v)ᶜ = 0 := by
  have h : ∀ᵐ p ∂μ.toMeasure, p ∈ ⋃ v, Flow.through v :=
    μ.ae_mem_through.mono fun _ h ↦ Set.mem_iUnion.mpr h
  exact h

/-- A current is carried by lines if almost no geodesic starts at a given vertex. -/
lemma isLine_iff [Finite ι] : μ.IsLine ↔ μ.toMeasure {p | p.1 1 = none} = 0 := by
  have : Countable (FreeGroup ι) := inferInstanceAs (Countable (Quot _))
  constructor
  · intro h
    exact measure_mono_null (t := {p | ¬Flow.IsLine p}) (fun p hp hl ↦ hl.1 1 hp) (ae_iff.mp h)
  · intro h
    have hm (v : FreeGroup ι) : MeasurableSet {p : Flow ι × Flow ι | p.1 v = none} :=
      ((Flow.isClopen_setOf_apply v {none}).preimage continuous_fst).isOpen.measurableSet
    have h1 v : μ.toMeasure {p | p.1 v = none} = 0 := by
      rw [← μ.map_smul v, Measure.map_apply (by fun_prop) (hm v)]
      simpa using h
    have h2 v : μ.toMeasure {p | p.2 v = none} = 0 := by
      have hm : MeasurableSet {p : Flow ι × Flow ι | p.2 v = none} :=
        ((Flow.isClopen_setOf_apply v {none}).preimage continuous_snd).isOpen.measurableSet
      rw [← μ.map_swap, Measure.map_apply measurable_swap hm]
      exact h1 v
    filter_upwards [ae_all_iff.mpr fun v ↦ measure_eq_zero_iff_ae_notMem.mp (h1 v),
      ae_all_iff.mpr fun v ↦ measure_eq_zero_iff_ae_notMem.mp (h2 v), μ.ae_mem_through]
      with p hp1 hp2 ⟨v, hv⟩
    exact ⟨hp1, hp2, fun h ↦ hv.elim (hp1 v) fun hne ↦ hne (by rw [h])⟩

/-- A current is determined by its values on clopen sets of geodesics through a vertex. -/
lemma ext_of_isClopen [Finite ι] {μ ν : Current ι} (h : ∀ v K, IsClopen K → K ⊆ Flow.through v →
    μ.toMeasure K = ν.toMeasure K) : μ = ν := by
  have : Countable (FreeGroup ι) := inferInstanceAs (Countable (Quot _))
  obtain ⟨e, he⟩ := exists_surjective_nat (FreeGroup ι)
  have key : μ.toMeasure = ν.toMeasure := by
    refine measure_ext_of_isClopen (fun i ↦ Flow.through (e i)) (fun i ↦ Flow.isClopen_through _)
      ?_ ?_ (fun i ↦ ?_) fun i ↦ h (e i)
    · rw [he.iUnion_comp Flow.through]; exact μ.measure_compl_iUnion
    · rw [he.iUnion_comp Flow.through]; exact ν.measure_compl_iUnion
    · rw [μ.measure_through]; exact μ.mass_lt_top.ne
  cases μ; cases ν; congr

/-- Convergence of currents along a filter, tested on clopen sets of geodesics through a vertex. -/
def TendsTo {α : Type*} (μ : α → Current ι) (u : Filter α) (ν : Current ι) : Prop :=
  ∀ v K, IsClopen K → K ⊆ Flow.through v →
    Tendsto (fun n ↦ (μ n).toMeasure K) u (𝓝 (ν.toMeasure K))

lemma TendsTo.mass {α : Type*} {μ : α → Current ι} {u : Filter α} {ν : Current ι}
    (h : TendsTo μ u ν) : Tendsto (fun n ↦ (μ n).mass) u (𝓝 ν.mass) :=
  h 1 _ (Flow.isClopen_through 1) subset_rfl

lemma TendsTo.unique [Finite ι] {α : Type*} {μ : α → Current ι} {u : Filter α} [u.NeBot]
    {ν ν' : Current ι} (h : TendsTo μ u ν) (h' : TendsTo μ u ν') : ν = ν' :=
  ext_of_isClopen fun v K hK hKv ↦ tendsto_nhds_unique (h v K hK hKv) (h' v K hK hKv)

lemma TendsTo.congr {α : Type*} {μ μ' : α → Current ι} {u : Filter α} {ν : Current ι}
    (h : TendsTo μ u ν) (h' : ∀ᶠ n in u, μ n = μ' n) : TendsTo μ' u ν :=
  fun v K hK hKv ↦ (h v K hK hKv).congr' (h'.mono fun _ h ↦ by rw [h])

lemma TendsTo.isLine [Finite ι] {α : Type*} {μ : α → Current ι} {u : Filter α} [u.NeBot]
    {ν : Current ι} (h : TendsTo μ u ν) (hμ : ∀ᶠ n in u, (μ n).IsLine) : ν.IsLine := by
  refine ν.isLine_iff.mpr (tendsto_nhds_unique (h 1 _
    ((Flow.isClopen_setOf_apply 1 {none}).preimage continuous_fst) fun p hp ↦ .inl hp) ?_)
  exact tendsto_const_nhds.congr' (hμ.mono fun n hn ↦ ((μ n).isLine_iff.mp hn).symm)

/-- Compactness, `ann:current-compactness`. Currents of bounded mass have a limit along any
ultrafilter. -/
theorem exists_tendsTo [Finite ι] {α : Type*} (u : Ultrafilter α) (μ : α → Current ι) {C : ℝ≥0}
    (hC : ∀ᶠ n in u, (μ n).mass ≤ C) : ∃ ν, TendsTo μ u ν := by
  have : Countable (FreeGroup ι) := inferInstanceAs (Countable (Quot _))
  obtain ⟨e, he⟩ := exists_surjective_nat (FreeGroup ι)
  obtain ⟨ν, hν, hlim⟩ := exists_measure_tendsto u (fun n ↦ (μ n).toMeasure)
    (fun i ↦ Flow.through (e i)) (fun i ↦ Flow.isClopen_through _)
    fun i ↦ ⟨C, by simpa only [measure_through] using hC⟩
  rw [he.iUnion_comp Flow.through] at hν
  replace hlim v K (hK : IsClopen K) (h : K ⊆ Flow.through v) :
      Tendsto (fun n ↦ (μ n).toMeasure K) u (𝓝 (ν K)) := by
    obtain ⟨i, rfl⟩ := he v
    exact hlim i K hK h
  have hfin v : ν (Flow.through v) ≤ C :=
    le_of_tendsto (hlim v _ (Flow.isClopen_through v) subset_rfl)
      (by simpa only [measure_through] using hC)
  have hinv (T : Flow ι × Flow ι → Flow ι × Flow ι) (hT : Continuous T) (σ : FreeGroup ι → FreeGroup ι)
      (hσ : ∀ v, T ⁻¹' Flow.through v = Flow.through (σ v)) (hs : σ.Surjective)
      (hm : ∀ n, (μ n).toMeasure.map T = (μ n).toMeasure) : ν.map T = ν := by
    refine measure_ext_of_isClopen (fun i ↦ Flow.through (e i)) (fun i ↦ Flow.isClopen_through _)
      ?_ ?_ (fun i ↦ ?_) fun i K hK hKi ↦ ?_
    · rw [he.iUnion_comp Flow.through, Measure.map_apply hT.measurable
        (isOpen_iUnion fun v ↦ (Flow.isClopen_through v).isOpen).measurableSet.compl]
      simp only [Set.preimage_compl, Set.preimage_iUnion, hσ]
      rwa [hs.iUnion_comp Flow.through]
    · rwa [he.iUnion_comp Flow.through]
    · rw [Measure.map_apply hT.measurable (Flow.isClopen_through _).isOpen.measurableSet, hσ]
      exact ((hfin _).trans_lt ENNReal.coe_lt_top).ne
    · rw [Measure.map_apply hT.measurable hK.isOpen.measurableSet]
      refine tendsto_nhds_unique (hlim (σ (e i)) _ (hK.preimage hT) ?_) ?_
      · rw [← hσ]; exact Set.preimage_mono hKi
      · simp only [← Measure.map_apply hT.measurable hK.isOpen.measurableSet, hm]
        exact hlim _ _ hK hKi
  refine ⟨⟨ν, ?_, fun g ↦ ?_, ?_, (hfin 1).trans_lt ENNReal.coe_lt_top⟩, hlim⟩
  · have h : ∀ᵐ p ∂ν, p ∈ ⋃ v, Flow.through v := hν
    exact h.mono fun _ h ↦ Set.mem_iUnion.mp h
  · refine hinv (g • ·) (by fun_prop) (g⁻¹ * ·) (fun v ↦ ?_) (Group.mulLeft_bijective g⁻¹).2
      fun n ↦ (μ n).map_smul g
    have h := Flow.smul_through g (g⁻¹ * v)
    rwa [mul_inv_cancel_left] at h
  · refine hinv Prod.swap continuous_swap id (fun v ↦ ?_) Function.surjective_id
      fun n ↦ (μ n).map_swap
    ext p
    simp only [Flow.through, Set.mem_preimage, Set.mem_ofPred_eq, id, Prod.fst_swap,
      Prod.snd_swap, Flow.hull_comm p.2]

end Current

end Gersten
