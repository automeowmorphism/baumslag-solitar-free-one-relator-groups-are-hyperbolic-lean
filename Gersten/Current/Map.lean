module

public import Gersten.Current.Word
public import Gersten.Tree.Rational

/-!
# Induction of currents along an injection

This file proves the part of `ann:current-induction` that we use. We also show that induction sends
the current of a word `c` to the current of its image.
-/

@[expose] public section

open MeasureTheory Filter Topology
open scoped ENNReal NNReal

namespace Gersten

variable {ι κ τ : Type*} [Finite ι] [DecidableEq ι] [Finite κ] [DecidableEq κ] [Finite τ]
  [DecidableEq τ]

namespace Current

omit [Finite ι] [DecidableEq ι] [Finite κ] [DecidableEq κ] in
private lemma mk_mul_map (θ : FreeGroup κ →* FreeGroup ι) (g : FreeGroup ι) (x : FreeGroup κ) :
    ((g * θ x : FreeGroup ι) : FreeGroup ι ⧸ θ.range) = g := QuotientGroup.mk_mul_of_mem g ⟨x, rfl⟩

/-- The boundary map on geodesics, followed by the translation by `g`. -/
private noncomputable def push (θ : FreeGroup κ →* FreeGroup ι) (hθ : Function.Injective θ)
    (g : FreeGroup ι) (p : Flow κ × Flow κ) : Flow ι × Flow ι :=
  g • p.map (Flow.map θ hθ) (Flow.map θ hθ)

section push

variable {θ : FreeGroup κ →* FreeGroup ι} (hθ : Function.Injective θ)

private lemma continuous_push (g : FreeGroup ι) : Continuous (push θ hθ g) :=
  ((Flow.continuous_map hθ).prodMap (Flow.continuous_map hθ)).const_smul g

@[fun_prop] private lemma measurable_push (g : FreeGroup ι) : Measurable (push θ hθ g) :=
  (continuous_push hθ g).measurable

/-- The image of a current depends only on the coset of the translation. -/
private lemma map_push_mul (μ : Current κ) (g : FreeGroup ι) (x : FreeGroup κ) :
    μ.toMeasure.map (push θ hθ (g * θ x)) = μ.toMeasure.map (push θ hθ g) := by
  conv_rhs => rw [← μ.map_smul x, Measure.map_map (by fun_prop) (by fun_prop)]
  congr with p : 1
  simp [push, Prod.ext_iff, Flow.map_smul, mul_smul]

/-- The sum over the cosets can be computed with any choice of representatives. -/
private lemma sum_push_eq (μ : Current κ) {α : Type*} (f : α → FreeGroup ι)
    (hf : Function.Bijective fun a ↦ (f a : FreeGroup ι ⧸ θ.range)) :
    Measure.sum (fun c : FreeGroup ι ⧸ θ.range ↦ μ.toMeasure.map (push θ hθ c.out)) =
      .sum fun a ↦ μ.toMeasure.map (push θ hθ (f a)) := by
  rw [← Measure.sum_comp_equiv (Equiv.ofBijective _ hf)]
  congr with a : 1
  obtain ⟨⟨_, x, rfl⟩, hx⟩ := QuotientGroup.mk_out_eq_mul θ.range (f a)
  rw [Function.comp_apply, Equiv.ofBijective_apply, hx, map_push_mul]

include hθ in
/-- If the image of a geodesic passes through `w`, then the geodesic passes through a vertex whose
image is close to `w`. Conversely, the image of a geodesic through `1` passes close to `1`. -/
private lemma exists_preimage_push_subset : ∃ D,
    (∀ g w, push θ hθ g ⁻¹' Flow.through w ⊆
      ⋃ v ∈ {v | len (g⁻¹ * w) (θ v) ≤ D}, Flow.through v) ∧
    Flow.through 1 ⊆ ⋃ w ∈ {w | len 1 w ≤ D}, push θ hθ 1 ⁻¹' Flow.through w := by
  obtain ⟨D, hD⟩ := exists_hull_map_near hθ
  refine ⟨D, fun g w p hp ↦ ?_, fun p hp ↦ ?_⟩
  · obtain ⟨v, hv, h⟩ := (hD p.1 p.2).2 (g⁻¹ * w) (Flow.mem_hull_smul.mp hp)
    exact Set.mem_biUnion (by rwa [Set.mem_ofPred_eq, len_comm]) hv
  · obtain ⟨w, hw, h⟩ := (hD p.1 p.2).1 1 hp
    rw [map_one] at h
    refine Set.mem_biUnion h ?_
    simpa [push, Flow.through] using hw

include hθ in
/-- Only finitely many cosets contribute to the geodesics through a vertex. -/
private lemma exists_finset_preimage_push (w : FreeGroup ι) :
    ∃ s : Finset (FreeGroup ι ⧸ θ.range), ∀ c ∉ s, push θ hθ c.out ⁻¹' Flow.through w = ∅ := by
  obtain ⟨D, hD, -⟩ := exists_preimage_push_subset hθ
  have hfin := (finite_setOf_len_le w D).image ((↑) : FreeGroup ι → FreeGroup ι ⧸ θ.range)
  refine ⟨hfin.toFinset, fun c hc ↦ Set.eq_empty_of_forall_notMem fun p hp ↦ hc ?_⟩
  obtain ⟨v, hv, -⟩ := Set.mem_iUnion₂.mp (hD _ _ hp)
  refine hfin.mem_toFinset.mpr (Set.mem_image _ _ _ |>.mpr ⟨c.out * θ v, ?_, ?_⟩)
  · rwa [Set.mem_ofPred_eq, ← len_mul_left c.out, mul_inv_cancel_left] at hv
  · rw [mk_mul_map, QuotientGroup.out_eq']

include hθ in
/-- The upper bound for the mass of the induced current. -/
private lemma exists_sum_push_le : ∃ C : ℝ≥0, ∀ μ : Current κ,
    Measure.sum (fun c : FreeGroup ι ⧸ θ.range ↦ μ.toMeasure.map (push θ hθ c.out))
      (Flow.through 1) ≤ C * μ.mass := by
  obtain ⟨D, hD, -⟩ := exists_preimage_push_subset hθ
  obtain ⟨s, hs⟩ := exists_finset_preimage_push hθ 1
  have hfin (c : FreeGroup ι ⧸ θ.range) := finite_setOf_len_map_le hθ (c.out⁻¹ * 1) D
  refine ⟨∑ c ∈ s, (hfin c).toFinset.card, fun μ ↦ ?_⟩
  have hm := (Flow.isClopen_through (1 : FreeGroup ι)).isOpen.measurableSet
  rw [Measure.sum_apply _ hm, tsum_eq_sum (s := s) fun c hc ↦ by
    rw [Measure.map_apply (by fun_prop) hm, hs c hc, measure_empty]]
  push_cast
  rw [Finset.sum_mul]
  refine Finset.sum_le_sum fun c _ ↦ ?_
  rw [Measure.map_apply (by fun_prop) hm]
  calc
    _ ≤ μ.toMeasure (⋃ v ∈ (hfin c).toFinset, Flow.through v) :=
      measure_mono (by simpa using hD c.out 1)
    _ ≤ ∑ v ∈ (hfin c).toFinset, μ.toMeasure (Flow.through v) := measure_biUnion_finset_le _ _
    _ = _ := by simp [measure_through]

end push

/-- Induction of a current along an injection `θ`. The image of the current under the boundary map
is summed over the cosets of the range of `θ`. -/
noncomputable def map (θ : FreeGroup κ →* FreeGroup ι) (hθ : Function.Injective θ)
    (μ : Current κ) : Current ι where
  toMeasure := .sum fun c : FreeGroup ι ⧸ θ.range ↦
    μ.toMeasure.map fun p ↦ c.out • p.map (Flow.map θ hθ) (Flow.map θ hθ)
  ae_mem_through := by
    have hm : MeasurableSet {p : Flow ι × Flow ι | ∃ v, p ∈ Flow.through v} := by
      simp only [Set.ofPred_exists]
      exact (isOpen_iUnion fun v ↦ (Flow.isClopen_through v).isOpen).measurableSet
    obtain ⟨D, hD⟩ := exists_hull_map_near hθ
    refine (Measure.ae_sum_iff' hm).mpr fun c ↦
      (ae_map_iff (measurable_push hθ _).aemeasurable hm).mpr (μ.ae_mem_through.mono ?_)
    rintro p ⟨v, hv⟩
    obtain ⟨w, hw, -⟩ := (hD p.1 p.2).1 v hv
    exact ⟨c.out * w, by simpa [push, Flow.through] using hw⟩
  map_smul g := by
    rw [Measure.map_sum (by fun_prop)]
    refine Eq.trans ?_ (sum_push_eq hθ μ (fun c : FreeGroup ι ⧸ θ.range ↦ g * c.out) ?_).symm
    · congr with c : 1
      change (μ.toMeasure.map (push θ hθ c.out)).map (g • ·) = _
      rw [Measure.map_map (by fun_prop) (measurable_push hθ _)]
      exact congrArg μ.toMeasure.map (funext fun p ↦
        smul_smul g c.out (p.map (Flow.map θ hθ) (Flow.map θ hθ)))
    · convert MulAction.bijective (α := FreeGroup ι) (β := FreeGroup ι ⧸ θ.range) g with c
      conv_rhs => rw [← c.out_eq']
      rfl
  map_swap := by
    rw [Measure.map_sum measurable_swap.aemeasurable]
    congr with c : 1
    change (μ.toMeasure.map (push θ hθ c.out)).map .swap = μ.toMeasure.map (push θ hθ c.out)
    conv_rhs => rw [← μ.map_swap]
    rw [Measure.map_map measurable_swap (measurable_push hθ _),
      Measure.map_map (measurable_push hθ _) measurable_swap]
    rfl
  through_one_lt_top := by
    obtain ⟨C, hC⟩ := exists_sum_push_le hθ
    exact (hC μ).trans_lt (ENNReal.mul_lt_top ENNReal.coe_lt_top μ.mass_lt_top)

variable {θ : FreeGroup κ →* FreeGroup ι} (hθ : Function.Injective θ)

private lemma toMeasure_map (μ : Current κ) {α : Type*} (f : α → FreeGroup ι)
    (hf : Function.Bijective fun a ↦ (f a : FreeGroup ι ⧸ θ.range)) :
    (μ.map θ hθ).toMeasure = .sum fun a ↦ μ.toMeasure.map (push θ hθ (f a)) :=
  sum_push_eq hθ μ f hf

private lemma bijective_out {G : Type*} [Group G] (H : Subgroup G) :
    Function.Bijective fun c : G ⧸ H ↦ (c.out : G ⧸ H) := by
  convert Function.bijective_id with c
  exact c.out_eq'

include hθ in
/-- The two norm inequalities of `ann:current-induction`. -/
theorem exists_mass_map_le : ∃ C : ℝ≥0, ∀ μ : Current κ,
    (μ.map θ hθ).mass ≤ C * μ.mass ∧ μ.mass ≤ C * (μ.map θ hθ).mass := by
  obtain ⟨C, hC⟩ := exists_sum_push_le hθ
  obtain ⟨D, -, hD⟩ := exists_preimage_push_subset hθ
  have hfin := finite_setOf_len_le (1 : FreeGroup ι) D
  refine ⟨max C hfin.toFinset.card, fun μ ↦ ⟨(hC μ).trans ?_, ?_⟩⟩
  · gcongr
    exact le_max_left _ _
  have hle (w : FreeGroup ι) :
      μ.toMeasure (push θ hθ 1 ⁻¹' Flow.through w) ≤ (μ.map θ hθ).mass := by
    have hm := (Flow.isClopen_through w).isOpen.measurableSet
    obtain ⟨⟨_, x, rfl⟩, hx⟩ := QuotientGroup.mk_out_eq_mul θ.range 1
    rw [← measure_through _ w, ← Measure.map_apply (by fun_prop) hm, ← map_push_mul hθ μ 1 x, ← hx]
    exact Measure.le_sum (fun c : FreeGroup ι ⧸ θ.range ↦ μ.toMeasure.map (push θ hθ c.out)) _ _
  calc
    μ.mass ≤ μ.toMeasure (⋃ w ∈ hfin.toFinset, push θ hθ 1 ⁻¹' Flow.through w) :=
      measure_mono (by simpa using hD)
    _ ≤ ∑ w ∈ hfin.toFinset, μ.toMeasure (push θ hθ 1 ⁻¹' Flow.through w) :=
      measure_biUnion_finset_le _ _
    _ ≤ ∑ w ∈ hfin.toFinset, (μ.map θ hθ).mass := Finset.sum_le_sum fun w _ ↦ hle w
    _ = (hfin.toFinset.card : ℝ≥0) * (μ.map θ hθ).mass := by simp
    _ ≤ _ := by
      gcongr
      exact le_max_right _ _

omit [DecidableEq κ] in
/-- Convergence can be tested on clopen sets of geodesics that pass through one of finitely many
vertices. -/
private lemma TendsTo.of_subset_biUnion {α : Type*} {μ : α → Current κ} {u : Filter α}
    {ν : Current κ} (h : TendsTo μ u ν) (s : Finset (FreeGroup κ)) {K : Set (Flow κ × Flow κ)}
    (hK : IsClopen K) (hs : K ⊆ ⋃ v ∈ s, Flow.through v) :
    Tendsto (fun n ↦ (μ n).toMeasure K) u (𝓝 (ν.toMeasure K)) := by
  classical
  induction s using Finset.induction_on generalizing K with
  | empty =>
    obtain rfl : K = ∅ := by simpa using hs
    simpa using tendsto_const_nhds
  | insert v s _ ih =>
    have hv := Flow.isClopen_through v
    have h1 := h v _ (hK.inter hv) Set.inter_subset_right
    have h2 := ih (hK.diff hv) fun p hp ↦ by
      have := hs hp.1
      rw [Finset.set_biUnion_insert] at this
      exact this.resolve_left hp.2
    simpa only [measure_inter_add_sdiff _ hv.isOpen.measurableSet] using h1.add h2

/-- Induction is continuous. -/
theorem TendsTo.map {α : Type*} {μ : α → Current κ} {u : Filter α} {ν : Current κ}
    (h : TendsTo μ u ν) : TendsTo (fun n ↦ (μ n).map θ hθ) u (ν.map θ hθ) := by
  intro w K hK hKw
  obtain ⟨D, hD, -⟩ := exists_preimage_push_subset hθ
  obtain ⟨s, hs⟩ := exists_finset_preimage_push hθ w
  have key (μ : Current κ) : (μ.map θ hθ).toMeasure K =
      ∑ c ∈ s, μ.toMeasure (push θ hθ c.out ⁻¹' K) := by
    rw [toMeasure_map hθ μ _ (bijective_out _), Measure.sum_apply _ hK.isOpen.measurableSet]
    simp only [Measure.map_apply (measurable_push hθ _) hK.isOpen.measurableSet]
    exact tsum_eq_sum fun c hc ↦
      measure_mono_null (Set.preimage_mono hKw) (by rw [hs c hc, measure_empty])
  simp only [key]
  refine tendsto_finsetSum _ fun c _ ↦ h.of_subset_biUnion
    (finite_setOf_len_map_le hθ (c.out⁻¹ * w) D).toFinset (hK.preimage (continuous_push hθ _)) ?_
  simpa using (Set.preimage_mono hKw).trans (hD c.out w)

omit [Finite ι] [DecidableEq ι] in
private lemma ext_toMeasure {μ ν : Current ι} (h : μ.toMeasure = ν.toMeasure) : μ = ν := by
  cases μ; cases ν; congr

/-- Induction is functorial. -/
theorem map_map {φ : FreeGroup ι →* FreeGroup τ} (hφ : Function.Injective φ) (μ : Current κ) :
    (μ.map θ hθ).map φ hφ = μ.map (φ.comp θ) (hφ.comp hθ) := by
  refine ext_toMeasure ?_
  rw [toMeasure_map hφ _ _ (bijective_out _), toMeasure_map hθ _ _ (bijective_out _),
    toMeasure_map (θ := φ.comp θ) (hφ.comp hθ) μ
      (fun a : (FreeGroup τ ⧸ φ.range) × (FreeGroup ι ⧸ θ.range) ↦ a.1.out * φ a.2.out) ?_]
  · refine .trans ?_ (Measure.sum_sum fun (d : FreeGroup τ ⧸ φ.range) (c : FreeGroup ι ⧸ θ.range) ↦
      μ.toMeasure.map (push (φ.comp θ) (hφ.comp hθ) (d.out * φ c.out)))
    congr with d : 1
    rw [Measure.map_sum (by fun_prop)]
    congr with c : 1
    rw [Measure.map_map (by fun_prop) (by fun_prop)]
    congr with p : 1
    simp [push, Prod.ext_iff, Flow.map_smul, Flow.map_map, mul_smul]
  · constructor
    · rintro ⟨d, c⟩ ⟨d', c'⟩ h
      obtain ⟨x, hx⟩ := QuotientGroup.eq.mp h
      have hx' : d.out * φ (c.out * θ x) = d'.out * φ c'.out := by
        simp only [MonoidHom.comp_apply] at hx
        rw [map_mul, hx]
        simp [mul_assoc]
      obtain rfl : d = d' := by
        rw [← d.out_eq', ← d'.out_eq']
        have := congrArg ((↑) : FreeGroup τ → FreeGroup τ ⧸ φ.range) hx'
        rwa [mk_mul_map, mk_mul_map] at this
      have := congrArg ((↑) : FreeGroup ι → FreeGroup ι ⧸ θ.range) (hφ (mul_left_cancel hx'))
      rw [mk_mul_map, QuotientGroup.out_eq', QuotientGroup.out_eq'] at this
      rw [this]
    · intro e
      obtain ⟨g, rfl⟩ := QuotientGroup.mk_surjective e
      obtain ⟨⟨_, x, rfl⟩, hx⟩ := QuotientGroup.mk_out_eq_mul φ.range g
      obtain ⟨⟨_, y, rfl⟩, hy⟩ := QuotientGroup.mk_out_eq_mul θ.range x⁻¹
      refine ⟨(g, (x⁻¹ : FreeGroup ι)), ?_⟩
      simp only [hx, hy]
      rw [map_mul, map_inv, ← mul_assoc, mul_inv_cancel_right]
      exact QuotientGroup.mk_mul_of_mem _ ⟨y, rfl⟩

@[simp] theorem map_id (μ : Current κ) : μ.map (.id _) Function.injective_id = μ := by
  refine ext_toMeasure ?_
  rw [toMeasure_map Function.injective_id μ (fun _ : Unit ↦ 1) ?_, Measure.sum_fintype]
  · have : push (.id (FreeGroup κ)) Function.injective_id 1 = id := by
      ext1 p
      simp [push, Prod.ext_iff, Flow.map_id]
    simp [this]
  · refine ⟨fun _ _ _ ↦ rfl, fun c ↦ ⟨(), ?_⟩⟩
    obtain ⟨g, rfl⟩ := QuotientGroup.mk_surjective c
    exact QuotientGroup.eq.mpr ⟨_, rfl⟩

theorem isLine_map (μ : Current κ) : (μ.map θ hθ).IsLine ↔ μ.IsLine := by
  have hm : MeasurableSet {p : Flow ι × Flow ι | Flow.IsLine p} :=
    (Flow.isClosed_setOf_isEnd.preimage continuous_fst).measurableSet.inter
      ((Flow.isClosed_setOf_isEnd.preimage continuous_snd).measurableSet.inter
        (isClosed_eq continuous_fst continuous_snd).measurableSet.compl)
  have h (g : FreeGroup ι) (p : Flow κ × Flow κ) :
      Flow.IsLine (push θ hθ g p) ↔ Flow.IsLine p := by
    simp [push, Flow.IsLine, Flow.isEnd_smul, (Flow.map_injective hθ).eq_iff]
  rw [IsLine, toMeasure_map hθ μ _ (bijective_out _), Measure.ae_sum_iff' hm]
  simp only [ae_map_iff (measurable_push hθ _).aemeasurable hm, h, forall_const]
  rfl

/-- An inner automorphism of the target does not change the induced current. -/
theorem map_conj {μ : Current κ} (hμ : μ.IsLine) (g : FreeGroup ι) :
    μ.map ((MulAut.conj g).toMonoidHom.comp θ) ((MulAut.conj g).injective.comp hθ) =
      μ.map θ hθ := by
  refine ext_toMeasure ?_
  refine (toMeasure_map (θ := (MulAut.conj g).toMonoidHom.comp θ) _ μ _ (bijective_out _)).trans ?_
  rw [toMeasure_map hθ μ (fun c : FreeGroup ι ⧸
    ((MulAut.conj g).toMonoidHom.comp θ).range ↦ c.out * g) ?_]
  · congr with c : 1
    refine Measure.map_congr (hμ.mono fun p hp ↦ ?_)
    simpa [push, Prod.ext_iff, mul_smul] using
      ⟨Flow.map_conj hθ g hp.1, Flow.map_conj hθ g hp.2.1⟩
  · constructor
    · intro c c' h
      obtain ⟨x, hx⟩ := QuotientGroup.eq.mp h
      rw [← c.out_eq', ← c'.out_eq']
      refine QuotientGroup.eq.mpr ⟨x, ?_⟩
      simp [hx, mul_assoc]
    · intro c
      obtain ⟨h, rfl⟩ := QuotientGroup.mk_surjective c
      obtain ⟨⟨_, x, rfl⟩, hx⟩ := QuotientGroup.mk_out_eq_mul
        ((MulAut.conj g).toMonoidHom.comp θ).range (h * g⁻¹)
      refine ⟨(h * g⁻¹ : FreeGroup ι), QuotientGroup.eq.mpr ⟨x⁻¹, ?_⟩⟩
      simp only [hx]
      simp [mul_assoc]

private lemma toMeasure_ofWord (c : FreeGroup ι) : (ofWord c).toMeasure =
    .sum fun g : FreeGroup ι ↦ .dirac (Flow.ofVertex g, Flow.ofVertex (g * c)) +
      .dirac (Flow.ofVertex (g * c), Flow.ofVertex g) := rfl

theorem map_ofWord (c : FreeGroup κ) : (ofWord c).map θ hθ = ofWord (θ c) := by
  refine ext_toMeasure ?_
  have hb : Function.Bijective
      fun a : (FreeGroup ι ⧸ θ.range) × FreeGroup κ ↦ a.1.out * θ a.2 := by
    constructor
    · rintro ⟨d, x⟩ ⟨d', x'⟩ h
      obtain rfl : d = d' := by
        have := congrArg ((↑) : FreeGroup ι → FreeGroup ι ⧸ θ.range) h
        simpa only [mk_mul_map, QuotientGroup.out_eq'] using this
      exact congrArg _ (hθ (mul_left_cancel h))
    · intro g
      obtain ⟨⟨_, x, rfl⟩, hx⟩ := QuotientGroup.mk_out_eq_mul θ.range g
      exact ⟨(g, x⁻¹), by simp [hx]⟩
  rw [toMeasure_map hθ _ _ (bijective_out _), toMeasure_ofWord, toMeasure_ofWord,
    ← Measure.sum_comp_equiv (Equiv.ofBijective _ hb)]
  refine .trans ?_ (Measure.sum_sum fun (d : FreeGroup ι ⧸ θ.range) (x : FreeGroup κ) ↦
    .dirac (Flow.ofVertex (d.out * θ x), Flow.ofVertex (d.out * θ x * θ c)) +
      .dirac (Flow.ofVertex (d.out * θ x * θ c), Flow.ofVertex (d.out * θ x)))
  congr with d : 1
  rw [Measure.map_sum (by fun_prop)]
  congr with x : 1
  rw [Measure.map_add _ _ (by fun_prop), Measure.map_dirac' (by fun_prop),
    Measure.map_dirac' (by fun_prop)]
  simp [push, mul_assoc]

omit [DecidableEq ι] in
private lemma toMeasure_smul (r : ℝ≥0) (μ : Current ι) :
    (μ.smul r).toMeasure = r • μ.toMeasure := rfl

lemma map_smul' (r : ℝ≥0) (μ : Current κ) : (μ.smul r).map θ hθ = (μ.map θ hθ).smul r := by
  refine ext_toMeasure (Measure.ext fun s hs ↦ ?_)
  simp only [toMeasure_smul, toMeasure_map hθ _ _ (bijective_out _), smul_apply,
    Measure.sum_apply _ hs, Measure.map_smul _ (measurable_push hθ _).aemeasurable]
  exact ENNReal.tsum_const_smul _

end Current

end Gersten
