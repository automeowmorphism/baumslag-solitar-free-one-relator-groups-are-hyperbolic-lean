module

public import Gersten.Current.Basic
public import Mathlib.MeasureTheory.Measure.Dirac.Basic
public import Mathlib.MeasureTheory.Measure.Module
public import Mathlib.MeasureTheory.Measure.AEMeasurable

/-!
# Currents of words

The current of a word `c` is carried by the finite segments `[g, g * c]`, in both orientations. We
also define the scaling of a current by a nonnegative real number.
-/

@[expose] public section

open MeasureTheory
open scoped ENNReal NNReal

namespace Gersten

variable {ι : Type*} [Finite ι] [DecidableEq ι]

omit [Finite ι] in
/-- The geodesic from `x` to `y` has `len x y + 1` vertices. -/
private lemma encard_hull_ofVertex (x y : FreeGroup ι) :
    (Flow.hull (.ofVertex x) (.ofVertex y)).encard = len x y + 1 := by
  have hle (n : ℕ) : len x (Flow.ray (.ofVertex y) x n) ≤ n := by
    induction n with
    | zero => simp
    | succ n ih =>
      have h1 := len_triangle x (Flow.ray (.ofVertex y) x n) (Flow.ray (.ofVertex y) x (n + 1))
      have h2 := Flow.len_ray_succ_le (.ofVertex y) x n
      omega
  have hray (n : ℕ) (hn : n ≤ len x y) : len x (Flow.ray (.ofVertex y) x n) = n := by
    refine Flow.len_ray fun m hm h ↦ ?_
    have := hle m
    rw [dir_eq_none.mp h] at this
    omega
  have himage : Flow.hull (.ofVertex x) (.ofVertex y) =
      Flow.ray (.ofVertex y) x '' Finset.range (len x y + 1) := by
    refine Set.Subset.antisymm (fun v hv ↦ ⟨len x v, ?_, Flow.ray_len_of_mem_hull hv⟩) ?_
    · have := Flow.mem_hull_ofVertex.mp hv
      simp only [Finset.coe_range, Set.mem_Iio]
      omega
    · rintro _ ⟨n, -, rfl⟩
      exact Flow.ray_mem_hull _ x n
  rw [himage, Set.InjOn.encard_image, Set.encard_coe_eq_coe_finsetCard, Finset.card_range]
  · simp
  · intro m hm n hn h
    simp only [Finset.coe_range, Set.mem_Iio] at hm hn
    rw [← hray m (by omega), h, hray n (by omega)]

namespace Current

private lemma sum_dirac_through (c : FreeGroup ι) :
    Measure.sum (fun g : FreeGroup ι ↦ .dirac (Flow.ofVertex g, Flow.ofVertex (g * c)) +
      .dirac (Flow.ofVertex (g * c), Flow.ofVertex g)) (Flow.through 1) = 2 * (len 1 c + 1) := by
  classical
  have hm := (Flow.isClopen_through (1 : FreeGroup ι)).isOpen.measurableSet
  have h (g : FreeGroup ι) : (Flow.ofVertex g, Flow.ofVertex (g * c)) ∈ Flow.through 1 ↔
      g⁻¹ ∈ Flow.hull (.ofVertex 1) (.ofVertex c) := by
    simpa [Flow.through] using
      Flow.mem_hull_smul (g := g) (v := 1) (p := .ofVertex 1) (q := .ofVertex c)
  have h' (g : FreeGroup ι) : (Flow.ofVertex (g * c), Flow.ofVertex g) ∈ Flow.through 1 ↔
      g⁻¹ ∈ Flow.hull (.ofVertex 1) (.ofVertex c) := by
    rw [← h]
    exact Set.ext_iff.mp (Flow.hull_comm _ _) 1
  rw [Measure.sum_apply _ hm, ← (Equiv.inv (FreeGroup ι)).tsum_eq]
  simp only [add_apply, Measure.dirac_apply' _ hm, Set.indicator_apply, h, h',
    Equiv.inv_apply, inv_inv, Pi.one_apply, ← two_mul]
  rw [ENNReal.tsum_mul_left]
  congr 1
  have := encard_hull_ofVertex 1 c
  have h2 := ENNReal.tsum_set_one (Flow.hull (.ofVertex 1) (.ofVertex c))
  rw [this, tsum_subtype _ fun _ ↦ (1 : ℝ≥0∞)] at h2
  simpa [Set.indicator_apply] using h2

/-- The current of a word `c`. It is carried by the translates of the segment from `1` to `c`, in
both orientations. -/
noncomputable def ofWord (c : FreeGroup ι) : Current ι where
  toMeasure := .sum fun g : FreeGroup ι ↦
    .dirac (Flow.ofVertex g, Flow.ofVertex (g * c)) +
      .dirac (Flow.ofVertex (g * c), Flow.ofVertex g)
  ae_mem_through := by
    have : Countable (FreeGroup ι) := inferInstanceAs (Countable (Quot _))
    refine Measure.ae_sum_iff.mpr fun g ↦ ae_add_measure_iff.mpr ⟨?_, ?_⟩ <;>
      rw [ae_dirac_eq] <;> exact ⟨_, .inl (dir_self _)⟩
  map_smul g := by
    conv_rhs => rw [← Measure.sum_comp_equiv (Equiv.mulLeft g)]
    rw [Measure.map_sum (by fun_prop)]
    congr with h : 1
    rw [Measure.map_add _ _ (by fun_prop), Measure.map_dirac' (by fun_prop),
      Measure.map_dirac' (by fun_prop)]
    simp [mul_assoc]
  map_swap := by
    rw [Measure.map_sum measurable_swap.aemeasurable]
    congr with g : 1
    rw [Measure.map_add _ _ measurable_swap, Measure.map_dirac' measurable_swap,
      Measure.map_dirac' measurable_swap, add_comm]
    rfl
  through_one_lt_top := by
    rw [sum_dirac_through]
    exact ENNReal.mul_lt_top (by simp) (by simp)

lemma mass_ofWord (c : FreeGroup ι) : (ofWord c).mass = 2 * (len 1 c + 1) := sum_dirac_through c

/-- The geodesics of the current of a word that start at the vertex `1` have mass two. -/
lemma ofWord_apply_start (c : FreeGroup ι) : (ofWord c).toMeasure {p | p.1 1 = none} = 2 := by
  have hm : MeasurableSet {p : Flow ι × Flow ι | p.1 1 = none} :=
    ((Flow.isClopen_setOf_apply 1 {none}).preimage continuous_fst).isOpen.measurableSet
  rw [ofWord, Measure.sum_apply _ hm]
  simp only [add_apply]
  rw [tsum_add, tsum_eq_single 1, tsum_eq_single c⁻¹]
  · simp [Measure.dirac_apply' _ hm, one_add_one_eq_two]
  · intro g hg
    simpa [Measure.dirac_apply' _ hm] using fun h ↦ hg (eq_inv_of_mul_eq_one_left h.symm)
  · intro g hg
    simpa [Measure.dirac_apply' _ hm] using hg.symm

/-- Scaling a current by a nonnegative real number. -/
noncomputable def smul (r : ℝ≥0) (μ : Current ι) : Current ι where
  toMeasure := r • μ.toMeasure
  ae_mem_through := Measure.ae_smul_measure μ.ae_mem_through r
  map_smul g := by rw [Measure.map_smul _ (by fun_prop), μ.map_smul]
  map_swap := by rw [Measure.map_smul _ measurable_swap.aemeasurable, μ.map_swap]
  through_one_lt_top := ENNReal.mul_lt_top ENNReal.coe_lt_top μ.through_one_lt_top

omit [DecidableEq ι] in
lemma mass_smul (r : ℝ≥0) (μ : Current ι) : (μ.smul r).mass = r * μ.mass := rfl

omit [DecidableEq ι] in
lemma IsLine.smul (r : ℝ≥0) {μ : Current ι} (hμ : μ.IsLine) : (μ.smul r).IsLine :=
  Measure.ae_smul_measure hμ r

end Current

end Gersten
