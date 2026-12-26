module

public import Gersten.Current.Comap
import Mathlib.MeasureTheory.Integral.Lebesgue.Add

/-!
# Expanding automorphisms kill invariant currents

Let `β` be an automorphism of a free group of finite rank such that every element becomes more than
four times as long under `β` or under its inverse. This file shows that a current of lines that is
invariant under `β` is zero.

For a line through `1` we compare the point `x` at distance `m` from `1` with its image. The length
of `β x` is, up to a constant, at most the number of vertices `β u` on the image line for which `u`
has length at most about `m`. On average over the lines there are at most `2 * m` of these, up to
a constant, because we may translate `β u` to `1` instead.
-/

public section

open MeasureTheory
open scoped ENNReal

namespace Gersten

variable {κ : Type*} [DecidableEq κ]

/-- A geodesic has at most two vertices at each distance from `1`. -/
private lemma card_le_of_mem_hull {p q : Flow κ} {r : ℕ} {s : Finset (FreeGroup κ)}
    (hs : ∀ v ∈ s, v ∈ Flow.hull p q ∧ len 1 v ≤ r) : s.card ≤ 2 * (r + 1) := by
  have hsub : s ⊆ (Finset.range (r + 1)).image (Flow.ray p 1) ∪
      (Finset.range (r + 1)).image (Flow.ray q 1) := fun v hv ↦ by
    obtain ⟨hv, hr⟩ := hs v hv
    have hr : len 1 v ∈ Finset.range (r + 1) := Finset.mem_range.mpr (by omega)
    refine Finset.mem_union.mpr ((Flow.hull_subset_union p q (.ofVertex 1) hv).imp ?_ ?_)
    · rw [Flow.hull_comm]
      exact fun h ↦ Finset.mem_image.mpr ⟨_, hr, Flow.ray_len_of_mem_hull h⟩
    · exact fun h ↦ Finset.mem_image.mpr ⟨_, hr, Flow.ray_len_of_mem_hull h⟩
  have h1 := (Finset.card_le_card hsub).trans (Finset.card_union_le _ _)
  have h2 := Finset.card_image_le (s := Finset.range (r + 1)) (f := Flow.ray p 1)
  have h3 := Finset.card_image_le (s := Finset.range (r + 1)) (f := Flow.ray q 1)
  rw [Finset.card_range] at h2 h3
  omega

/-- The geodesic from `x` to `y` has at least `len x y` vertices. -/
private lemma len_le_card {x y : FreeGroup κ} {s : Finset (FreeGroup κ)}
    (hs : ∀ v ∈ Flow.hull (.ofVertex x) (.ofVertex y), v ∈ s) : len x y ≤ s.card := by
  have hray (n : ℕ) (hn : n < len x y) : len x (Flow.ray (.ofVertex y) x n) = n := by
    refine Flow.len_ray fun m hm h ↦ ?_
    have hle (k : ℕ) : len x (Flow.ray (.ofVertex y) x k) ≤ k := by
      induction k with
      | zero => simp
      | succ k ih =>
        have := len_triangle x (Flow.ray (.ofVertex y) x k) (Flow.ray (.ofVertex y) x (k + 1))
        have := Flow.len_ray_succ_le (.ofVertex y) x k
        omega
    have := hle m
    rw [dir_eq_none.mp h] at this
    omega
  conv_lhs => rw [← Finset.card_range (len x y)]
  refine Finset.card_le_card_of_injOn (Flow.ray (.ofVertex y) x)
    (fun n _ ↦ hs _ (Flow.ray_mem_hull _ x n)) fun m hm n hn h ↦ ?_
  simp only [Finset.coe_range, Set.mem_Iio] at hm hn
  rw [← hray m hm, h, hray n hn]

variable [Finite κ]

/-- The length of the image of a point `x` of a geodesic through `1` is bounded by the number of
vertices `β u` of the image geodesic for which `u` is not much longer than `x`. -/
private lemma exists_len_map_ray_le (β : MulAut (FreeGroup κ)) :
    ∃ C, ∀ (p q : Flow κ) (m : ℕ) (s : Finset (FreeGroup κ)), 1 ∈ Flow.hull p q →
      (∀ u, len 1 u ≤ m + C → β u ∈ Flow.hull (p.map β.toMonoidHom β.injective)
        (q.map β.toMonoidHom β.injective) → u ∈ s) →
      len 1 (β (Flow.ray q 1 m)) ≤ s.card + C := by
  obtain ⟨D, hD⟩ := exists_hull_map_near (θ := β.toMonoidHom) β.injective
  obtain ⟨R, hR⟩ := exists_len_map_le_of_mem_hull β.toMonoidHom
  obtain ⟨A, hA⟩ := exists_len_map_le (β⁻¹ : MulAut (FreeGroup κ)).toMonoidHom
  replace hA x y : len x y ≤ A * len (β x) (β y) := by simpa using hA (β x) (β y)
  refine ⟨2 * D + 3 * (A * D) + A * R, fun p q m s h1 hs ↦ ?_⟩
  set x := Flow.ray q 1 m
  have hx : len 1 x ≤ m := by
    have (k : ℕ) : len 1 (Flow.ray q 1 k) ≤ k := by
      induction k with
      | zero => simp
      | succ k ih =>
        have := len_triangle 1 (Flow.ray q 1 k) (Flow.ray q 1 (k + 1))
        have := Flow.len_ray_succ_le q 1 k
        omega
    exact this m
  -- The images of `1` and `x` are close to the points `β u₀` and `β u₁` of the image geodesic.
  obtain ⟨w₀, hw₀, h₀⟩ := (hD p q).1 1 h1
  obtain ⟨w₁, hw₁, h₁⟩ := (hD p q).1 x (Flow.ray_mem_hull_of_mem h1 m)
  obtain ⟨u₀, rfl⟩ := β.surjective w₀
  obtain ⟨u₁, rfl⟩ := β.surjective w₁
  change len (β 1) (β u₀) ≤ D at h₀
  change len (β x) (β u₁) ≤ D at h₁
  have h2 := (hA 1 u₀).trans (Nat.mul_le_mul_left A h₀)
  have h3 := (hA x u₁).trans (Nat.mul_le_mul_left A h₁)
  have hcard : len (β u₀) (β u₁) ≤ (s.image β).card := by
    refine len_le_card fun w hw ↦ ?_
    obtain ⟨u, rfl⟩ := β.surjective w
    refine Finset.mem_image_of_mem _ (hs u ?_
      (Flow.mem_hull_of_between hw₀ hw₁ (Flow.mem_hull_ofVertex.mp hw)))
    obtain ⟨v, hv, h⟩ := hR u₀ u₁ (β u) hw
    have h4 := (hA u v).trans (Nat.mul_le_mul_left A h)
    have h5 := Flow.mem_hull_ofVertex.mp hv
    have h6 := len_triangle 1 u₀ v
    have h7 := len_triangle 1 v u
    have h8 := len_triangle u₀ 1 u₁
    have h9 := len_triangle 1 x u₁
    rw [len_comm v] at h7
    rw [len_comm u₀ 1] at h8
    omega
  have h4 := hcard.trans Finset.card_image_le
  have h5 := len_triangle (β 1) (β u₀) (β x)
  have h6 := len_triangle (β u₀) (β u₁) (β x)
  rw [len_comm (β u₁)] at h6
  rw [map_one] at h₀ h5
  omega

namespace Current

/-- On average, a line whose image passes through `1` has at most two vertices at each distance
from `1`. By translating we get a statement about the lines through `1`. -/
private lemma sum_measure_le (μ : Current κ) (β : MulAut (FreeGroup κ)) {r : ℕ}
    {s : Finset (FreeGroup κ)} (hs : ∀ u ∈ s, len 1 u ≤ r) :
    ∑ u ∈ s, μ.toMeasure (Flow.through 1 ∩ Prod.map (Flow.map β.toMonoidHom β.injective)
      (Flow.map β.toMonoidHom β.injective) ⁻¹' Flow.through (β u)) ≤
      (2 * (r + 1) : ℕ) * μ.toMeasure (Prod.map (Flow.map β.toMonoidHom β.injective)
        (Flow.map β.toMonoidHom β.injective) ⁻¹' Flow.through 1) := by
  classical
  set F := Prod.map (Flow.map β.toMonoidHom β.injective) (Flow.map β.toMonoidHom β.injective)
  have hm (v : FreeGroup κ) : MeasurableSet (Flow.through v) :=
    (Flow.isClopen_through v).isOpen.measurableSet
  have hE : MeasurableSet (F ⁻¹' Flow.through 1) :=
    (measurableEmbedding_map β.injective).measurable (hm 1)
  have key (u : FreeGroup κ) : μ.toMeasure (Flow.through 1 ∩ F ⁻¹' Flow.through (β u)) =
      ∫⁻ p in F ⁻¹' Flow.through 1, (Flow.through u⁻¹).indicator 1 p ∂μ.toMeasure := by
    rw [lintegral_indicator_one (hm _), Measure.restrict_apply (hm _), ← μ.map_smul u⁻¹,
      Measure.map_apply (by fun_prop) ((hm _).inter hE), μ.map_smul]
    congr 1
    ext p
    simp [Flow.through, F, Flow.map_smul]
  simp only [key]
  rw [← lintegral_finsetSum _ fun u _ ↦ measurable_one.indicator (hm _), ← setLIntegral_const]
  refine lintegral_mono fun p ↦ ?_
  simp only [Set.indicator_apply, Pi.one_apply, Finset.sum_boole]
  rw [Nat.cast_le, ← Finset.card_image_of_injective _ inv_injective]
  refine card_le_of_mem_hull (p := p.1) (q := p.2) fun v hv ↦ ?_
  obtain ⟨u, hu, rfl⟩ := Finset.mem_image.mp hv
  obtain ⟨hu, hp⟩ := Finset.mem_filter.mp hu
  refine ⟨hp, ?_⟩
  rw [← len_mul_left u, mul_one, mul_inv_cancel, len_comm]
  exact hs u hu

/-- `car:zero-mass`, for an abstract automorphism. A current of lines is zero if it is invariant
under an automorphism that expands by a factor larger than four in one of the two directions. -/
theorem mass_eq_zero_of_comap_eq {μ : Current κ} (hμ : μ.IsLine) {β : MulAut (FreeGroup κ)}
    (hβ : μ.comap β.toMonoidHom β.injective = μ) {l : ℝ} (hl : 4 < l)
    (hexp : ∀ x, l * len 1 x ≤ max (len 1 (β x) : ℝ) (len 1 (β⁻¹ x))) : μ.mass = 0 := by
  classical
  by_contra h0
  have hm (v : FreeGroup κ) : MeasurableSet (Flow.through v) :=
    (Flow.isClopen_through v).isOpen.measurableSet
  let F (γ : MulAut (FreeGroup κ)) :=
    Prod.map (Flow.map γ.toMonoidHom γ.injective) (Flow.map γ.toMonoidHom γ.injective)
  have hF (γ : MulAut (FreeGroup κ)) : Function.LeftInverse (F γ⁻¹) (F γ) := fun p ↦ by
    have h : (γ⁻¹ : MulAut (FreeGroup κ)).toMonoidHom.comp γ.toMonoidHom = .id _ := by ext; simp
    have key (f : Flow κ) : (f.map γ.toMonoidHom γ.injective).map
        (γ⁻¹ : MulAut (FreeGroup κ)).toMonoidHom (γ⁻¹ : MulAut (FreeGroup κ)).injective = f := by
      refine (Flow.map_map (θ := γ.toMonoidHom) γ.injective _ f).trans ?_
      simp only [h, Flow.map_id]
    exact Prod.ext (key _) (key _)
  have hF' : Function.RightInverse (F β⁻¹) (F β) := fun p ↦ by simpa using hF β⁻¹ p
  have himage (s : Set (Flow κ × Flow κ)) : μ.toMeasure (F β '' s) = μ.toMeasure s :=
    (comap_apply β.injective μ s).symm.trans (by rw [hβ])
  have h1 : μ.toMeasure (F β ⁻¹' Flow.through 1) = μ.mass := by
    rw [← himage, Set.image_preimage_eq _ hF'.surjective, mass]
  have h2 : μ.toMeasure (F β⁻¹ ⁻¹' Flow.through 1) = μ.mass := by
    rw [← Set.image_eq_preimage_of_inverse (hF β) hF', himage, mass]
  -- The bound for the points at distance `m`.
  obtain ⟨C, hC⟩ : ∃ C : ℕ, ∀ m : ℕ, l * m ≤ 4 * m + C := by
    obtain ⟨C, hC⟩ := exists_len_map_ray_le β
    obtain ⟨C', hC'⟩ := exists_len_map_ray_le β⁻¹
    refine ⟨3 * C + 3 * C' + 4, fun m ↦ ?_⟩
    let B (r : ℕ) := (finite_setOf_len_le (1 : FreeGroup κ) r).toFinset
    have hB {r u} : u ∈ B r ↔ len 1 u ≤ r := by simp [B]
    let g (γ : MulAut (FreeGroup κ)) (r : ℕ) (p : Flow κ × Flow κ) : ℝ≥0∞ :=
      ∑ u ∈ B r, (F γ ⁻¹' Flow.through (γ u)).indicator 1 p
    have hmF γ v : MeasurableSet (F γ ⁻¹' Flow.through v) :=
      (measurableEmbedding_map γ.injective).measurable (hm v)
    have hg γ r : ∫⁻ p in Flow.through 1, g γ r p ∂μ.toMeasure ≤
        (2 * (r + 1) : ℕ) * μ.toMeasure (F γ ⁻¹' Flow.through 1) := by
      rw [lintegral_finsetSum _ fun u _ ↦ measurable_one.indicator (hmF _ _)]
      refine le_trans (Finset.sum_le_sum fun u _ ↦ ?_) (sum_measure_le μ γ fun u hu ↦ hB.mp hu)
      rw [lintegral_indicator_one (hmF _ _), Measure.restrict_apply (hmF _ _), Set.inter_comm]
    have hcard γ r p : g γ r p = ((B r).filter fun u ↦ F γ p ∈ Flow.through (γ u)).card := by
      simp only [g, Set.indicator_apply, Set.mem_preimage, Pi.one_apply, Finset.sum_boole]
    have hle : ENNReal.ofReal (l * m) * μ.mass ≤
        ∫⁻ p in Flow.through 1, g β (m + C) p + g β⁻¹ (m + C') p + (C + C' : ℕ) ∂μ.toMeasure := by
      rw [mass, ← setLIntegral_const]
      refine setLIntegral_mono_ae' (hm 1) (hμ.mono fun p hp hp1 ↦ ?_)
      have h3 := hC p.1 p.2 m ((B (m + C)).filter fun u ↦ F β p ∈ Flow.through (β u)) hp1
        fun u hu hu' ↦ Finset.mem_filter.mpr ⟨hB.mpr hu, hu'⟩
      have h4 := hC' p.1 p.2 m ((B (m + C')).filter fun u ↦ F β⁻¹ p ∈ Flow.through (β⁻¹ u)) hp1
        fun u hu hu' ↦ Finset.mem_filter.mpr ⟨hB.mpr hu, hu'⟩
      have h5 := hexp (Flow.ray p.2 1 m)
      rw [hp.2.1.len_ray] at h5
      rw [hcard, hcard, ← Nat.cast_add, ← Nat.cast_add]
      refine ENNReal.ofReal_le_of_le_toReal (h5.trans ?_)
      rw [ENNReal.toReal_natCast, max_le_iff]
      constructor <;> norm_cast <;> omega
    have hmg γ r : Measurable (g γ r) :=
      Finset.measurable_sum _ fun u _ ↦ measurable_one.indicator (hmF _ _)
    rw [lintegral_add_right _ measurable_const, lintegral_add_right _ (hmg _ _),
      setLIntegral_const] at hle
    replace hle := hle.trans (add_le_add_left (add_le_add (hg _ _) (hg _ _)) _)
    rw [h1, h2, ← mass, ← add_mul, ← add_mul,
      ENNReal.mul_le_mul_iff_left h0 μ.mass_lt_top.ne, ← Nat.cast_add, ← Nat.cast_add,
      ENNReal.ofReal_le_natCast] at hle
    refine hle.trans (le_of_eq ?_)
    push_cast
    ring
  obtain ⟨m, hm⟩ := exists_nat_gt (C / (l - 4))
  rw [div_lt_iff₀ (by linarith)] at hm
  linarith [hC m]

end Current

end Gersten
