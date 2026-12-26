module

public import Gersten.Current.Map

/-!
# Restriction of a current to a subgroup

A current on a free group restricts to a current on a finitely generated subgroup: keep the lines
with both ends in the limit set of the subgroup.
-/

@[expose] public section

open MeasureTheory Filter Topology
open scoped ENNReal NNReal

namespace Gersten

variable {ι κ : Type*} [Finite ι] [DecidableEq ι] [Finite κ] [DecidableEq κ]

namespace Flow

/-- The boundary map of `θ` on pairs of flows. -/
private lemma isClosedEmbedding_map {θ : FreeGroup κ →* FreeGroup ι} (hθ : Function.Injective θ) :
    Topology.IsClosedEmbedding (Prod.map (map θ hθ) (map θ hθ)) :=
  ((continuous_map hθ).prodMap (continuous_map hθ)).isClosedEmbedding
    ((map_injective hθ).prodMap (map_injective hθ))

variable {ξ η : Flow ι} {r v : FreeGroup ι}

omit [Finite ι] in
/-- A nontrivial element or its inverse shifts a ray towards an end that it fixes. -/
private lemma IsRational.exists_shift (hξ : ξ.IsRational) : ∃ (g r : FreeGroup ι) (d : ℕ), 0 < d ∧
    g • ξ = ξ ∧ ∀ j k : ℕ, g ^ j * ray ξ r k = ray ξ r (d * j + k) := by
  obtain ⟨hξ, g, hg, h⟩ := hξ
  have key (g r : FreeGroup ι) (d : ℕ) (hd : 0 < d) (h : g • ξ = ξ)
      (hs : g * r = ray ξ r d) : ∃ (g r : FreeGroup ι) (d : ℕ), 0 < d ∧
      g • ξ = ξ ∧ ∀ j k : ℕ, g ^ j * ray ξ r k = ray ξ r (d * j + k) := by
    refine ⟨g, r, d, hd, h, fun j ↦ ?_⟩
    induction j with
    | zero => simp
    | succ j ih =>
      intro k
      rw [pow_succ, mul_assoc, ← smul_ray, h, hs, ← ray_add, ih]
      congr 1
      ring
  obtain ⟨m, n, hmn⟩ := hξ.exists_ray_eq 1 g
  have hmn : ray ξ 1 m = g * ray ξ 1 n := by
    rw [← smul_ray, h, mul_one]
    exact hmn 0
  rcases lt_trichotomy n m with hlt | rfl | hlt
  · obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_lt hlt
    exact key g (ray ξ 1 n) (d + 1) d.succ_pos h (by rw [← hmn, ← ray_add, add_assoc])
  · exact absurd (by simpa using hmn) hg
  · obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_lt hlt
    exact key g⁻¹ (ray ξ 1 m) (d + 1) d.succ_pos (inv_smul_eq_iff.mpr h.symm)
      (by rw [← ray_add, ← add_assoc, hmn, inv_mul_cancel_left])

/-- If `g` shifts a ray towards `ξ` and a geodesic from `ξ` passes through `g ^ (-j) * r` for all
`j ≥ 0`, then the other end of the geodesic is the limit of these vertices. -/
private lemma tendsto_of_forall_mem_hull (hξ : ξ.IsEnd) {g : FreeGroup ι} {d : ℕ} (hd : 0 < d)
    (hs : ∀ j k : ℕ, g ^ j * ray ξ r k = ray ξ r (d * j + k))
    (h : ∀ j : ℕ, (g ^ j)⁻¹ * r ∈ hull ξ η) :
    Tendsto (fun j : ℕ ↦ ofVertex ((g ^ j)⁻¹ * r)) atTop (𝓝 η) := by
  have hinj : Function.Injective fun j : ℕ ↦ (g ^ j)⁻¹ * r := fun i j hij ↦ by
    have hij : g ^ i = g ^ j := inv_injective (mul_right_cancel hij)
    have := hs i 0
    rw [hij, hs j 0] at this
    exact Nat.eq_of_mul_eq_mul_left hd (hξ.ray_injective r this).symm
  have hray (j : ℕ) (hj : 0 < j) : ray η r (len r ((g ^ j)⁻¹ * r)) = (g ^ j)⁻¹ * r := by
    refine ray_len_of_mem_hull ((hull_subset_union ξ η (ofVertex r) (h j)).resolve_left fun hc ↦ ?_)
    rw [hull_comm] at hc
    have h1 := hs j (len r ((g ^ j)⁻¹ * r))
    rw [ray_len_of_mem_hull hc, mul_inv_cancel_left] at h1
    have := hξ.ray_injective r (a₁ := 0) h1
    have := Nat.mul_pos hd hj
    omega
  have ht : Tendsto (fun j : ℕ ↦ len r ((g ^ j)⁻¹ * r)) atTop atTop := by
    refine tendsto_atTop.mpr fun n ↦ ?_
    have := (finite_setOf_len_le r n).preimage hinj.injOn
    filter_upwards [Nat.cofinite_eq_atTop ▸ this.eventually_cofinite_notMem] with j hj
    exact (not_le.mp hj).le
  exact ((tendsto_ray η r).comp ht).congr' ((eventually_gt_atTop 0).mono fun j hj ↦
    congrArg ofVertex (hray j hj))

end Flow

namespace Current

omit [Finite κ] [DecidableEq κ] in
private lemma ext_toMeasure {μ ν : Current κ} (h : μ.toMeasure = ν.toMeasure) : μ = ν := by
  cases μ; cases ν; congr

/-- The restriction of `μ` to the subgroup parametrized by `θ`. -/
noncomputable def comap (θ : FreeGroup κ →* FreeGroup ι) (hθ : Function.Injective θ)
    (μ : Current ι) : Current κ where
  toMeasure := μ.toMeasure.comap (Prod.map (Flow.map θ hθ) (Flow.map θ hθ))
  ae_mem_through := by
    have he := (Flow.isClosedEmbedding_map hθ).measurableEmbedding
    obtain ⟨D, hD⟩ := exists_hull_map_near hθ
    rw [ae_iff, he.comap_apply]
    refine measure_mono_null ?_ (ae_iff.mp μ.ae_mem_through)
    rintro _ ⟨p, hp, rfl⟩ ⟨w, hw⟩
    obtain ⟨v, hv, -⟩ := (hD p.1 p.2).2 w hw
    exact hp ⟨v, hv⟩
  map_smul g := by
    have he := (Flow.isClosedEmbedding_map hθ).measurableEmbedding
    ext s hs
    rw [Measure.map_apply (by fun_prop) hs, he.comap_apply, he.comap_apply]
    conv_rhs => rw [← μ.map_smul (θ g),
      Measure.map_apply (by fun_prop) (he.measurableSet_image.mpr hs)]
    congr 1
    refine Set.Subset.antisymm ?_ ?_
    · rintro _ ⟨p, hp, rfl⟩
      exact ⟨g • p, hp, by simp [Prod.ext_iff, Flow.map_smul]⟩
    · rintro p ⟨q, hq, h⟩
      refine ⟨g⁻¹ • q, by simpa using hq, ?_⟩
      rw [← inv_smul_eq_iff.mpr h]
      simp [Prod.ext_iff, Flow.map_smul]
  map_swap := by
    have he := (Flow.isClosedEmbedding_map hθ).measurableEmbedding
    ext s hs
    rw [Measure.map_apply measurable_swap hs, he.comap_apply, he.comap_apply]
    conv_rhs => rw [← μ.map_swap, Measure.map_apply measurable_swap (he.measurableSet_image.mpr hs)]
    congr 1
    ext ⟨p, q⟩
    simp only [Set.mem_image, Set.mem_preimage, Prod.exists, Prod.map, Prod.swap_prod_mk,
      Prod.mk.injEq]
    exact ⟨fun ⟨a, b, h, h1, h2⟩ ↦ ⟨b, a, h, h2, h1⟩, fun ⟨a, b, h, h1, h2⟩ ↦ ⟨b, a, h, h2, h1⟩⟩
  through_one_lt_top := by
    obtain ⟨D, hD⟩ := exists_hull_map_near hθ
    have hfin := finite_setOf_len_le (1 : FreeGroup ι) D
    rw [(Flow.isClosedEmbedding_map hθ).measurableEmbedding.comap_apply]
    refine (measure_mono (t := ⋃ w ∈ {w | len 1 w ≤ D}, Flow.through w) ?_).trans_lt
      (measure_biUnion_lt_top hfin fun w _ ↦ (μ.measure_through w).trans_lt μ.mass_lt_top)
    rintro _ ⟨p, hp, rfl⟩
    obtain ⟨w, hw, h⟩ := (hD p.1 p.2).1 1 hp
    exact Set.mem_biUnion (by rwa [map_one] at h) hw

variable {θ : FreeGroup κ →* FreeGroup ι} (hθ : Function.Injective θ)

/-- The boundary map of `θ` on pairs is a measurable embedding, so images can be measured. -/
lemma measurableEmbedding_map :
    MeasurableEmbedding (Prod.map (Flow.map θ hθ) (Flow.map θ hθ)) :=
  (Flow.isClosedEmbedding_map hθ).measurableEmbedding

lemma comap_apply (μ : Current ι) (s : Set (Flow κ × Flow κ)) :
    (μ.comap θ hθ).toMeasure s = μ.toMeasure (Prod.map (Flow.map θ hθ) (Flow.map θ hθ) '' s) :=
  (measurableEmbedding_map hθ).comap_apply _ s

lemma IsLine.comap {μ : Current ι} (hμ : μ.IsLine) : (μ.comap θ hθ).IsLine := by
  rw [IsLine, ae_iff, comap_apply]
  refine measure_mono_null ?_ (ae_iff.mp hμ)
  rintro _ ⟨p, hp, rfl⟩ h
  exact hp ⟨(Flow.isEnd_map hθ).mp h.1, (Flow.isEnd_map hθ).mp h.2.1, fun h' ↦ h.2.2 (by simp [h'])⟩

lemma comap_comap {τ : Type*} [Finite τ] [DecidableEq τ] {ψ : FreeGroup τ →* FreeGroup κ}
    (hψ : Function.Injective ψ) (μ : Current ι) :
    (μ.comap θ hθ).comap ψ hψ = μ.comap (θ.comp ψ) (hθ.comp hψ) := by
  refine ext_toMeasure (Measure.ext fun s _ ↦ ?_)
  rw [comap_apply, comap_apply, comap_apply, ← Set.image_comp]
  congr 2 with p : 1
  simp [Prod.ext_iff, Flow.map_map]

omit [Finite κ] [DecidableEq κ] in
private lemma comap_eq_map {θ θ' : FreeGroup ι →* FreeGroup ι} (hθ : Function.Injective θ)
    (hθ' : Function.Injective θ') (h : θ.comp θ' = .id _) (h' : θ'.comp θ = .id _)
    (μ : Current ι) : μ.comap θ hθ = μ.map θ' hθ' := by
  refine ext_toMeasure (Measure.ext fun s hs ↦ ?_)
  have hP := (measurableEmbedding_map hθ').measurable
  have hsurj : Function.Surjective θ' := fun x ↦ ⟨θ x, DFunLike.congr_fun h' x⟩
  have hsub : Subsingleton (FreeGroup ι ⧸ θ'.range) :=
    QuotientGroup.subsingleton_iff.mpr (MonoidHom.range_eq_top.mpr hsurj)
  obtain ⟨x, hx⟩ := hsurj ((1 : FreeGroup ι) : FreeGroup ι ⧸ θ'.range).out
  rw [comap_apply, map, Measure.sum_apply _ hs,
    tsum_eq_single ((1 : FreeGroup ι) : FreeGroup ι ⧸ θ'.range) fun c hc ↦
      (hc (Subsingleton.elim _ _)).elim,
    Measure.map_apply (by fun_prop) hs, Set.image_eq_preimage_of_inverse
      (g := Prod.map (Flow.map θ' hθ') (Flow.map θ' hθ'))
      (fun p ↦ by simp [Prod.ext_iff, Flow.map_map, h', Flow.map_id])
      fun p ↦ by simp [Prod.ext_iff, Flow.map_map, h, Flow.map_id]]
  conv_lhs => rw [← μ.map_smul x, Measure.map_apply (by fun_prop) (hP hs)]
  congr 1 with p
  simp [Flow.map_smul, Prod.map, ← hx]

/-- For an automorphism, restriction is induction along the inverse. -/
lemma comap_mulEquiv (β : FreeGroup ι ≃* FreeGroup ι) (μ : Current ι) :
    μ.comap β.toMonoidHom β.injective = μ.map β.symm.toMonoidHom β.symm.injective :=
  comap_eq_map _ _ (by ext; simp) (by ext; simp) μ

/-- Almost no line starts at a given rational end. -/
private lemma measure_fst_eq_zero {μ : Current ι} (h : ∀ p, μ.toMeasure {p} = 0) {ξ : Flow ι}
    (hξ : ξ.IsRational) : μ.toMeasure {p | p.1 = ξ ∧ p.2 ≠ ξ} = 0 := by
  obtain ⟨g, r, d, hd, hg, hs⟩ := hξ.exists_shift
  have hξ := hξ.1
  let A (v : FreeGroup ι) : Set (Flow ι × Flow ι) := {p | p.1 = ξ} ∩ Flow.through v
  have hA v : MeasurableSet (A v) :=
    (isClosed_eq continuous_fst continuous_const).measurableSet.inter
      (Flow.isClopen_through v).isOpen.measurableSet
  have hsmul {e : FreeGroup ι} (he : e • ξ = ξ) (v : FreeGroup ι) :
      (e • ·) ⁻¹' A (e * v) = A v := by
    rw [Set.preimage_inter, Flow.smul_through]
    congr 1
    ext p
    simp [← eq_inv_smul_iff, inv_smul_eq_iff.mpr he.symm]
  have hA' {e : FreeGroup ι} (he : e • ξ = ξ) {s : Set (Flow ι × Flow ι)} (hs : MeasurableSet s) :
      μ.toMeasure ((e • ·) ⁻¹' s) = μ.toMeasure s := by
    rw [← Measure.map_apply (by fun_prop) hs, μ.map_smul]
  -- The lines through `g * r` that do not pass through `r` have measure zero.
  have h0 : μ.toMeasure (A (g * r) \ A r) = 0 := by
    have hsub : A r ⊆ A (g * r) := by
      rintro ⟨_, η⟩ ⟨rfl, hp⟩
      refine ⟨rfl, ?_⟩
      have := hs 1 0
      rw [pow_one, Flow.ray_zero] at this
      exact this ▸ (Flow.hull_comm _ _).subset
        (Flow.ray_mem_hull_of_mem ((Flow.hull_comm _ _).subset hp) _)
    have hfin : μ.toMeasure (A r) ≠ ∞ := ((measure_mono Set.inter_subset_right).trans_lt
      ((μ.measure_through r).trans_lt μ.mass_lt_top)).ne
    rw [measure_sdiff hsub (hA r).nullMeasurableSet hfin, ← hA' hg (hA (g * r)), hsmul hg,
      tsub_self]
  have hj (j : ℤ) : μ.toMeasure (A (g ^ j * (g * r)) \ A (g ^ j * r)) = 0 := by
    have he : g ^ j • ξ = ξ :=
      MulAction.mem_stabilizer_iff.mp (zpow_mem (MulAction.mem_stabilizer_iff.mpr hg) j)
    rw [← hA' he ((hA _).diff (hA _)), Set.preimage_sdiff, hsmul he, hsmul he, h0]
  -- The other lines pass through all translates of `r`, so there is at most one of them.
  let S : Set (Flow ι × Flow ι) :=
    {p | (p.1 = ξ ∧ p.2 ≠ ξ) ∧ ∀ j : ℤ, p ∉ A (g ^ j * (g * r)) \ A (g ^ j * r)}
  have hS {p} (hp : p ∈ S) :
      Tendsto (fun j : ℕ ↦ Flow.ofVertex ((g ^ j)⁻¹ * r)) atTop (𝓝 p.2) := by
    obtain ⟨p, η⟩ := p
    obtain ⟨⟨rfl, hne⟩, hp⟩ := hp
    obtain ⟨v, hv⟩ : ∃ v, p v ≠ η v := by
      by_contra! hc
      exact hne (Flow.ext' hc).symm
    obtain ⟨a, b, hab⟩ := hξ.exists_ray_eq v r
    have hb : g ^ (b : ℤ) * r ∈ Flow.hull p η := by
      have h1 := hs b 0
      have h2 := hab (d * b - b)
      rw [Nat.add_sub_cancel' (Nat.le_mul_of_pos_left b hd)] at h2
      rw [Flow.ray_zero, add_zero, ← h2] at h1
      rw [zpow_natCast, h1]
      exact (Flow.hull_comm _ _).subset (Flow.ray_mem_hull_of_mem ((Flow.hull_comm _ _).subset (.inr hv)) _)
    have key (k : ℕ) : g ^ (b - k : ℤ) * r ∈ Flow.hull p η := by
      induction k with
      | zero => simpa using hb
      | succ k ih =>
        by_contra hc
        refine hp (b - (k + 1 : ℕ)) ⟨⟨rfl, ?_⟩, fun h ↦ hc h.2⟩
        rwa [← mul_assoc, ← zpow_add_one,
          show (b - (k + 1 : ℕ) + 1 : ℤ) = b - k by push_cast; ring]
    exact Flow.tendsto_of_forall_mem_hull hξ hd hs fun j ↦ by
      simpa using key (b + j)
  have hS0 : μ.toMeasure S = 0 := by
    rcases S.eq_empty_or_nonempty with h' | ⟨p, hp⟩
    · rw [h', measure_empty]
    · exact measure_mono_null (fun q hq ↦ Prod.ext (hq.1.1.trans hp.1.1.symm)
        (tendsto_nhds_unique (hS hq) (hS hp))) (h p)
  refine measure_mono_null (fun p hp ↦ ?_) (measure_union_null hS0 (measure_iUnion_null hj))
  by_cases hc : ∃ j : ℤ, p ∈ A (g ^ j * (g * r)) \ A (g ^ j * r)
  · exact .inr (Set.mem_iUnion.mpr hc)
  · exact .inl ⟨hp, not_exists.mp hc⟩

/-- `stat:irrational`. For a current without atoms, almost no line has a rational end. -/
theorem ae_not_isRational {μ : Current ι} (hμ : μ.IsLine) (h : ∀ p, μ.toMeasure {p} = 0) :
    ∀ᵐ p ∂μ.toMeasure, ¬p.1.IsRational ∧ ¬p.2.IsRational := by
  have h1 : ∀ᵐ p ∂μ.toMeasure, p.2 ≠ p.1 → ¬p.1.IsRational := by
    rw [ae_iff]
    refine measure_mono_null (fun p hp ↦ ?_) ((measure_biUnion_null_iff
      (Flow.countable_setOf_isRational (ι := ι))).mpr fun ξ hξ ↦ measure_fst_eq_zero h hξ)
    simp only [Set.mem_ofPred_eq, Classical.not_imp, not_not] at hp
    exact Set.mem_biUnion hp.2 ⟨rfl, hp.1⟩
  have h2 : ∀ᵐ p ∂μ.toMeasure, p.1 ≠ p.2 → ¬p.2.IsRational := by
    rw [← μ.map_swap] at h1
    exact ae_of_ae_map measurable_swap.aemeasurable h1
  filter_upwards [hμ, h1, h2] with p hp h1 h2
  exact ⟨h1 hp.2.2.symm, h2 hp.2.2⟩

end Current

end Gersten
