module

public import Gersten.Combination
public import Gersten.External.Quasiconvex.Ladder
public import Gersten.External.Quasiconvex.Project
import Gersten.Hyperbolic

/-!
# Word distances of hyperbolic groups

We translate between quasiconvex subgroups in the sense of PaperLib and integer-valued word
distances. Elements of infinite order generate undistorted subgroups.
-/

public section

open scoped Pointwise

namespace Gersten

variable {G H : Type*} [Group G] [Group H] {S : Set G}

/-- `d` is a hyperbolic distance on `G` that is invariant under left multiplication and has finite
balls. -/
structure IsGroupDist (d : G → G → ℕ) (δ : ℕ) : Prop where
  hyp : IsHypDist d δ
  mul_left g x y : d (g * x) (g * y) = d x y
  finite r : {x | d 1 x ≤ r}.Finite

theorem exists_isGroupDist (hG : IsHyperbolic G) (hS : Group.IsFiniteSymmGenSet S) :
    ∃ δ, IsGroupDist (Group.cayleyWordDist S) δ := by
  let _ : MetricSpace G := hS.wordMetricSpace
  have : Metric.IsGromovHyperbolic G := (isHyperbolic_iff.mp hG).isGromovHyperbolic hS
  obtain ⟨δ, hδ⟩ := Metric.IsGromovHyperbolic.exists_isGromovHyperbolicWith (X := G)
  refine ⟨⌈δ⌉₊, ⟨hS.cayleyWordDist_eq_zero_iff, hS.cayleyWordDist_comm, hS.cayleyWordDist_triangle,
    fun x y k hk ↦ ?_, fun x y z w ↦ ?_⟩, Group.cayleyWordDist_mul_left S, fun r ↦ ?_⟩
  · obtain ⟨p, hp⟩ := hS.connected_mulCayley.exists_walk_length_eq_dist x y
    have hp' : p.IsGeodesic := hp
    rw [hS.dist_mulCayley_eq_cayleyWordDist] at hp
    refine ⟨p.getVert k, ?_, ?_⟩
    · have := hp'.dist_getVert (Nat.zero_le k) (by omega)
      rwa [SimpleGraph.Walk.getVert_zero, hS.dist_mulCayley_eq_cayleyWordDist] at this
    · have := hp'.dist_getVert (i := k) (j := p.length) (by omega) le_rfl
      rwa [SimpleGraph.Walk.getVert_length, hS.dist_mulCayley_eq_cayleyWordDist, hp] at this
  · have h₁ : (Group.cayleyWordDist S x y : ℝ) + Group.cayleyWordDist S z w - 2 * δ ≤
        max (Group.cayleyWordDist S x z + Group.cayleyWordDist S y w : ℝ)
          (Group.cayleyWordDist S x w + Group.cayleyWordDist S y z) :=
      sub_le_iff_le_add.mpr (hδ.dist_add_dist_le x y z w)
    have h₂ := Nat.le_ceil δ
    have h₃ : (Group.cayleyWordDist S x y : ℝ) + Group.cayleyWordDist S z w ≤
        max (Group.cayleyWordDist S x z + Group.cayleyWordDist S y w : ℝ)
          (Group.cayleyWordDist S x w + Group.cayleyWordDist S y z) + 2 * ⌈δ⌉₊ := by linarith
    exact_mod_cast h₃
  · refine (hS.finite_closedBall_wordMetricSpace 1 r).subset fun x hx ↦ ?_
    change (Group.cayleyWordDist S x 1 : ℝ) ≤ r
    rw [hS.cayleyWordDist_comm]
    exact_mod_cast hx

/-- Cosets of a quasiconvex subgroup are quasiconvex sets. -/
theorem exists_isQuasiconvexSet (hG : IsHyperbolic G) (hS : Group.IsFiniteSymmGenSet S)
    {P : Subgroup G} (hP : P.IsWordQuasiconvex) :
    ∃ σ, ∀ g, IsQuasiconvexSet (Group.cayleyWordDist S) σ {x | g⁻¹ * x ∈ P} := by
  obtain ⟨σ, -, hσ⟩ :=
    (Subgroup.IsWordQuasiconvex.iff_of_isFiniteSymmGenSet (isHyperbolic_iff.mp hG) hS).mp hP
  refine ⟨⌊σ⌋₊, fun g x hx y hy z hz ↦ ?_⟩
  obtain ⟨p, hp⟩ := hS.connected_mulCayley.exists_walk_length_eq_dist (g⁻¹ * x) (g⁻¹ * z)
  obtain ⟨q, hq⟩ := hS.connected_mulCayley.exists_walk_length_eq_dist (g⁻¹ * z) (g⁻¹ * y)
  rw [hS.dist_mulCayley_eq_cayleyWordDist, Group.cayleyWordDist_mul_left] at hp hq
  obtain ⟨w, hw, hw'⟩ := hσ hx hy (p.append q) (by
    rw [SimpleGraph.Walk.isGeodesic_iff, SimpleGraph.Walk.length_append, hp, hq, hz,
      hS.dist_mulCayley_eq_cayleyWordDist, Group.cayleyWordDist_mul_left]) (g⁻¹ * z) (by simp)
  refine ⟨g * w, by simpa using hw, ?_⟩
  rw [← Group.cayleyWordDist_mul_left S g⁻¹, inv_mul_cancel_left]
  exact Nat.le_floor hw'

/-- An element of `S ^ n` is a product of `n` elements of `S`. -/
lemma exists_list {S : Set G} (n : ℕ) {x : G} (hx : x ∈ S ^ n) :
    ∃ l : List G, l.prod = x ∧ (∀ q ∈ l, q ∈ S) ∧ l.length = n := by
  induction n generalizing x with
  | zero => exact ⟨[], by simpa [eq_comm] using hx, by simp, rfl⟩
  | succ n ih =>
    rw [pow_succ'] at hx
    obtain ⟨y, hy, z, hz, rfl⟩ := Set.mem_mul.mp hx
    obtain ⟨l, rfl, hl, rfl⟩ := ih hz
    exact ⟨y :: l, by simp, by simpa using ⟨hy, hl⟩, rfl⟩

/-- Homomorphisms are Lipschitz. -/
lemma exists_dist_le {S : Set G} {S' : Set H} (hS : Group.IsFiniteSymmGenSet S)
    (hS' : Group.IsFiniteSymmGenSet S') (f : H →* G) :
    ∃ C : ℕ, ∀ x, Group.cayleyWordDist S 1 (f x) ≤ C * Group.cayleyWordDist S' 1 x := by
  obtain ⟨B, hB⟩ := (hS'.1.image fun x ↦ Group.cayleyWordDist S 1 (f x)).bddAbove
  refine ⟨B, fun x ↦ ?_⟩
  obtain ⟨l, rfl, hl, hlen⟩ := exists_list (S := S') _ (x := x) (by
    rw [← Group.cayleyBall_def]; exact hS'.mem_cayleyBall_cayleyWordLength x)
  rw [Group.cayleyWordDist_one_left (S := S'), ← hlen]
  clear hlen
  induction l with
  | nil => simp
  | cons q l ih =>
    have e₁ := hS.cayleyWordDist_triangle 1 (f q) (f q * f l.prod)
    have e₂ := Group.cayleyWordDist_mul_left S (f q) 1 (f l.prod)
    rw [mul_one] at e₂
    have e₃ : Group.cayleyWordDist S 1 (f q) ≤ B := hB ⟨q, hl q (by simp), rfl⟩
    have e₄ := ih fun q hq ↦ hl q (by simp [hq])
    rw [List.prod_cons, map_mul, List.length_cons, mul_add]
    omega

/-- A subgroup whose elements are products of boundedly many elements of a finite set, compared with
their length, is quasiconvex. -/
theorem isWordQuasiconvex_of_list (hG : IsHyperbolic G) (hS : Group.IsFiniteSymmGenSet S)
    {M : Subgroup G} {Q : Set G} (hQ : Q.Finite) {C : ℕ} (h : ∀ m ∈ M, ∃ l : List G, l.prod = m ∧
      (∀ q ∈ l, q ∈ Q ∧ q ∈ M) ∧ l.length ≤ C * Group.cayleyWordDist S 1 m + C) :
    M.IsWordQuasiconvex := by
  let T : Set M := {x | (x : G) ∈ Q ∪ Q⁻¹ ∪ {1}}
  have hTball (l : List G) (hl : ∀ q ∈ l, q ∈ Q ∧ q ∈ M) (m : M) (hm : l.prod = m) :
      m ∈ T ^ l.length := by
    induction l generalizing m with
    | nil =>
      obtain rfl : m = 1 := Subtype.ext (by simpa using hm.symm)
      simp
    | cons q l ih =>
      have hq := hl q (by simp)
      rw [List.length_cons, pow_succ']
      refine Set.mem_mul.mpr ⟨⟨q, hq.2⟩, .inl (.inl hq.1), ⟨q, hq.2⟩⁻¹ * m,
        ih (fun q hq ↦ hl q (by simp [hq])) _ ?_, by simp⟩
      simp [← hm]
  have hT : Group.IsFiniteSymmGenSet T := by
    refine ⟨((hQ.union hQ.inv).union (Set.finite_singleton 1)).preimage
      Subtype.val_injective.injOn, .inr rfl, ?_, ?_⟩
    · ext x
      simp only [T, Set.mem_inv, Set.mem_ofPred_eq, Set.mem_union, Set.mem_singleton_iff,
        InvMemClass.coe_inv, inv_inv, inv_eq_one]
      tauto
    · refine top_le_iff.mp fun m _ ↦ ?_
      obtain ⟨l, hl, hl', -⟩ := h m m.2
      have h₁ (n : ℕ) (x) (hx : x ∈ T ^ n) : x ∈ Subgroup.closure T := by
        induction n generalizing x with
        | zero =>
          obtain rfl : x = 1 := by simpa using hx
          exact one_mem _
        | succ n ih =>
          rw [pow_succ] at hx
          obtain ⟨y, hy, z, hz, rfl⟩ := Set.mem_mul.mp hx
          exact mul_mem (ih y hy) (Subgroup.subset_closure hz)
      exact h₁ _ m (hTball l hl' m hl)
  have h₁ (m : M) : Group.cayleyWordDist T 1 m ≤ C * Group.cayleyWordDist S 1 m + C := by
    obtain ⟨l, hl, hl', hlen⟩ := h m m.2
    refine le_trans ?_ hlen
    rw [Group.cayleyWordDist_one_left]
    exact Group.cayleyWordLength_le_of_mem (by
      rw [Group.cayleyBall_def]; exact hTball l hl' m hl)
  obtain ⟨B, h₂⟩ := exists_dist_le hS hT M.subtype
  obtain ⟨σ, hσ⟩ := Subgroup.isWordQuasiconvexWith_of_isQuasiIsometricEmbedding hS
    (isHyperbolic_iff.mp hG) hT (L := B + C + 1) (C := C) ⟨by
      have : (0 : ℝ) ≤ B := Nat.cast_nonneg _
      have : (0 : ℝ) ≤ C := Nat.cast_nonneg _
      linarith, Nat.cast_nonneg _, fun x y ↦ by
      have e₁ := h₁ (x⁻¹ * y)
      have e₂ := h₂ (x⁻¹ * y)
      rw [Subgroup.coe_subtype] at e₂
      rw [← Group.cayleyWordDist_mul_left T x, mul_one, mul_inv_cancel_left] at e₁ e₂
      rw [← Group.cayleyWordDist_mul_left S (x : G), mul_one, Subgroup.coe_mul, Subgroup.coe_inv,
        mul_inv_cancel_left] at e₁ e₂
      change (B + C + 1 : ℝ)⁻¹ * (Group.cayleyWordDist T x y : ℝ) - C ≤
        (Group.cayleyWordDist S (x : G) y : ℝ) ∧ (Group.cayleyWordDist S (x : G) y : ℝ) ≤
          (B + C + 1 : ℝ) * (Group.cayleyWordDist T x y : ℝ) + C
      generalize Group.cayleyWordDist T x y = a at *
      generalize Group.cayleyWordDist S (x : G) y = b at *
      have e₁ : (a : ℝ) ≤ C * b + C := by exact_mod_cast e₁
      have e₂ : (b : ℝ) ≤ B * a := by exact_mod_cast e₂
      have ha : (0 : ℝ) ≤ a := Nat.cast_nonneg _
      have hb : (0 : ℝ) ≤ b := Nat.cast_nonneg _
      have hB : (0 : ℝ) ≤ B := Nat.cast_nonneg _
      have hC : (0 : ℝ) ≤ C := Nat.cast_nonneg _
      refine ⟨?_, by nlinarith⟩
      rw [sub_le_iff_le_add, inv_mul_le_iff₀ (by positivity)]
      nlinarith [mul_nonneg hB hb, mul_nonneg hB hC, mul_nonneg hC hC]⟩
  exact ⟨S, hS, σ, hσ⟩

/-- Elements of a hyperbolic group generate undistorted subgroups. -/
theorem exists_isUndistorted (hG : IsHyperbolic G) (hS : Group.IsFiniteSymmGenSet S) (c : G) :
    ∃ κ, IsUndistorted (Group.cayleyWordDist S) κ c := by
  classical
  by_cases hc : IsOfFinOrder c
  · refine ⟨orderOf c, fun y g hg ↦ ?_⟩
    obtain rfl | h₁ := eq_or_ne g 1
    · exact ⟨0, by simp, by simp⟩
    obtain ⟨n, hn, rfl⟩ := Finset.mem_image.mp (hc.mem_zpowers_iff_mem_range_orderOf.mp hg)
    refine ⟨n, by simp, ?_⟩
    have h₂ : Group.cayleyWordDist S y (c ^ n * y) ≠ 0 := by
      rw [Ne, hS.cayleyWordDist_eq_zero_iff]
      simpa using h₁
    rw [Int.natAbs_natCast]
    exact (Finset.mem_range.mp hn).le.trans (Nat.le_mul_of_pos_right _ (Nat.pos_of_ne_zero h₂))
  let _ : Fact (SimpleGraph.mulCayley S).Connected := ⟨hS.connected_mulCayley⟩
  have : Metric.IsGromovHyperbolic (SimpleGraph.mulCayley S).toUnitMetricGraph.Point :=
    (TauCeti.isWordHyperbolicGroup_iff_toUnitMetricGraph_mulCayley hS).mp (isHyperbolic_iff.mp hG)
  have : Finite S := hS.finite.to_subtype
  let P : Group.Generators G S := ⟨Subtype.val, by simpa using hS.closure_eq_top⟩
  have hP : Set.range P.val = S := Subtype.range_coe
  have : MulAction.IsAcylindrical G (SimpleGraph.mulCayley S).toUnitMetricGraph.Point := by
    have h : ∀ T : Set G, Set.range P.val = T → ∀ _ : Fact (SimpleGraph.mulCayley T).Connected,
        MulAction.IsAcylindrical G (SimpleGraph.mulCayley T).toUnitMetricGraph.Point := by
      rintro _ rfl _
      exact P.isAcylindrical_mulCayley_of_finite
    exact h S hP inferInstance
  let X := (SimpleGraph.mulCayley S).toUnitMetricGraph.Point
  have hdist (y : G) (n : ℤ) : dist (.vertex y : X) (c ^ n • (.vertex y : X)) =
      Group.cayleyWordDist S y (c ^ n * y) := by
    rw [SimpleGraph.smul_mulCayley_vertex, SimpleGraph.dist_toUnitMetricGraph_vertex_vertex,
      hS.dist_mulCayley_eq_cayleyWordDist]
  have hlox : MulAction.IsLoxodromic X c := by
    refine (MulAction.IsAcylindrical.isBounded_orbit_or_isLoxodromic (G := G)
      (.vertex 1 : X) c).resolve_left fun hb ↦ ?_
    obtain ⟨R, hR⟩ := (Metric.isBounded_iff_subset_closedBall (.vertex 1 : X)).mp hb
    refine Set.infinite_range_of_injective (injective_pow_iff_not_isOfFinOrder.mpr hc)
      ((hS.finite_closedBall_wordMetricSpace 1 R).subset ?_)
    rintro _ ⟨n, rfl⟩
    have h : dist ((c ^ (n : ℤ)) • (.vertex 1 : X)) (.vertex 1) ≤ R :=
      hR ⟨⟨c ^ (n : ℤ), Subgroup.zpow_mem_zpowers c n⟩, rfl⟩
    rw [dist_comm, hdist, hS.cayleyWordDist_comm, mul_one, zpow_natCast] at h
    exact h
  obtain ⟨τ, hτ⟩ : ∃ τ, τ = MulAction.stableTranslationLength (.vertex 1 : X) c := ⟨_, rfl⟩
  have hτ₀ : 0 < τ := hτ ▸ hlox.stableTranslationLength_pos _
  refine ⟨⌈τ⁻¹⌉₊, fun y g ⟨n, hn⟩ ↦ ⟨n, hn.symm, ?_⟩⟩
  have h₁ := MulAction.mul_stableTranslationLength_le_dist_zpow (.vertex y : X) c n
  rw [MulAction.stableTranslationLength_indep_basepoint _ (.vertex 1 : X), ← hτ, hdist] at h₁
  dsimp only at hn
  rw [hn] at h₁
  have h₂ : |(n : ℝ)| ≤ τ⁻¹ * Group.cayleyWordDist S y (g * y) := by
    rwa [← div_eq_inv_mul, le_div_iff₀ hτ₀]
  have h₃ : |(n : ℝ)| ≤ ⌈τ⁻¹⌉₊ * Group.cayleyWordDist S y (g * y) :=
    h₂.trans (mul_le_mul_of_nonneg_right (Nat.le_ceil _) (Nat.cast_nonneg _))
  have h₄ : ((n.natAbs : ℕ) : ℝ) = |(n : ℝ)| := by rw [Nat.cast_natAbs, Int.cast_abs]
  rw [← h₄] at h₃
  exact_mod_cast h₃

end Gersten
