module

public import Gersten.Annulus.Transition
public import Gersten.System.Repetition

/-!
# Atoms of currents

This file proves the part of `stat:atomic-axis` that we use, and a replacement for
`stat:finite-roots`. Instead of the root of a periodic axis we record one of its ends, up to
translation. An atom of a current is matched with an atom of the next current, and either the two
atoms have the same mass or one of their ends lies in one of finitely many orbits.

The paper gets from strong inertia that the off-diagonal intersections are cyclic. We read this off
condition (i) of the restricted combination theorem.
-/

public section

open MeasureTheory
open scoped ENNReal NNReal Pointwise

namespace Gersten

variable {ι : Type*} [Finite ι] [DecidableEq ι]

omit [Finite ι] [DecidableEq ι] in
/-- The ray from a vertex of a line towards one of its ends stays on the line. -/
private lemma ray_mem_hull_of_isEnd {p q : Flow ι} (hq : q.IsEnd) {v : FreeGroup ι}
    (h : v ∈ Flow.hull p q) (n : ℕ) : Flow.ray q v n ∈ Flow.hull p q := by
  induction n with
  | zero => exact h
  | succ n ih =>
    obtain ⟨a, ha⟩ := Option.ne_none_iff_exists'.mp (hq (Flow.ray q v n))
    have hp : p (Flow.ray q v n) ≠ some a := by
      rcases ih with h | h
      · simp [h]
      · rwa [ha] at h
    have hr : Flow.ray q v (n + 1) = Flow.ray q v n * gen a := by
      simp [Flow.ray_succ, Flow.step, ha]
    rw [hr]
    refine .inr ?_
    rw [not_not.mp (mt p.eq_some_iff.mpr hp)]
    exact (q.eq_some_iff.mp ha).symm

omit [DecidableEq ι] in
private lemma Current.measure_smul_singleton (μ : Current ι) (g : FreeGroup ι)
    (p : Flow ι × Flow ι) : μ.toMeasure {g • p} = μ.toMeasure {p} := by
  conv_lhs => rw [← μ.map_smul g, Measure.map_apply (by fun_prop) (measurableSet_singleton _)]
  congr 1
  ext x
  simp

/-- Part of `stat:atomic-axis`. The first end of an atom is rational. Up to translation, only
finitely many ends belong to atoms of mass at least `m` in currents of mass at most `C`. -/
lemma exists_finite_atoms (C : ℝ≥0) {m : ℝ≥0∞} (hm : m ≠ 0) : ∃ Ω : Set (Flow ι), Ω.Finite ∧
    ∀ (μ : Current ι) (p : Flow ι × Flow ι), μ.mass ≤ C → Flow.IsLine p → m ≤ μ.toMeasure {p} →
      p.1.IsRational ∧ ∃ g : FreeGroup ι, g • p.1 ∈ Ω := by
  obtain ⟨N, hN⟩ : ∃ N : ℕ, C < N * m := ENNReal.exists_nat_mul_gt hm ENNReal.coe_ne_top
  refine ⟨⋃ r ∈ {r : FreeGroup ι | len 1 r ≤ N + N} ∩ {r | r ≠ 1}, {ξ | ξ.IsEnd ∧ r • ξ = ξ},
    ((finite_setOf_len_le 1 _).inter_of_left _).biUnion fun r hr ↦
      Set.finite_of_ncard_ne_zero (by simp [Flow.ncard_setOf_smul_eq hr.2]), ?_⟩
  rintro μ p hμ ⟨h1, h2, h3⟩ hp
  obtain ⟨v, hv⟩ : ∃ v, p.1 v ≠ p.2 v := by
    by_contra! hc
    exact h3 (Flow.ext' hc)
  -- successive vertices of the line, starting at `v`
  let x (n : ℕ) : FreeGroup ι := Flow.ray p.2 v n
  obtain ⟨i, hi, j, hj, hij, h⟩ : ∃ i ∈ Finset.range N, ∃ j ∈ Finset.range N, i ≠ j ∧
      (x i)⁻¹ • p = (x j)⁻¹ • p := by
    by_contra! hc
    have hdisj : (Finset.range N : Set ℕ).PairwiseDisjoint fun n ↦ {(x n)⁻¹ • p} :=
      fun i hi j hj hij ↦ Set.disjoint_singleton.mpr (hc i hi j hj hij)
    have hle : ∑ n ∈ Finset.range N, μ.toMeasure {(x n)⁻¹ • p} ≤ μ.mass := by
      rw [← measure_biUnion_finset hdisj fun _ _ ↦ measurableSet_singleton _]
      refine measure_mono (Set.iUnion₂_subset fun n _ ↦ Set.singleton_subset_iff.mpr ?_)
      change _ ∈ Flow.hull ((x n)⁻¹ • p.1) ((x n)⁻¹ • p.2)
      simpa using ray_mem_hull_of_isEnd h2 (.inr hv) n
    simp only [μ.measure_smul_singleton, Finset.sum_const, Finset.card_range, nsmul_eq_mul] at hle
    exact absurd (hle.trans hμ) (not_le.mpr (hN.trans_le (by gcongr)))
  -- the element that moves the vertex `x i` to `x j` preserves the line
  have hne : x j * (x i)⁻¹ ≠ 1 := fun h' ↦
    hij (h2.ray_injective v (mul_inv_eq_one.mp h')).symm
  have hfix : (x j * (x i)⁻¹) • p.1 = p.1 := by
    rw [mul_smul]
    exact (congrArg (x j • ·) (congrArg Prod.fst h)).trans (smul_inv_smul _ _)
  refine ⟨⟨h1, _, hne, hfix⟩, (x i)⁻¹, Set.mem_biUnion (x := (x i)⁻¹ * x j) ⟨?_, ?_⟩ ?_⟩
  · have h4 := len_triangle (x i) v (x j)
    rw [len_comm (x i) v, h2.len_ray, h2.len_ray] at h4
    rw [Set.mem_ofPred_eq, ← len_mul_left (x i), mul_one, mul_inv_cancel_left]
    simp only [Finset.mem_range] at hi hj
    omega
  · exact fun h' ↦ hne (mul_inv_eq_one.mpr (inv_mul_eq_one.mp h').symm)
  · exact ⟨Flow.isEnd_smul.mpr h1, by rw [smul_smul, mul_assoc, mul_smul, hfix]⟩

/-- The limit set of a cyclic group is finite. -/
private lemma finite_limitSet (E : Subgroup (FreeGroup ι)) [IsCyclic E] :
    (Flow.limitSet E).Finite := by
  obtain ⟨g, rfl⟩ := (Subgroup.isCyclic_iff_exists_zpowers_eq E).mp inferInstance
  by_cases hg : g = 1
  · simp [hg, Flow.limitSet_bot]
  · rw [← Flow.setOf_smul_eq hg]
    exact Set.finite_of_ncard_ne_zero (by simp [Flow.ncard_setOf_smul_eq hg])

/-- A replacement for part (ii) of `stat:finite-roots`. If the off-diagonal intersections of `E`
are cyclic, then up to translation only finitely many ends lie in the limit sets of two different
cosets of `E`. -/
private lemma exists_finite_overlap {E : Subgroup (FreeGroup ι)} (hE : E.FG)
    (h : ∀ x ∉ E, IsCyclic ↥(E ⊓ MulAut.conj x • E)) : ∃ Ω : Set (Flow ι), Ω.Finite ∧
      ∀ (ξ : Flow ι) (g g' : FreeGroup ι), ξ ∈ g • Flow.limitSet E → ξ ∈ g' • Flow.limitSet E →
        g⁻¹ * g' ∉ E → ∃ k : FreeGroup ι, k • ξ ∈ Ω := by
  obtain ⟨D, hD⟩ := Flow.exists_len_le_of_mem_hull hE
  refine ⟨⋃ d ∈ {d : FreeGroup ι | len 1 d ≤ D + D} ∩ {d | d ∉ E},
    Flow.limitSet (E ⊓ MulAut.conj d • E),
    ((finite_setOf_len_le 1 _).inter_of_left _).biUnion fun d hd ↦
      have := h d hd.2
      finite_limitSet _, ?_⟩
  intro ξ g g' hg hg' hne
  rw [Set.mem_smul_set_iff_inv_smul_mem] at hg hg'
  have hξ : ξ.IsEnd := Flow.isEnd_smul.mp hg.1
  -- the rays from `g` and `g'` to `ξ` merge, and they stay close to `g * E` and `g' * E`
  have near {g : FreeGroup ι} (hg : g⁻¹ • ξ ∈ Flow.limitSet E) (n : ℕ) :
      ∃ x ∈ E, len (Flow.ray ξ g n) (g * x) ≤ D := by
    obtain ⟨x, hx, hle⟩ := hD _ (.inr ⟨1, E.one_mem, rfl⟩) _ (.inl hg) _
      (Flow.ray_mem_hull (g⁻¹ • ξ) 1 n)
    refine ⟨x, hx, ?_⟩
    rwa [← len_mul_left g, ← Flow.smul_ray, smul_inv_smul, mul_one] at hle
  obtain ⟨m, n, hmn⟩ := hξ.exists_ray_eq g g'
  obtain ⟨x, hx, hxm⟩ := near hg m
  obtain ⟨y, hy, hyn⟩ := near hg' n
  have hmn : Flow.ray ξ g m = Flow.ray ξ g' n := by simpa using hmn 0
  have hd : (g * x)⁻¹ * (g' * y) ∉ E := fun hc ↦ hne <| by
    have := E.mul_mem (E.mul_mem hx hc) (E.inv_mem hy)
    simpa [mul_assoc] using this
  refine ⟨(g * x)⁻¹, Set.mem_biUnion (x := (g * x)⁻¹ * (g' * y)) ⟨?_, hd⟩ ?_⟩
  · have := len_triangle (g * x) (Flow.ray ξ g m) (g' * y)
    rw [len_comm (g * x) (Flow.ray ξ g m)] at this
    rw [hmn] at this hxm
    rw [Set.mem_ofPred_eq, ← len_mul_left (g * x), mul_one, mul_inv_cancel_left]
    omega
  · have hfg : (MulAut.conj ((g * x)⁻¹ * (g' * y)) • E).FG :=
      let k := Subgroup.equivSMul (MulAut.conj ((g * x)⁻¹ * (g' * y))) E
      IsMulFG.of_surjective k k.surjective
    rw [Flow.limitSet_inf hE hfg]
    constructor
    · rw [mul_inv_rev, mul_smul]
      exact Flow.smul_mem_limitSet (E.inv_mem hx) hg
    · change _ ∈ Flow.limitSet (E.map (MulAut.conj ((g * x)⁻¹ * (g' * y))).toMonoidHom)
      rw [Flow.limitSet_conj, Set.mem_smul_set_iff_inv_smul_mem, smul_smul]
      convert Flow.smul_mem_limitSet (E.inv_mem hy) hg' using 1
      rw [smul_smul]
      congr 1
      group

section Map

variable {κ : Type*} [Finite κ] [DecidableEq κ] {θ : FreeGroup κ →* FreeGroup ι}
  (hθ : Function.Injective θ) (ν : Current κ)

private lemma injective_smul_map (g : FreeGroup ι) : Function.Injective
    fun p : Flow κ × Flow κ ↦ g • p.map (Flow.map θ hθ) (Flow.map θ hθ) :=
  (MulAction.injective g).comp ((Flow.map_injective hθ).prodMap (Flow.map_injective hθ))

private lemma measurable_smul_map (g : FreeGroup ι) : Measurable
    fun p : Flow κ × Flow κ ↦ g • p.map (Flow.map θ hθ) (Flow.map θ hθ) :=
  (((Flow.continuous_map hθ).prodMap (Flow.continuous_map hθ)).const_smul g).measurable

private lemma map_apply_singleton (p : Flow ι × Flow ι) : (ν.map θ hθ).toMeasure {p} =
    ∑' c : FreeGroup ι ⧸ θ.range, ν.toMeasure
      ((fun p ↦ c.out • p.map (Flow.map θ hθ) (Flow.map θ hθ)) ⁻¹' {p}) := by
  rw [Current.map, Measure.sum_apply _ (measurableSet_singleton _)]
  simp only [Measure.map_apply (measurable_smul_map hθ _) (measurableSet_singleton _)]

private lemma preimage_singleton (g : FreeGroup ι) (x : Flow κ × Flow κ) :
    (fun p ↦ g • p.map (Flow.map θ hθ) (Flow.map θ hθ)) ⁻¹'
      {g • x.map (Flow.map θ hθ) (Flow.map θ hθ)} = {x} :=
  Set.ext fun _ ↦ (injective_smul_map hθ g).eq_iff

/-- An atom of an induced current comes from an atom. -/
private lemma exists_atom {p : Flow ι × Flow ι} (hp : (ν.map θ hθ).toMeasure {p} ≠ 0) :
    ∃ (g : FreeGroup ι) (x : Flow κ × Flow κ),
      p = g • x.map (Flow.map θ hθ) (Flow.map θ hθ) ∧ ν.toMeasure {x} ≠ 0 := by
  rw [map_apply_singleton] at hp
  obtain ⟨c, hc⟩ := not_forall.mp (mt tsum_eq_zero_iff.mpr hp)
  obtain ⟨x, hx⟩ := nonempty_of_measure_ne_zero hc
  obtain rfl : _ = p := hx
  rw [preimage_singleton] at hc
  exact ⟨_, x, rfl, hc⟩

/-- An atom has an image of at least the same mass. -/
private lemma le_map (g : FreeGroup ι) (x : Flow κ × Flow κ) : ν.toMeasure {x} ≤
    (ν.map θ hθ).toMeasure {g • x.map (Flow.map θ hθ) (Flow.map θ hθ)} := by
  rw [Current.measure_smul_singleton, ← Current.measure_smul_singleton _
    ((1 : FreeGroup ι) : FreeGroup ι ⧸ θ.range).out, map_apply_singleton]
  refine le_of_eq_of_le ?_ (le_tsum _ ((1 : FreeGroup ι) : FreeGroup ι ⧸ θ.range))
  rw [preimage_singleton]

/-- If only one coset carries the image of an atom, then the atom has the same mass as its image. -/
private lemma map_apply_eq (g : FreeGroup ι) {x : Flow κ × Flow κ} (hx : x.1.IsEnd)
    (h : ∀ g', g • Flow.map θ hθ x.1 ∈ g' • Flow.limitSet θ.range → g⁻¹ * g' ∈ θ.range) :
    (ν.map θ hθ).toMeasure {g • x.map (Flow.map θ hθ) (Flow.map θ hθ)} = ν.toMeasure {x} := by
  refine le_antisymm ?_ (le_map hθ ν g x)
  rw [map_apply_singleton, tsum_eq_single (g : FreeGroup ι ⧸ θ.range) fun c hc ↦ ?_]
  · obtain ⟨⟨_, y, rfl⟩, hy⟩ := QuotientGroup.mk_out_eq_mul θ.range g
    have : g • x.map (Flow.map θ hθ) (Flow.map θ hθ) = (g : FreeGroup ι ⧸ θ.range).out •
        (y⁻¹ • x).map (Flow.map θ hθ) (Flow.map θ hθ) := by
      simp [hy, Prod.ext_iff, Flow.map_smul, smul_smul]
    rw [this, preimage_singleton, Current.measure_smul_singleton]
  · refine measure_mono_null (fun x' hx' ↦ hc ?_) measure_empty
    replace hx' : c.out • Flow.map θ hθ x'.1 = g • Flow.map θ hθ x.1 := congrArg Prod.fst hx'
    have := h c.out ?_
    · rw [← c.out_eq']
      exact (QuotientGroup.eq.mpr this).symm
    · rw [← hx', Flow.limitSet_range hθ]
      refine Set.smul_mem_smul_set ⟨x'.1, ?_, rfl⟩
      rw [Set.mem_ofPred_eq, ← Flow.isEnd_map hθ, ← Flow.isEnd_smul (g := c.out), hx',
        Flow.isEnd_smul, Flow.isEnd_map]
      exact hx

end Map

variable {H : Type*} [Group H] {A B : Subgroup H} {φ : A ≃* B} {e : FreeGroup ι ≃* A} {ε δ : Bool}
  {d : H}

omit [Finite ι] [DecidableEq ι] in
/-- The group of a transition is cyclic if the edge groups meet in a cyclic group. -/
lemma IsMatching.isCyclic_range {k : ℕ} {θ₀ θ₁ : FreeGroup (Fin k) →* FreeGroup ι}
    (hθ : IsMatching φ e ε δ d θ₀ θ₁)
    (h : IsCyclic ↥((edge φ e ε).range ⊓ MulAut.conj d • (edge φ e (!δ)).range)) :
    IsCyclic θ₀.range := by
  have hmem (x : θ₀.range) : edge φ e ε x ∈
      (edge φ e ε).range ⊓ MulAut.conj d • (edge φ e (!δ)).range := by
    obtain ⟨_, x, rfl⟩ := x
    exact ⟨⟨_, rfl⟩, _, ⟨θ₁ x, rfl⟩, (hθ.eq x).symm⟩
  exact isCyclic_of_injective (((edge φ e ε).comp θ₀.range.subtype).codRestrict _ hmem)
    fun x y hxy ↦ Subtype.ext (edge_injective φ e ε (congrArg Subtype.val hxy))

omit [Finite ι] [DecidableEq ι] in
/-- The two sides of a matching play the same role. -/
private lemma IsMatching.symm {k : ℕ} {θ₀ θ₁ : FreeGroup (Fin k) →* FreeGroup ι}
    (hθ : IsMatching φ e ε δ d θ₀ θ₁) : IsMatching φ e (!δ) (!ε) d⁻¹ θ₁ θ₀ where
  injective_left := hθ.injective_right
  injective_right := hθ.injective_left
  eq x := by simp [hθ.eq x, mul_assoc]
  exists_eq {c c'} h := by
    obtain ⟨x, h₀, h₁⟩ := hθ.exists_eq (c := c') (c' := c) (by
      rw [h]
      simp [mul_assoc])
    exact ⟨x, h₁, h₀⟩

omit [Finite ι] [DecidableEq ι] in
/-- For the bridge `1`, the off-diagonal intersections of the matched group are cyclic. -/
private lemma IsMatching.isCyclic_inf {k : ℕ} {θ₀ θ₁ : FreeGroup (Fin k) →* FreeGroup ι}
    (hθ : IsMatching φ e ε δ 1 θ₀ θ₁) (hR : IsRestricted A B φ) {x : FreeGroup ι}
    (hx : x ∉ θ₀.range) : IsCyclic ↥(θ₀.range ⊓ MulAut.conj x • θ₀.range) := by
  set N := (edge φ e (!δ)).range with hN
  have hrange : N ∈ ({A, B} : Set (Subgroup H)) := by
    cases δ
    · exact .inl (range_edge_true φ e)
    · exact .inr (range_edge_false φ e)
  have hle (y : FreeGroup (Fin k)) : edge φ e ε (θ₀ y) ∈ N := ⟨θ₁ y, by simp [hθ.eq]⟩
  have hcyc := (hR.isCyclic_or_mem N hrange N hrange (edge φ e ε x)).resolve_right fun h ↦ hx <| by
    obtain ⟨a, ha, b, hb, hab⟩ := h
    obtain ⟨c', hc'⟩ : edge φ e ε x ∈ N := hab ▸ N.mul_mem ha hb
    obtain ⟨y, hy, -⟩ := hθ.exists_eq (c := x) (c' := c') (by simp [hc'])
    exact ⟨y, hy⟩
  have hmem (y : ↥(θ₀.range ⊓ MulAut.conj x • θ₀.range)) :
      edge φ e ε y ∈ N ⊓ MulAut.conj (edge φ e ε x) • N := by
    obtain ⟨y, ⟨z, rfl⟩, _, ⟨w, rfl⟩, hw⟩ := y
    refine ⟨hle z, _, hle w, ?_⟩
    simp [← hw]
  exact isCyclic_of_injective (((edge φ e ε).comp (Subgroup.subtype _)).codRestrict _ hmem)
    fun x y hxy ↦ Subtype.ext (edge_injective φ e ε (congrArg Subtype.val hxy))

/-- An atom of a current is matched with an atom of the next current. The set `Ω` is the finite
dictionary of `stat:finite-roots` for one type of transition. If neither atom is in the dictionary,
then the two atoms have the same mass. -/
lemma exists_next_atom (hR : IsRestricted A B φ) (e : FreeGroup ι ≃* A) (ε δ : Bool) (d : H) :
    ∃ Ω : Set (Flow ι), Ω.Finite ∧ ∀ μ μ' : Current ι, IsTransition φ e ε δ d μ μ' →
      IsEssential φ e ε δ d →
      (d = 1 ∨ IsCyclic ↥((edge φ e ε).range ⊓ MulAut.conj d • (edge φ e (!δ)).range)) →
      ∀ p, μ.toMeasure {p} ≠ 0 → p.1.IsRational → ∃ p', μ'.toMeasure {p'} ≠ 0 ∧
        (∃ a, IsLink φ e ε δ a p.1 p'.1) ∧ ((∃ g : FreeGroup ι, g • p.1 ∈ Ω) ∨
          (∃ g : FreeGroup ι, g • p'.1 ∈ Ω) ∨ μ.toMeasure {p} = μ'.toMeasure {p'}) := by
  by_cases h : ∃ (k : ℕ) (θ₀ θ₁ : FreeGroup (Fin k) →* FreeGroup ι), IsMatching φ e ε δ d θ₀ θ₁
  swap
  · exact ⟨∅, Set.finite_empty, fun μ μ' ⟨k, θ₀, θ₁, hθ, _⟩ ↦ (h ⟨k, θ₀, θ₁, hθ⟩).elim⟩
  obtain ⟨k, θ₀, θ₁, hθ⟩ := h
  have h₀ := hθ.injective_left
  have h₁ := hθ.injective_right
  -- it is enough to compare the masses
  suffices h : ∃ Ω : Set (Flow ι), Ω.Finite ∧ ((d = 1 ∨ IsCyclic θ₀.range) →
      ∀ (ν : Current (Fin k)) (g : FreeGroup ι) (x : Flow (Fin k) × Flow (Fin k)), x.1.IsEnd →
        (∃ g' : FreeGroup ι, g' • Flow.map θ₀ h₀ x.1 ∈ Ω) ∨
        (∃ g' : FreeGroup ι, g' • Flow.map θ₁ h₁ x.1 ∈ Ω) ∨
        (ν.map θ₀ h₀).toMeasure {g • x.map (Flow.map θ₀ h₀) (Flow.map θ₀ h₀)} =
          (ν.map θ₁ h₁).toMeasure {x.map (Flow.map θ₁ h₁) (Flow.map θ₁ h₁)}) by
    obtain ⟨Ω, hΩ, h⟩ := h
    refine ⟨Ω, hΩ, fun μ μ' ht hess hd p hp hrat ↦ ?_⟩
    obtain ⟨ν, -, rfl, rfl⟩ := ht.exists_eq hθ
    obtain ⟨g, x, rfl, hx⟩ := exists_atom h₀ ν hp
    have hrat' : (Flow.map θ₀ h₀ x.1).IsRational := by
      obtain ⟨hend, r, hr, hfix⟩ := hrat
      refine ⟨Flow.isEnd_smul.mp hend, g⁻¹ * r * g, fun h ↦ hr ?_, ?_⟩
      · rwa [mul_assoc, inv_mul_eq_one, right_eq_mul] at h
      rw [mul_smul, mul_smul]
      exact (congrArg (g⁻¹ • ·) hfix).trans (inv_smul_smul _ _)
    obtain ⟨hend, y, hy, hyx⟩ := (Flow.isRational_map h₀).mp hrat'
    refine ⟨x.map (Flow.map θ₁ h₁) (Flow.map θ₁ h₁), fun h0 ↦ hx ?_,
      ⟨edge φ e ε g * d, fun hne hmem ↦ hess hne ?_, hrat.1, (Flow.isEnd_map h₁).mpr hend,
        g * θ₀ y * g⁻¹, θ₁ y, ?_, ?_, ?_, ?_⟩, ?_⟩
    · have := le_map h₁ ν 1 x
      rwa [one_smul, h0, nonpos_iff_eq_zero] at this
    · exact (Subgroup.mul_mem_cancel_left _ (MonoidHom.mem_range.mpr ⟨g, rfl⟩)).mp hmem
    · simpa using (map_ne_one_iff θ₀ h₀).mpr hy
    · change (g * θ₀ y * g⁻¹) • g • Flow.map θ₀ h₀ x.1 = g • Flow.map θ₀ h₀ x.1
      rw [smul_smul, inv_mul_cancel_right, mul_smul, ← Flow.map_smul, hyx]
    · change θ₁ y • Flow.map θ₁ h₁ x.1 = Flow.map θ₁ h₁ x.1
      rw [← Flow.map_smul, hyx]
    · simp [hθ.eq y, mul_assoc]
    · refine (h (hd.imp_right hθ.isCyclic_range) ν g x hend).imp_left fun ⟨g', hg'⟩ ↦
        ⟨g' * g⁻¹, ?_⟩
      change (g' * g⁻¹) • g • Flow.map θ₀ h₀ x.1 ∈ Ω
      rwa [smul_smul, inv_mul_cancel_right]
  by_cases hcyc : IsCyclic θ₀.range
  · refine ⟨Flow.limitSet θ₀.range, finite_limitSet _, fun _ ν g x hx ↦ .inl ⟨1, ?_⟩⟩
    rw [one_smul, Flow.limitSet_range h₀]
    exact ⟨_, hx, rfl⟩
  by_cases hd : d = 1
  swap
  · exact ⟨∅, Set.finite_empty, fun h ↦ (h.elim hd hcyc).elim⟩
  subst hd
  obtain ⟨Ω₀, hΩ₀, H₀⟩ := exists_finite_overlap (E := θ₀.range) (inferInstanceAs (IsMulFG _))
    fun x hx ↦ hθ.isCyclic_inf hR hx
  obtain ⟨Ω₁, hΩ₁, H₁⟩ := exists_finite_overlap (E := θ₁.range) (inferInstanceAs (IsMulFG _))
    fun x hx ↦ (inv_one (G := H) ▸ hθ.symm).isCyclic_inf hR hx
  refine ⟨Ω₀ ∪ Ω₁, hΩ₀.union hΩ₁, fun _ ν g x hx ↦ ?_⟩
  by_cases h₂ : ∃ g', g • Flow.map θ₀ h₀ x.1 ∈ g' • Flow.limitSet θ₀.range ∧ g⁻¹ * g' ∉ θ₀.range
  · obtain ⟨g', hg', hne⟩ := h₂
    obtain ⟨k, hk⟩ := H₀ _ g g' (Set.smul_mem_smul_set
      (Flow.limitSet_range h₀ ▸ Set.mem_image_of_mem _ hx)) hg' hne
    exact .inl ⟨k * g, .inl (by rwa [mul_smul])⟩
  by_cases h₃ : ∃ g', (1 : FreeGroup ι) • Flow.map θ₁ h₁ x.1 ∈ g' • Flow.limitSet θ₁.range ∧
      1⁻¹ * g' ∉ θ₁.range
  · obtain ⟨g', hg', hne⟩ := h₃
    obtain ⟨k, hk⟩ := H₁ _ 1 g' (Set.smul_mem_smul_set
      (Flow.limitSet_range h₁ ▸ Set.mem_image_of_mem _ hx)) hg' hne
    exact .inr (.inl ⟨k, .inr (by rwa [one_smul] at hk)⟩)
  push Not at h₂ h₃
  refine .inr (.inr ?_)
  rw [map_apply_eq h₀ ν g hx h₂, ← map_apply_eq h₁ ν 1 hx h₃, one_smul]

end Gersten
