module

public import Gersten.Combination
import Gersten.Hyperbolic

/-!
# Intersections of quasiconvex subgroups

This file proves `pre:double-coset-finiteness` and the part of `pre:quasiconvex-intersection` that
is used later, that intersections of conjugates are finitely generated.
-/

public section

open scoped Pointwise

namespace Gersten

variable {H : Type*} [Group H] {K L : Subgroup H}

private lemma cayleyWordLength_map (e : H ≃* H) (S : Set H) (x : H) :
    Group.cayleyWordLength (e '' S) (e x) = Group.cayleyWordLength S x := by
  have h (n : ℕ) : e x ∈ Group.cayleyBall (e '' S) n ↔ x ∈ Group.cayleyBall S n := by
    rw [Group.cayleyBall_def, Group.cayleyBall_def, ← Set.image_pow]
    exact e.injective.mem_set_image
  simp only [Group.cayleyWordLength_def, h]

private lemma isFiniteSymmGenSet_map (e : H ≃* H) {S : Set H} (hS : Group.IsFiniteSymmGenSet S) :
    Group.IsFiniteSymmGenSet (e '' S) := by
  refine ⟨hS.1.image e, ⟨1, hS.2.1, map_one e⟩, ?_, ?_⟩
  · rw [← Set.image_inv, hS.2.2.1]
  · have h := MonoidHom.map_closure e.toMonoidHom S
    rw [hS.2.2.2, Subgroup.map_top_of_surjective _ e.surjective] at h
    exact h.symm

/-- Conjugates of quasiconvex subgroups are quasiconvex. -/
private lemma isWordQuasiconvex_conj (hL : L.IsWordQuasiconvex) (g : H) :
    (MulAut.conj g • L).IsWordQuasiconvex := by
  obtain ⟨S, hS, σ, hσ, h⟩ := hL
  let e : H ≃* H := MulAut.conj g
  have hS' := isFiniteSymmGenSet_map e hS
  have hd (x y : H) : Group.cayleyWordDist (e '' S) x y =
      Group.cayleyWordDist S (e.symm x) (e.symm y) := by
    rw [Group.cayleyWordDist_def, Group.cayleyWordDist_def,
      ← cayleyWordLength_map e S]
    simp
  have hmem {x : H} : x ∈ MulAut.conj g • L ↔ e.symm x ∈ L :=
    Subgroup.mem_pointwise_smul_iff_inv_smul_mem
  let f : SimpleGraph.mulCayley (e '' S) →g SimpleGraph.mulCayley S :=
    ⟨e.symm, fun {a b} hab ↦ by
      rw [SimpleGraph.mulCayley_adj] at hab ⊢
      have key {x : H} (hx : x ∈ e '' S) : e.symm x ∈ S := by
        obtain ⟨s, hs, rfl⟩ := hx
        simpa using hs
      exact ⟨fun h ↦ hab.1 (e.symm.injective h), hab.2.imp
        (fun h ↦ by simpa using key h) (fun h ↦ by simpa using key h)⟩⟩
  refine ⟨e '' S, hS', σ, hσ, fun h₁ h₂ hh₁ hh₂ p hp v hv ↦ ?_⟩
  have hq : (p.map f).IsGeodesic := by
    rw [SimpleGraph.Walk.isGeodesic_iff] at hp ⊢
    rw [SimpleGraph.Walk.length_map, hp, hS'.dist_mulCayley_eq_cayleyWordDist, hd]
    exact (hS.dist_mulCayley_eq_cayleyWordDist _ _).symm
  obtain ⟨x, hx, hvx⟩ := h (hmem.mp hh₁) (hmem.mp hh₂) (p.map f) hq (e.symm v)
    (by rw [SimpleGraph.Walk.support_map]; exact List.mem_map_of_mem hv)
  exact ⟨e x, hmem.mpr (by simpa using hx), by simpa [hd] using hvx⟩

/-- Part of `pre:quasiconvex-intersection` -/
theorem fg_inf_conj (hH : IsHyperbolic H) (hK : K.IsWordQuasiconvex) (hL : L.IsWordQuasiconvex)
    (g : H) : (K ⊓ MulAut.conj g • L).FG := by
  have hG := isHyperbolic_iff.mp hH
  obtain ⟨-, S, hS, -⟩ := id hG
  rw [← Group.fg_iff_subgroup_fg]
  exact ((hK.inf hG (isWordQuasiconvex_conj hL g)).fg_and_exists_isQuasiIsometricEmbedding hG hS).1

section Metric

variable {X : Type*} [PseudoMetricSpace X] {δ : ℝ}

/-- `p` is a discrete geodesic of length `n` from `x` to `y`. -/
private structure IsPath (p : ℕ → X) (n : ℕ) (x y : X) : Prop where
  source : p 0 = x
  target : p n = y
  dist_eq : ∀ i j, i ≤ j → j ≤ n → dist (p i) (p j) = j - i

/-- The middle of a long geodesic is close to every geodesic with nearby endpoints. -/
private lemma exists_dist_le (hδ : Metric.IsGromovHyperbolicWith δ X) {p q : ℕ → X} {m n : ℕ}
    {x y x' y' : X} (hp : IsPath p m x y) (hq : IsPath q n x' y') {r : ℝ} (hx : dist x x' ≤ r)
    (hy : dist y y' ≤ r) {i : ℕ} (hi : i ≤ m) (hi₁ : r + 4 * δ < i) (hi₂ : r + 4 * δ < m - i) :
    ∃ j ≤ n, dist (p i) (q j) ≤ 4 * δ + 1 := by
  have h₀ := hδ.nonneg
  have hxi := hp.dist_eq 0 i (by omega) hi
  have hiy := hp.dist_eq i m hi le_rfl
  have hxy := hp.dist_eq 0 m (by omega) le_rfl
  have hn := hq.dist_eq 0 n (by omega) le_rfl
  rw [hp.source, hp.target] at hxy
  rw [hp.source] at hxi
  rw [hp.target] at hiy
  rw [hq.source, hq.target] at hn
  push_cast at hxy hxi hn
  set v := p i
  have h₁ : dist y x' ≥ dist v x' + (m - i) - 2 * δ := by
    rcases le_max_iff.mp (sub_le_iff_le_add.mpr (hδ.dist_add_dist_le x y v x')) with h | h <;>
      linarith [dist_comm y v, dist_nonneg (x := v) (y := x')]
  have h₂ : dist v x' + dist v y' ≤ n + 4 * δ := by
    rcases le_max_iff.mp (sub_le_iff_le_add.mpr (hδ.dist_add_dist_le y x' v y')) with h | h <;>
      linarith [dist_comm y v, dist_comm x' v, dist_nonneg (x := v) (y := y')]
  have h₃ : 0 ≤ (dist v x' + n - dist v y') / 2 := by linarith [dist_triangle v x' y']
  have h₄ : (dist v x' + n - dist v y') / 2 ≤ n := by
    linarith [dist_triangle v y' x', dist_comm x' y']
  let j := ⌊(dist v x' + n - dist v y') / 2⌋₊
  have hj : (j : ℝ) ≤ (dist v x' + n - dist v y') / 2 := Nat.floor_le h₃
  have hj' : (dist v x' + n - dist v y') / 2 < j + 1 := Nat.lt_floor_add_one _
  have hjn : j ≤ n := by exact_mod_cast hj.trans h₄
  have hxj := hq.dist_eq 0 j (by omega) hjn
  have hjy := hq.dist_eq j n hjn le_rfl
  rw [hq.source] at hxj
  rw [hq.target] at hjy
  push_cast at hxj
  refine ⟨j, hjn, ?_⟩
  rcases le_max_iff.mp (sub_le_iff_le_add.mpr (hδ.dist_add_dist_le v (q j) x' y')) with h | h <;>
    linarith [dist_comm (q j) x']

end Metric

/-- `pre:double-coset-finiteness` -/
theorem exists_finset_doubleCoset (hH : IsHyperbolic H) (hK : K.IsWordQuasiconvex)
    (hL : L.IsWordQuasiconvex) : ∃ D : Finset H, ∀ g : H,
      (∃ c ∈ K ⊓ MulAut.conj g • L, ¬IsOfFinOrder c) →
        ∃ k ∈ K, ∃ d ∈ D, ∃ l ∈ L, g = k * d * l := by
  have hG := isHyperbolic_iff.mp hH
  obtain ⟨-, S, hS, -⟩ := id hG
  obtain ⟨σ₁, -, hK⟩ := (Subgroup.IsWordQuasiconvex.iff_of_isFiniteSymmGenSet hG hS).mp hK
  obtain ⟨σ₂, -, hL⟩ := (Subgroup.IsWordQuasiconvex.iff_of_isFiniteSymmGenSet hG hS).mp hL
  let _ : MetricSpace H := hS.wordMetricSpace
  have hsmul := hS.isIsometricSMul_wordMetricSpace
  have hmul (g x y : H) : dist (g * x) (g * y) = dist x y := dist_smul g x y
  have : Metric.IsGromovHyperbolic H := hG.isGromovHyperbolic hS
  obtain ⟨δ, hδ⟩ := Metric.IsGromovHyperbolic.exists_isGromovHyperbolicWith (X := H)
  have key {M : Subgroup H} {σ : ℝ} (hM : ∀ ⦃h₁ h₂ : H⦄, h₁ ∈ M → h₂ ∈ M →
      ∀ p : (SimpleGraph.mulCayley S).Walk h₁ h₂, p.IsGeodesic →
        ∀ v ∈ p.support, ∃ h ∈ M, (Group.cayleyWordDist S v h : ℝ) ≤ σ) (g : H) {x : H}
      (hx : x ∈ M) : ∃ p n, IsPath p n g (g * x) ∧ ∀ i, ∃ h ∈ M, dist (p i) (g * h) ≤ σ := by
    obtain ⟨p, hp⟩ := hS.connected_mulCayley.exists_walk_length_eq_dist 1 x
    refine ⟨fun i ↦ g * p.getVert i, p.length, ⟨by simp, by simp, fun i j hij hj ↦ ?_⟩, fun i ↦ ?_⟩
    · rw [hmul]
      change (Group.cayleyWordDist S (p.getVert i) (p.getVert j) : ℝ) = _
      have hp' : p.IsGeodesic := hp
      rw [← hS.dist_mulCayley_eq_cayleyWordDist, hp'.dist_getVert hij hj, Nat.cast_sub hij]
    · obtain ⟨h, hh, hd⟩ := hM M.one_mem hx p hp _ (p.getVert_mem_support i)
      exact ⟨h, hh, by rw [hmul]; exact hd⟩
  have hfin := hS.finite_closedBall_wordMetricSpace 1 (σ₁ + (4 * δ + 1) + σ₂)
  refine ⟨hfin.toFinset, fun g ⟨c, ⟨hcK, hcL⟩, hc⟩ ↦ ?_⟩
  obtain ⟨l, hl, rfl⟩ : ∃ l ∈ L, g * l * g⁻¹ = c := by
    obtain ⟨l, hl, rfl⟩ := (Subgroup.mem_smul_pointwise_iff_exists _ _ _).mp hcL
    exact ⟨l, hl, rfl⟩
  obtain ⟨N, hN⟩ : ∃ N : ℕ, 2 * (dist 1 g + 4 * δ + 1) + 1 < dist 1 ((g * l * g⁻¹) ^ N) := by
    by_contra! h
    have hinj : Function.Injective fun n : ℕ ↦ (g * l * g⁻¹) ^ n :=
      injective_pow_iff_not_isOfFinOrder.mpr hc
    refine Set.infinite_range_of_injective hinj
      ((hS.finite_closedBall_wordMetricSpace 1 (2 * (dist 1 g + 4 * δ + 1) + 1)).subset ?_)
    rintro _ ⟨n, rfl⟩
    rw [Metric.mem_closedBall, dist_comm]
    exact h n
  obtain ⟨p, m, hp, hpK⟩ := key hK 1 (K.pow_mem hcK N)
  obtain ⟨q, n, hq, hqL⟩ := key hL g (L.pow_mem hl N)
  have hcg : 1 * (g * l * g⁻¹) ^ N * g = g * l ^ N := by simp [conj_pow]
  have hm := hp.dist_eq 0 m (by omega) le_rfl
  rw [hp.source, hp.target, one_mul] at hm
  have h₁ : ((m / 2 : ℕ) : ℝ) ≤ m / 2 := Nat.cast_div_le
  have h₂ : (m : ℝ) / 2 - 1 / 2 ≤ (m / 2 : ℕ) := by
    have : m ≤ 2 * (m / 2) + 1 := by omega
    have : (m : ℝ) ≤ 2 * (m / 2 : ℕ) + 1 := by exact_mod_cast this
    linarith
  push_cast at hm
  obtain ⟨j, -, hj⟩ := exists_dist_le hδ hp hq (r := dist 1 g) le_rfl
    (by rw [← hcg, ← hmul (1 * (g * l * g⁻¹) ^ N) 1 g, mul_one]) (i := m / 2) (by omega)
    (by linarith) (by linarith)
  obtain ⟨k, hk, hkd⟩ := hpK (m / 2)
  obtain ⟨l', hl', hld⟩ := hqL j
  refine ⟨k, hk, k⁻¹ * g * l', ?_, l'⁻¹, L.inv_mem hl', by group⟩
  rw [Set.Finite.mem_toFinset, Metric.mem_closedBall, dist_comm, ← hmul k]
  rw [one_mul] at hkd
  simp only [mul_one, mul_assoc, mul_inv_cancel_left]
  linarith [dist_triangle k (p (m / 2)) (g * l'), dist_triangle (p (m / 2)) (q j) (g * l'),
    dist_comm k (p (m / 2))]

end Gersten
