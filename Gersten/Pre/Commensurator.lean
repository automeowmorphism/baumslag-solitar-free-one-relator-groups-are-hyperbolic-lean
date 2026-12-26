module

public import Gersten.Combination
public import Gersten.Pre.HNNTree
import Gersten.Hyperbolic
import PaperLib.Geometry.Group.AcylindricalTrichotomy

/-!
# Elliptic elements commensurated by hyperbolic elements

This file proves `pre:cyclic-commensurator` for torsion-free groups, and
`pre:elliptic-commensurator` for the Bass–Serre tree of an HNN extension.

For the first result we do not use double cosets. A hyperbolic group acts acylindrically on its
Cayley graph, the commensurator of `⟨c⟩` preserves the two boundary points fixed by `c`, and the
stabilizer of such a pair is virtually cyclic.

For the second result we do not use `pre:gbs-subgroup`. After a conjugation, the base vertex `v`
lies on the axis of `g`, and the elements of `H` that commensurate `a` form a cyclic group `⟨x⟩`.
If `x` fixes `g v` or `g⁻¹ v`, then `g` conjugates `x` to a power of `x`, or the other way round,
and we get `BS(1, n)`. Otherwise `g⁻¹ x g` and `g x g⁻¹` have disjoint fixed point sets, so their
product is hyperbolic, and it commutes with a power of `x`. This gives `BS(1, 1)`.
-/

public section

namespace Gersten

variable {H : Type*} [Group H]

private lemma isLoxodromic {S : Set H} (hS : Group.IsFiniteSymmGenSet S)
    [Fact (SimpleGraph.mulCayley S).Connected]
    [Metric.IsGromovHyperbolic (SimpleGraph.mulCayley S).toUnitMetricGraph.Point]
    [MulAction.IsAcylindrical H (SimpleGraph.mulCayley S).toUnitMetricGraph.Point]
    {c : H} (hc : ¬IsOfFinOrder c) :
    MulAction.IsLoxodromic (SimpleGraph.mulCayley S).toUnitMetricGraph.Point c := by
  let o : (SimpleGraph.mulCayley S).toUnitMetricGraph.Point := .vertex (1 : H)
  refine (MulAction.IsAcylindrical.isBounded_orbit_or_isLoxodromic (G := H) o c).resolve_left
    fun hb ↦ ?_
  obtain ⟨R, hR⟩ := (Metric.isBounded_iff_subset_closedBall o).mp hb
  refine Set.infinite_range_of_injective (injective_pow_iff_not_isOfFinOrder.mpr hc)
    ((hS.finite_closedBall_wordMetricSpace 1 R).subset ?_)
  rintro _ ⟨n, rfl⟩
  have h : dist ((c ^ n) • o) o ≤ R :=
    hR ⟨⟨c ^ n, Subgroup.npow_mem_zpowers c n⟩, rfl⟩
  rw [SimpleGraph.smul_mulCayley_vertex, mul_one, SimpleGraph.dist_toUnitMetricGraph_vertex_vertex,
    hS.dist_mulCayley_eq_cayleyWordDist] at h
  exact h

/-- The elements that commensurate an element of infinite order in a hyperbolic group form a
virtually cyclic group. -/
private lemma isVirtuallyCyclic_commensurator (hH : IsHyperbolic H) {c : H} (hc : ¬IsOfFinOrder c)
    (K : Subgroup H) (hK : ∀ g ∈ K, ∃ p q : ℤ, p ≠ 0 ∧ q ≠ 0 ∧ g * c ^ p * g⁻¹ = c ^ q) :
    Group.IsVirtuallyCyclic K := by
  have hG := isHyperbolic_iff.mp hH
  obtain ⟨-, S, hS, -⟩ := id hG
  let _ : Fact (SimpleGraph.mulCayley S).Connected := ⟨hS.connected_mulCayley⟩
  have : Metric.IsGromovHyperbolic (SimpleGraph.mulCayley S).toUnitMetricGraph.Point :=
    (TauCeti.isWordHyperbolicGroup_iff_toUnitMetricGraph_mulCayley hS).mp hG
  have : Finite S := hS.finite.to_subtype
  let P : Group.Generators H S := ⟨Subtype.val, by simpa using hS.closure_eq_top⟩
  have hP : Set.range P.val = S := Subtype.range_coe
  have : MulAction.IsAcylindrical H (SimpleGraph.mulCayley S).toUnitMetricGraph.Point := by
    have h : ∀ T : Set H, Set.range P.val = T → ∀ _ : Fact (SimpleGraph.mulCayley T).Connected,
        MulAction.IsAcylindrical H (SimpleGraph.mulCayley T).toUnitMetricGraph.Point := by
      rintro _ rfl _
      exact P.isAcylindrical_mulCayley_of_finite
    exact h S hP inferInstance
  let o : (SimpleGraph.mulCayley S).toUnitMetricGraph.Point := .vertex (1 : H)
  have hlox := isLoxodromic hS hc
  have hfix {n : ℤ} (hn : n ≠ 0) :
      MulAction.boundaryFixSet o (c ^ n) = MulAction.boundaryFixSet o c := by
    refine (Set.Finite.eq_of_subset_of_encard_le ?_
      (MulAction.boundaryFixSet_subset_boundaryFixSet_zpow o c n) ?_).symm
    · rw [hlox.boundaryFixSet_eq_pair]
      exact Set.toFinite _
    · rw [(hlox.zpow hn).boundaryFixSet_eq_pair, hlox.boundaryFixSet_eq_pair,
        Set.encard_pair (hlox.posFix_ne_negFix o)]
      exact (Set.encard_insert_le _ _).trans (by rw [Set.encard_singleton, one_add_one_eq_two])
  have hle : K ≤ MulAction.pairStabilizer H o (hlox.posFix o) (hlox.negFix o) := by
    intro g hg
    obtain ⟨p, q, hp, hq, h⟩ := hK g hg
    rw [MulAction.mem_pairStabilizer_iff, ← hlox.boundaryFixSet_eq_pair o]
    conv_lhs => rw [← hfix hp, ← MulAction.boundaryFixSet_conj, h, hfix hq]
  rcases MulAction.IsAcylindrical.pairStabilizer_virtuallyCyclic_or_finite (G := H)
    (hlox.posFix_ne_negFix o) with ⟨h, -⟩ | h <;>
  exact .of_injective (Subgroup.inclusion hle) (Subgroup.inclusion_injective hle)

/-- A torsion-free virtually cyclic group is cyclic. -/
private lemma isCyclic_of_isVirtuallyCyclic {V : Type*} [Group V] (h : Group.IsVirtuallyCyclic V)
    (htf : ∀ v : V, IsOfFinOrder v → v = 1) : IsCyclic V := by
  have hpow {v : V} {n : ℕ} (hn : n ≠ 0) (hv : v ^ n = 1) : v = 1 :=
    htf v (isOfFinOrder_iff_pow_eq_one.mpr ⟨n, Nat.pos_of_ne_zero hn, hv⟩)
  have hzpow {v : V} {n : ℤ} (hv : v ≠ 1) (h : v ^ n = 1) : n = 0 := by
    by_contra hn
    exact hv (htf v (isOfFinOrder_iff_zpow_eq_one.mpr ⟨n, hn, h⟩))
  obtain ⟨N, hN, hfin, hnor⟩ := h.exists_isCyclic_and_finiteIndex_and_normal
  obtain ⟨⟨t, htN⟩, ht⟩ := hN.exists_zpow_surjective
  replace ht (x : V) (hx : x ∈ N) : ∃ k : ℤ, t ^ k = x := by
    obtain ⟨k, hk⟩ := ht ⟨x, hx⟩
    exact ⟨k, congrArg Subtype.val hk⟩
  have hidx (x : V) : x ^ N.index ∈ N := N.pow_index_mem x
  have hN₀ : N.index ≠ 0 := Subgroup.index_ne_zero_of_finite
  have hconj (s : V) (k : ℤ) : s * t ^ k * s⁻¹ = (s * t * s⁻¹) ^ k := conj_zpow.symm
  have hcomm (s : V) : s * t = t * s := by
    by_cases ht₁ : t = 1
    · simp [ht₁]
    obtain ⟨a, ha⟩ := ht _ (hnor.conj_mem t htN s)
    obtain ⟨b, hb⟩ := ht _ (hnor.conj_mem t htN s⁻¹)
    rw [inv_inv] at hb
    have hab : a * b = 1 := by
      have : t ^ (a * b - 1) = 1 := by
        rw [zpow_sub_one, zpow_mul, ha, ← hconj, hb]
        group
      have := hzpow ht₁ this
      omega
    rcases Int.eq_one_or_neg_one_of_mul_eq_one hab with rfl | rfl
    · rw [zpow_one] at ha
      exact (eq_mul_inv_iff_mul_eq.mp ha).symm
    · exfalso
      obtain ⟨k, hk⟩ := ht _ (hidx s)
      have h₁ : t ^ k = t ^ (-k) := by
        calc t ^ k = s * t ^ k * s⁻¹ := by rw [hk]; group
          _ = t ^ (-k) := by rw [hconj, ← ha, ← zpow_mul]; simp
      have hk₀ : k + k = 0 := hzpow ht₁ (by rw [zpow_add]; nth_rw 2 [h₁]; simp)
      obtain rfl : k = 0 := by omega
      have hs : s = 1 := hpow hN₀ (by rw [← hk, zpow_zero])
      have := hzpow (n := -1 - 1) ht₁ (by rw [zpow_sub_one, ha, hs]; group)
      omega
  have hcenter : N ≤ Subgroup.center V := by
    intro x hx
    obtain ⟨k, rfl⟩ := ht x hx
    exact Subgroup.mem_center_iff.mpr fun s ↦ ((show Commute s t from hcomm s).zpow_right k).eq
  have : (Subgroup.center V).FiniteIndex := Subgroup.finiteIndex_of_le hcenter
  have hinj : Function.Injective (MonoidHom.transferCenterPow V) := by
    refine (injective_iff_map_eq_one _).mpr fun z hz ↦ ?_
    exact hpow Subgroup.index_ne_zero_of_finite (congrArg Subtype.val hz)
  have hmul (x y : V) : x * y = y * x := by
    apply hinj
    rw [map_mul, map_mul]
    exact Subtype.ext (Subgroup.mem_center_iff.mp (MonoidHom.transferCenterPow V y).2 _)
  let f : V →* N :=
    { toFun x := ⟨x ^ N.index, hidx x⟩
      map_one' := Subtype.ext (one_pow _)
      map_mul' x y := Subtype.ext (Commute.mul_pow (hmul x y) _) }
  exact isCyclic_of_injective f ((injective_iff_map_eq_one _).mpr fun x hx ↦
    hpow hN₀ (congrArg Subtype.val hx))

/-- `pre:cyclic-commensurator`, for torsion-free groups. If every element of `K` conjugates some
nontrivial power of `c` to a nontrivial power of `c`, then `K` is cyclic. -/
theorem isCyclic_commensurator (hH : IsHyperbolic H) (htf : ∀ h : H, IsOfFinOrder h → h = 1)
    {c : H} (hc : c ≠ 1) (K : Subgroup H)
    (hK : ∀ g ∈ K, ∃ p q : ℤ, p ≠ 0 ∧ q ≠ 0 ∧ g * c ^ p * g⁻¹ = c ^ q) : IsCyclic K :=
  isCyclic_of_isVirtuallyCyclic (isVirtuallyCyclic_commensurator hH (fun h ↦ hc (htf c h)) K hK)
    fun v hv ↦ Subtype.ext (htf v (K.subtype.isOfFinOrder hv))

/-- The elements that conjugate some nontrivial power of `c` to a nontrivial power of `c`. -/
private def commensurator {G : Type*} [Group G] (c : G) : Subgroup G where
  carrier := {g | ∃ p q : ℤ, p ≠ 0 ∧ q ≠ 0 ∧ g * c ^ p * g⁻¹ = c ^ q}
  one_mem' := ⟨1, 1, by simp⟩
  mul_mem' := by
    rintro g h ⟨p, q, hp, hq, hg⟩ ⟨p', q', hp', hq', hh⟩
    refine ⟨p' * p, q * q', mul_ne_zero hp' hp, mul_ne_zero hq hq', ?_⟩
    calc g * h * c ^ (p' * p) * (g * h)⁻¹ = g * (h * c ^ p' * h⁻¹) ^ p * g⁻¹ := by
          rw [conj_zpow, zpow_mul]; group
      _ = (g * c ^ p * g⁻¹) ^ q' := by rw [hh, conj_zpow, ← zpow_mul, ← zpow_mul, mul_comm]
      _ = c ^ (q * q') := by rw [hg, zpow_mul]
  inv_mem' := by
    rintro g ⟨p, q, hp, hq, hg⟩
    exact ⟨q, p, hq, hp, by rw [← hg]; group⟩

section BaumslagSolitar

variable {G : Type*} [Group G]

/-- A criterion for a subgroup `BS(1, n)`. -/
lemma exists_baumslagSolitar {x t : G} {n : ℤ} (hx : ∀ k : ℤ, x ^ k = 1 → k = 0)
    (ht : ∀ j k : ℤ, t ^ j = x ^ k → j = 0) (h : t * x * t⁻¹ = x ^ n) :
    ∃ f : BaumslagSolitar 1 n →* G, Function.Injective f := by
  let f : BaumslagSolitar 1 n →* G := PresentedGroup.toGroup (f := ![x, t]) (by
    rintro _ rfl
    simp [h])
  let X : BaumslagSolitar 1 n := .of 0
  let T : BaumslagSolitar 1 n := .of 1
  have hfX : f X = x := by simp [f, X]
  have hfT : f T = t := by simp [f, T]
  have hXT : T * X * T⁻¹ = X ^ n := by
    have := PresentedGroup.one_of_mem (Set.mem_singleton
      (.of 1 * .of 0 ^ (1 : ℤ) * (.of 1)⁻¹ * (.of 0 ^ n)⁻¹ : FreeGroup (Fin 2)))
    simpa [mul_inv_eq_one, X, T, PresentedGroup.of] using this
  have hT (k : ℤ) : T * X ^ k = X ^ (n * k) * T := by
    rw [zpow_mul, ← hXT, conj_zpow]
    group
  have hTi (i : ℕ) (k : ℤ) : T ^ i * X ^ k = X ^ (n ^ i * k) * T ^ i := by
    induction i generalizing k with
    | zero => simp
    | succ i ih => rw [pow_succ, mul_assoc, hT, ← mul_assoc, ih, mul_assoc, ← mul_assoc (n ^ i),
      ← pow_succ]
  have key (y : BaumslagSolitar 1 n) : ∃ (i j : ℕ) (k : ℤ), y = (T ^ i)⁻¹ * X ^ k * T ^ j := by
    let P (y : BaumslagSolitar 1 n) : Prop := ∃ (i j : ℕ) (k : ℤ), y = (T ^ i)⁻¹ * X ^ k * T ^ j
    have hPX (m : ℤ) (y) (hy : P y) : P (X ^ m * y) := by
      obtain ⟨i, j, k, rfl⟩ := hy
      have h : X ^ m * (T ^ i)⁻¹ = (T ^ i)⁻¹ * X ^ (n ^ i * m) := by
        rw [mul_inv_eq_iff_eq_mul, mul_assoc (T ^ i)⁻¹, ← hTi i m, inv_mul_cancel_left]
      exact ⟨i, j, n ^ i * m + k, by simp only [zpow_add, ← mul_assoc, h]⟩
    have hPT (y) (hy : P y) : P (T * y) := by
      obtain ⟨i, j, k, rfl⟩ := hy
      cases i with
      | zero => exact ⟨0, j + 1, n * k, by simp [pow_succ', ← mul_assoc, hT]⟩
      | succ i => exact ⟨i, j, k, by simp [pow_succ, mul_assoc]⟩
    have hPT' (y) (hy : P y) : P (T⁻¹ * y) := by
      obtain ⟨i, j, k, rfl⟩ := hy
      exact ⟨i + 1, j, k, by simp [pow_succ, mul_assoc]⟩
    have hP (z : FreeGroup (Fin 2)) : ∀ y, P y → P (PresentedGroup.mk _ z * y) := by
      induction z using FreeGroup.induction_on with
      | one => simp
      | of i =>
        fin_cases i
        · exact fun y hy ↦ (zpow_one X ▸ hPX 1 y hy : P (X * y))
        · exact hPT
      | inv_of i _ =>
        fin_cases i
        · exact fun y hy ↦ (zpow_neg_one X ▸ hPX (-1) y hy : P (X⁻¹ * y))
        · exact hPT'
      | mul z z' hz hz' =>
        intro y hy
        rw [map_mul, mul_assoc]
        exact hz _ (hz' _ hy)
    obtain ⟨z, rfl⟩ := PresentedGroup.mk_surjective _ y
    simpa using hP z 1 ⟨0, 0, 0, by simp⟩
  refine ⟨f, (injective_iff_map_eq_one f).mpr fun y hy ↦ ?_⟩
  obtain ⟨i, j, k, rfl⟩ := key y
  simp only [map_mul, map_inv, map_pow, map_zpow, hfX, hfT] at hy
  have h₁ : x ^ k = t ^ ((i : ℤ) - j) := by
    rw [zpow_sub, zpow_natCast, zpow_natCast, eq_mul_inv_iff_mul_eq]
    rw [mul_assoc] at hy
    exact (inv_mul_eq_one.mp hy).symm
  have hij := ht _ _ h₁.symm
  rw [hij, zpow_zero] at h₁
  obtain rfl : i = j := by omega
  simp [hx k h₁]

end BaumslagSolitar

namespace IsTreeDist

variable {G : Type*} [Group G] {V : Subgroup G} {d : G → G → ℕ} (hd : IsTreeDist V d)

include hd

private lemma triangle (x y z : G) : d x z ≤ d x y + d y z := by
  have h₁ := hd.four_point x z y y
  have h₂ := hd.mul_left y 1 1
  have h₃ := (hd.eq_zero_iff 1).mpr (one_mem V)
  have h₄ := hd.comm z y
  rw [mul_one] at h₂
  omega

/-- If `g` fixes no vertex, then a conjugate of `g` has an axis through the base vertex. The new
base vertex can be taken between the old one and its image under `g`. -/
private lemma exists_conj {g : G} (hg : ∀ s, s⁻¹ * g * s ∉ V) :
    ∃ s, d 1 (s⁻¹ * g * s * (s⁻¹ * g * s)) = 2 * d 1 (s⁻¹ * g * s) ∧
      ∀ x ∈ V, g⁻¹ * x * g ∈ V → s⁻¹ * x * s ∈ V := by
  obtain ⟨s, hs, hsg⟩ := hd.exists_between 1 g (d 1 g / 2) (by omega)
  have key (x y : G) : d s (x * y) = d 1 (s⁻¹ * x * y) := by
    rw [← hd.mul_left s⁻¹]; simp [mul_assoc]
  refine ⟨s, ?_, fun x hx hxg ↦ ?_⟩
  · have h₀ : d 1 (s⁻¹ * g * s) ≠ 0 := fun h ↦ hg s ((hd.eq_zero_iff _).mp h)
    by_cases h₁ : d 1 (s⁻¹ * g * s) = 1
    · rw [h₁, hd.mul_self _ h₁]
    have e₁ : s⁻¹ * g * s * (s⁻¹ * g * s) = s⁻¹ * (g * g) * s := by group
    rw [e₁]
    rw [← key] at h₀ h₁ ⊢
    rw [← key]
    have h₂ := hd.mul_left g 1 s
    have h₃ := hd.mul_left g s g
    have h₄ := hd.mul_left g 1 g
    have h₅ := hd.mul_left (g * g) 1 s
    have h₆ := hd.mul_left g s (g * s)
    simp only [mul_one, ← mul_assoc] at h₂ h₃ h₄ h₅ h₆
    have h₇ := hd.four_point g (g * g) s (g * s)
    have h₈ := hd.four_point s (g * g) (g * g * s) (g * s)
    have h₉ := hd.triangle s (g * s) (g * g * s)
    simp only [hd.comm g s, hd.comm (g * g) s, hd.comm (g * g) (g * s),
      hd.comm (g * g * s) (g * s)] at *
    omega
  · rw [← hd.eq_zero_iff, ← key]
    rw [← hd.eq_zero_iff] at hx hxg
    have h₁ : d g (x * g) = 0 := by
      rw [← hxg, ← hd.mul_left g⁻¹]; simp [mul_assoc]
    have h₂ := hd.mul_left x 1 s
    have h₃ := hd.mul_left x s g
    have h₄ := hd.triangle 1 x (x * s)
    have h₅ := hd.triangle (x * s) (x * g) g
    have h₆ := hd.four_point s (x * s) 1 g
    simp only [mul_one, hd.comm s 1, hd.comm (x * s) 1, hd.comm (x * g) g] at *
    omega

/-- A criterion for `w` to be hyperbolic. -/
private lemma zpow_notMem {w : G} (hw : d 1 w < d 1 (w * w)) {j : ℤ} (hj : j ≠ 0) : w ^ j ∉ V := by
  have h (n : ℕ) : d 1 (w ^ (n + 1)) < d 1 (w ^ (n + 2)) ∧ d 1 w < d 1 (w ^ (n + 2)) := by
    induction n with
    | zero => simpa [pow_two] using hw
    | succ n ih =>
      have h₁ := hd.four_point 1 (w ^ (n + 2)) w (w ^ (n + 3))
      have h₂ := hd.mul_left w 1 (w ^ (n + 1))
      have h₃ := hd.mul_left w 1 (w ^ (n + 2))
      have h₄ := hd.mul_left (w ^ (n + 2)) 1 w
      rw [mul_one, ← pow_succ'] at h₂ h₃
      rw [mul_one, ← pow_succ] at h₄
      rw [hd.comm (w ^ (n + 2)) w] at h₁
      simp only [add_assoc, Nat.reduceAdd] at *
      omega
  have hpos (n : ℕ) : w ^ (n + 1) ∉ V := by
    rw [← hd.eq_zero_iff]
    cases n with
    | zero =>
      have := hd.triangle 1 w (w * w)
      have := hd.mul_left w 1 w
      simp only [mul_one, zero_add, pow_one] at *
      omega
    | succ n =>
      have := (h n).1
      simp only [add_assoc, Nat.reduceAdd] at *
      omega
  obtain ⟨n, rfl | rfl⟩ := j.eq_nat_or_neg <;> obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero
    (n := n) (by simpa using hj)
  · exact_mod_cast hpos m
  · rw [zpow_neg, inv_mem_iff]
    exact_mod_cast hpos m

/-- If `x` fixes the base vertex `v` and `v` lies between `g⁻¹ v` and `g v`, but `x` fixes neither
of these, then the product of the two conjugates of `x` by `g⁻¹` and `g` is hyperbolic. -/
private lemma lt_of_conj {g x : G} (hg : d 1 (g * g) = 2 * d 1 g) (hx : x ∈ V)
    (h₁ : g⁻¹ * x * g ∉ V) (h₂ : g * x * g⁻¹ ∉ V) :
    let w := g⁻¹ * x * g * (g * x * g⁻¹)
    d 1 w < d 1 (w * w) := by
  intro w
  -- `S y z` means that the paths from `v` to `y v` and `z v` have the same first edge.
  let S (y z : G) : Prop := d y z < d 1 y + d 1 z
  have symm {y z} (h : S y z) : S z y := by
    have := hd.comm y z
    simp only [S] at *
    omega
  have trans {y z u} (h : S y z) (h' : S z u) : S y u := by
    have := hd.four_point y u z 1
    simp only [S, hd.comm u, hd.comm y 1, hd.comm z 1] at *
    omega
  have hinv (y : G) : d 1 y⁻¹ = d 1 y := by
    rw [← hd.mul_left y, mul_one, mul_inv_cancel, hd.comm]
  have hS {g x : G} (hx : x ∈ V) (h : g * x * g⁻¹ ∉ V) : S (g * x * g⁻¹) g := by
    have h₁ := hd.triangle (g * x * g⁻¹) (g * x) g
    have h₂ := hd.mul_left (g * x * g⁻¹) 1 g
    have h₃ := hd.mul_left g 1 x
    rw [mul_one, inv_mul_cancel_right] at h₂
    rw [mul_one, hd.comm] at h₃
    rw [← hd.eq_zero_iff] at hx h
    simp only [S]
    omega
  have hS' {g x : G} (hx : x ∈ V) (h : g * x * g⁻¹ ∉ V) : S (g * x * g⁻¹)⁻¹ g := by
    have : (g * x * g⁻¹)⁻¹ = g * x⁻¹ * g⁻¹ := by group
    rw [this]
    exact hS (inv_mem hx) (by rwa [← this, inv_mem_iff])
  have hgg : ¬S g⁻¹ g := by
    have := hd.mul_left g g⁻¹ g
    rw [mul_inv_cancel] at this
    simp only [S, hinv]
    omega
  set y := g⁻¹ * x * g
  set z := g * x * g⁻¹
  have hy : S y g⁻¹ := by
    have := hS (g := g⁻¹) hx (by rwa [inv_inv])
    rwa [inv_inv] at this
  have hy' : S y⁻¹ g⁻¹ := by
    have := hS' (g := g⁻¹) hx (by rwa [inv_inv])
    rwa [inv_inv] at this
  have hz : S z g := hS hx h₂
  have hz' : S z⁻¹ g := hS' hx h₂
  have hyz : ¬S y⁻¹ z := fun h ↦ hgg (trans (symm hy') (trans h hz))
  rw [← hd.eq_zero_iff] at h₁ h₂
  have e₁ := hd.mul_left y y⁻¹ z
  have e₂ := hd.mul_left y z 1
  have e₃ := hd.mul_left z⁻¹ y⁻¹ 1
  have e₄ := hd.mul_left w w⁻¹ w
  have e₅ : z⁻¹ * y⁻¹ = w⁻¹ := (mul_inv_rev y z).symm
  rw [mul_inv_cancel] at e₁ e₄
  rw [mul_one, hd.comm z] at e₂
  rw [mul_one, e₅, hd.comm y⁻¹] at e₃
  change d 1 w = _ at e₁
  change d w y = _ at e₂
  have hw : S w y := by simp only [S, hinv] at *; omega
  have hw' : S w⁻¹ z⁻¹ := by simp only [S, hinv] at *; omega
  have hww : ¬S w⁻¹ w :=
    fun h ↦ hgg (trans (trans (symm hy) (trans (symm hw) (symm h))) (trans hw' hz'))
  simp only [S, hinv] at *
  omega

end IsTreeDist

/-- `pre:elliptic-commensurator`, for HNN extensions. An element `g` that lies in no conjugate of
the vertex group acts hyperbolically on the Bass–Serre tree. If `g` conjugates a power of an
elliptic element `a` to a power of `a`, then there is a Baumslag–Solitar subgroup. -/
theorem not_bsFree_of_commensurates {A B : Subgroup H} (φ : A ≃* B) (hH : IsHyperbolic H)
    (htf : ∀ h : H, IsOfFinOrder h → h = 1) {a : H} (ha : a ≠ 1) {g : HNNExtension H A B φ}
    (hg : ∀ x h, x * g * x⁻¹ ≠ HNNExtension.of h) {p q : ℤ} (hp : p ≠ 0) (hq : q ≠ 0)
    (h : g * HNNExtension.of a ^ p * g⁻¹ = HNNExtension.of a ^ q) :
    ¬BSFree (HNNExtension H A B φ) := by
  obtain ⟨d, hd⟩ := exists_isTreeDist φ
  set V := (HNNExtension.of : H →* HNNExtension H A B φ).range
  have hof (b : H) : (HNNExtension.of b : HNNExtension H A B φ) ∈ V := ⟨b, rfl⟩
  -- Move the base vertex to the axis of `g`.
  obtain ⟨s, hgs, hs⟩ := hd.exists_conj (g := g) fun s ⟨b, hb⟩ ↦ hg s⁻¹ b (by simpa using hb.symm)
  obtain ⟨b, hb⟩ := hs (HNNExtension.of (a ^ q)) (hof _)
    ⟨a ^ p, by rw [map_zpow, map_zpow, ← h]; group⟩
  set g' := s⁻¹ * g * s
  have hb₁ : b ≠ 1 := by
    rintro rfl
    refine hq (by_contra fun hq ↦ ha (htf a (isOfFinOrder_iff_zpow_eq_one.mpr ⟨q, hq, ?_⟩)))
    apply HNNExtension.of_injective φ
    have : HNNExtension.of (a ^ q) = s * (s⁻¹ * HNNExtension.of (a ^ q) * s) * s⁻¹ := by group
    rw [this, ← hb]
    simp
  have hgb : g' * HNNExtension.of b ^ p * g'⁻¹ = HNNExtension.of b ^ q := by
    have hconj (y : HNNExtension H A B φ) (m : ℤ) : (s⁻¹ * y * s) ^ m = s⁻¹ * y ^ m * s := by
      simpa using conj_zpow (i := m) (a := s⁻¹) (b := y)
    rw [hb, map_zpow, hconj, hconj, ← zpow_mul, mul_comm q p, zpow_mul, ← h, conj_zpow]
    simp only [g']
    group
  -- The elements of `H` that commensurate `b` form a cyclic group `⟨x⟩`.
  let K : Subgroup H := (commensurator (HNNExtension.of b)).comap (HNNExtension.of (φ := φ))
  obtain ⟨⟨x, hxK⟩, hx⟩ := (isCyclic_commensurator hH htf hb₁ K fun k hk ↦ by
    obtain ⟨p, q, hp, hq, h⟩ := hk
    exact ⟨p, q, hp, hq, HNNExtension.of_injective φ (by simpa using h)⟩)
  replace hx (y) (hy : y ∈ V) (hy' : y ∈ commensurator (HNNExtension.of (φ := φ) b)) :
      ∃ n : ℤ, HNNExtension.of x ^ n = y := by
    obtain ⟨k, rfl⟩ := hy
    obtain ⟨n, hn⟩ := hx ⟨k, hy'⟩
    exact ⟨n, by rw [← map_zpow]; exact congrArg (fun k : K ↦ HNNExtension.of (k : H)) hn⟩
  obtain ⟨r, hr⟩ := hx _ (hof b) ⟨1, 1, one_ne_zero, one_ne_zero, by simp⟩
  have hx₁ (k : ℤ) (hk : (HNNExtension.of x : HNNExtension H A B φ) ^ k = 1) : k = 0 := by
    by_contra hk₀
    rw [← map_zpow, ← map_one (HNNExtension.of (φ := φ))] at hk
    rw [htf x (isOfFinOrder_iff_zpow_eq_one.mpr ⟨k, hk₀, HNNExtension.of_injective φ hk⟩),
      map_one, one_zpow, ← map_one (HNNExtension.of (φ := φ))] at hr
    exact hb₁ (HNNExtension.of_injective φ hr).symm
  set X : HNNExtension H A B φ := HNNExtension.of x
  have hr₀ : r ≠ 0 := by
    rintro rfl
    rw [zpow_zero, ← map_one (HNNExtension.of (φ := φ))] at hr
    exact hb₁ (HNNExtension.of_injective φ hr).symm
  have hinf {w} (hw : d 1 w < d 1 (w * w)) (j k : ℤ) (hjk : w ^ j = X ^ k) : j = 0 := by
    by_contra hj
    exact hd.zpow_notMem hw hj (hjk ▸ zpow_mem (hof x) k)
  have hg' : g' ∈ commensurator (HNNExtension.of (φ := φ) b) := ⟨p, q, hp, hq, hgb⟩
  have hgg : d 1 g' < d 1 (g' * g') := by
    have : d 1 g' ≠ 0 := fun h ↦ by
      obtain ⟨k, hk⟩ := (hd.eq_zero_iff _).mp h
      exact hg s⁻¹ k (by simpa using hk.symm)
    omega
  have hn₀ {t : HNNExtension H A B φ} {n : ℤ} (h : t * X * t⁻¹ = X ^ n) : n ≠ 0 := by
    rintro rfl
    rw [zpow_zero, conj_eq_one_iff] at h
    exact one_ne_zero (hx₁ 1 (by simpa using h))
  intro hBS
  by_cases h₁ : g'⁻¹ * X * g' ∈ V
  · obtain ⟨n, hn⟩ := hx _ h₁ (mul_mem (mul_mem (inv_mem hg') hxK) hg')
    have hn' : g'⁻¹ * X * g'⁻¹⁻¹ = X ^ n := by rw [hn, inv_inv]
    refine hBS 1 n one_ne_zero (hn₀ hn') (exists_baumslagSolitar hx₁ (fun j k hjk ↦ ?_) hn')
    exact neg_eq_zero.mp (hinf hgg (-j) k (by rw [← hjk, zpow_neg, inv_zpow]))
  by_cases h₂ : g' * X * g'⁻¹ ∈ V
  · obtain ⟨n, hn⟩ := hx _ h₂ (mul_mem (mul_mem hg' hxK) (inv_mem hg'))
    exact hBS 1 n one_ne_zero (hn₀ hn.symm) (exists_baumslagSolitar hx₁ (hinf hgg) hn.symm)
  have hlt := hd.lt_of_conj hgs (hof x) h₁ h₂
  have hPQ : g' * X ^ (r * p) * g'⁻¹ = X ^ (r * q) := by rw [zpow_mul, zpow_mul, hr, hgb]
  have hrp := mul_ne_zero hr₀ hp
  have hrq := mul_ne_zero hr₀ hq
  generalize r * p = P at *
  generalize r * q = Q at *
  have e₁ : X ^ (P * Q) = (g'⁻¹ * X * g') ^ (Q * Q) := by
    have h₃ : (g'⁻¹ * X * g') ^ (Q * Q) = g'⁻¹ * X ^ (Q * Q) * g' := by
      simpa using conj_zpow (i := Q * Q) (a := g'⁻¹) (b := X)
    rw [h₃, zpow_mul X Q Q, ← hPQ, conj_zpow, ← zpow_mul]
    group
  have e₂ : X ^ (P * Q) = (g' * X * g'⁻¹) ^ (P * P) := by
    rw [conj_zpow, zpow_mul X P P, ← conj_zpow, hPQ, ← zpow_mul, mul_comm]
  have hcomm : Commute (g'⁻¹ * X * g' * (g' * X * g'⁻¹)) (X ^ (P * Q)) := by
    refine Commute.mul_left ?_ ?_
    · rw [e₁]
      exact Commute.self_zpow _ _
    · rw [e₂]
      exact Commute.self_zpow _ _
  refine hBS 1 1 one_ne_zero one_ne_zero (exists_baumslagSolitar (x := X ^ (P * Q))
    (fun k hk ↦ ?_) (fun j k hjk ↦ hinf hlt j (P * Q * k) (by rw [zpow_mul X (P * Q), ← hjk])) ?_)
  · simpa [hrp, hrq] using hx₁ (P * Q * k) (by rw [zpow_mul X (P * Q), hk])
  · rw [hcomm.eq, mul_inv_cancel_right, zpow_one]

end Gersten
