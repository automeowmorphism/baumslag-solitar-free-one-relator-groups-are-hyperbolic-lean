module

public import Gersten.System.Basic
public import Gersten.Annulus.Trajectory
import Gersten.Current.Sum
import Gersten.Pre.Commensurator
import Gersten.System.Atoms
import Mathlib.Order.Filter.AtTopBot.Interval

/-!
# A stationary current

This file proves `stat:no-atoms` and the part of `stat:stationary` that we use. The bounded
trajectory of currents is replaced by one current `μ` without atoms that is induced by one current
`ν` in two ways.
-/

@[expose] public section

open MeasureTheory Filter Topology
open scoped ENNReal NNReal Pointwise

namespace Gersten

variable {ι : Type*} [Finite ι] [DecidableEq ι]

/-- The current `μ` is preserved by conjugation by `t`: both embeddings of the overlap in the edge
group induce it from the same current `ν`. -/
structure IsStationary {G : Type*} [Group G] (f : FreeGroup ι →* G) (t : G) (μ : Current ι) :
    Prop where
  mass_ne_zero : μ.mass ≠ 0
  isLine : μ.IsLine
  measure_singleton p : μ.toMeasure {p} = 0
  exists_eq_map : ∃ (k : ℕ) (i j : FreeGroup (Fin k) →* FreeGroup ι) (hi : Function.Injective i)
    (hj : Function.Injective j) (ν : Current (Fin k)), (∀ x, f (i x) = t * f (j x) * t⁻¹) ∧
      ν.map i hi = μ ∧ ν.map j hj = μ

variable {H : Type*} [Group H] {A B : Subgroup H} {φ : A ≃* B}

/-- The edge group of the HNN extension, in the coordinates of its basis. -/
def edgeHom (φ : A ≃* B) (e : FreeGroup ι ≃* A) : FreeGroup ι →* HNNExtension H A B φ :=
  HNNExtension.of.comp (edge φ e true)

omit [Finite ι] [DecidableEq ι] in
private lemma of_edge_false (φ : A ≃* B) (e : FreeGroup ι ≃* A) (c : FreeGroup ι) :
    (HNNExtension.of (edge φ e false c) : HNNExtension H A B φ) =
      HNNExtension.t * edgeHom φ e c * HNNExtension.t⁻¹ := HNNExtension.equiv_eq_conj (e c)

/-- `stat:no-atoms` -/
theorem IsTrajectory.measure_singleton {e : FreeGroup ι ≃* A} {D C μ ε d}
    (hR : IsRestricted A B φ) (hBS : BSFree (HNNExtension H A B φ))
    (h : IsTrajectory φ e D C μ ε d) (s : ℤ) (p : Flow ι × Flow ι) :
    (μ s).toMeasure {p} = 0 := by
  by_contra hp
  have hline s {p} (hp : (μ s).toMeasure {p} ≠ 0) : Flow.IsLine p := by
    by_contra hl
    exact hp (measure_mono_null (Set.singleton_subset_iff.mpr hl)
      (ae_iff.mp (h.transition s).isLine.1))
  choose Ω hΩ hnext using fun ε δ (d : H) ↦ exists_next_atom hR e ε δ d
  -- a sequence of matched atoms
  have hex (n : ℕ) (x : {p // (μ (s + n)).toMeasure {p} ≠ 0}) :
      ∃ y : {p // (μ (s + (n + 1 : ℕ))).toMeasure {p} ≠ 0},
        (∃ a, IsLink φ e (ε (s + n)) (ε (s + (n + 1 : ℕ))) a x.1.1 y.1.1) ∧
          ((∃ g : FreeGroup ι, g • x.1.1 ∈ Ω (ε (s + n)) (ε (s + (n + 1 : ℕ))) (d (s + n))) ∨
            (∃ g : FreeGroup ι, g • y.1.1 ∈ Ω (ε (s + n)) (ε (s + (n + 1 : ℕ))) (d (s + n))) ∨
              (μ (s + n)).toMeasure {x.1} = (μ (s + (n + 1 : ℕ))).toMeasure {y.1}) := by
    obtain ⟨Ω', -, h'⟩ := exists_finite_atoms (ι := ι) C x.2
    have hrat := (h' _ x.1 (h.mass_le _) (hline _ x.2) le_rfl).1
    rw [Nat.cast_succ, ← add_assoc]
    obtain ⟨y, hy, hy'⟩ := hnext _ _ _ _ _ (h.transition (s + n)) (h.essential _)
      (h.eq_one_or_isCyclic _) x.1 x.2 hrat
    exact ⟨⟨y, hy⟩, hy'⟩
  choose next hlink hmass using hex
  let x (n : ℕ) : {p // (μ (s + n)).toMeasure {p} ≠ 0} :=
    n.rec ⟨p, by simpa using hp⟩ fun n x ↦ next n x
  replace hlink n := hlink n (x n)
  replace hmass n := hmass n (x n)
  choose a ha using hlink
  -- it suffices to find infinitely many ends in finitely many orbits
  suffices h : ∃ Ω : Set (Flow ι), Ω.Finite ∧
      {n | ∃ g : FreeGroup ι, g • (x n).1.1 ∈ Ω}.Infinite by
    obtain ⟨Ω, hΩ, hinf⟩ := h
    choose! g hg using fun n (hn : n ∈ {n | ∃ g : FreeGroup ι, g • (x n).1.1 ∈ Ω}) ↦ hn
    obtain ⟨i, -, j, -, hij, heq⟩ := hinf.exists_lt_map_eq_of_mapsTo
      (f := fun n ↦ (g n • (x n).1.1, ε (s + n))) (t := Ω ×ˢ Set.univ)
      (fun n hn ↦ ⟨hg n hn, trivial⟩) (hΩ.prod Set.finite_univ)
    refine not_bsFree_of_isLink hR (e := e) (ε := fun n ↦ ε (s + n)) (ξ := fun n ↦ (x n).1.1) ha
      hij (congrArg Prod.snd heq) (q := (g i)⁻¹ * g j) ?_ hBS
    rw [mul_smul, inv_smul_eq_iff]
    exact (congrArg Prod.fst heq).symm
  let Ω' : Set (Flow ι) := ⋃ (ε) (δ) (a ∈ D), Ω ε δ a
  have hΩ' : Ω'.Finite := Set.finite_iUnion fun ε ↦ Set.finite_iUnion fun δ ↦
    D.finite_toSet.biUnion fun a _ ↦ hΩ ε δ a
  have hsub ε δ s : Ω ε δ (d s) ⊆ Ω' := fun ξ hξ ↦
    Set.mem_iUnion₂.mpr ⟨ε, δ, Set.mem_biUnion (h.mem s) hξ⟩
  by_cases hinf : {n | ∃ g : FreeGroup ι, g • (x n).1.1 ∈ Ω'}.Infinite
  · exact ⟨Ω', hΩ', hinf⟩
  -- otherwise the masses of the atoms are eventually constant
  obtain ⟨N, hN⟩ := (Set.not_infinite.mp hinf).bddAbove
  have hconst (n : ℕ) : (μ (s + (N + 1 + n : ℕ))).toMeasure {(x (N + 1 + n)).1} =
      (μ (s + (N + 1 : ℕ))).toMeasure {(x (N + 1)).1} := by
    induction n with
    | zero => rfl
    | succ n ih =>
      rcases hmass (N + 1 + n) with ⟨g, hg⟩ | ⟨g, hg⟩ | hm
      · have := hN ⟨g, hsub _ _ _ hg⟩
        omega
      · have : N + 1 + n + 1 ≤ N := hN ⟨g, hsub _ _ _ hg⟩
        omega
      · exact hm.symm.trans ih
  obtain ⟨Ω'', hΩ'', hatom⟩ := exists_finite_atoms (ι := ι) C (x (N + 1)).2
  refine ⟨Ω'', hΩ'', (Set.infinite_range_of_injective (add_right_injective (N + 1))).mono ?_⟩
  rintro _ ⟨n, rfl⟩
  exact (hatom _ _ (h.mass_le _) (hline _ (x (N + 1 + n)).2) (hconst n).ge).2

/-- The averages of a bounded sequence of currents that are matched one after the other have a limit
that is matched with itself. -/
private lemma exists_average {k : ℕ} {θ₀ θ₁ : FreeGroup (Fin k) →* FreeGroup ι}
    (hθ₀ : Function.Injective θ₀) (hθ₁ : Function.Injective θ₁) {ν : ℤ → Current (Fin k)}
    {μ : ℤ → Current ι} {C : ℝ≥0} (hμ : ∀ s, (μ s).mass ≤ C) (h0 : (μ 0).mass ≠ 0)
    (hν : ∀ s, (ν s).IsLine) (h₀ : ∀ s, (ν s).map θ₀ hθ₀ = μ s)
    (h₁ : ∀ s, (ν s).map θ₁ hθ₁ = μ (s + 1)) :
    ∃ ρ : Current (Fin k), ρ.IsLine ∧ ρ.mass ≠ 0 ∧ ρ.map θ₀ hθ₀ = ρ.map θ₁ hθ₁ := by
  obtain ⟨C₀, hC₀⟩ := Current.exists_mass_map_le hθ₀
  replace hC₀ s : (μ s).mass ≤ C₀ * (ν s).mass := h₀ s ▸ (hC₀ (ν s)).1
  have hν0 : (ν 0).mass ≠ 0 := fun h ↦ h0 (by simpa [h] using hC₀ 0)
  let I (n : ℕ) : Finset ℤ := Finset.Icc (-n) n
  let a (n : ℕ) : ℝ≥0∞ := ∑ s ∈ I n, (ν s).mass
  have ha n : (ν 0).mass ≤ a n :=
    Finset.single_le_sum (f := fun s ↦ (ν s).mass) (fun _ _ ↦ zero_le) (by simp [I])
  have ha0 n : a n ≠ 0 := fun h ↦ hν0 (nonpos_iff_eq_zero.mp (h ▸ ha n))
  have hat n : a n ≠ ∞ := (ENNReal.sum_lt_top.mpr fun s _ ↦ (ν s).mass_lt_top).ne
  let r (n : ℕ) : ℝ≥0 := (a n).toNNReal⁻¹
  have hr n : (r n : ℝ≥0∞) = (a n)⁻¹ := by
    rw [ENNReal.coe_inv (ENNReal.toNNReal_ne_zero.mpr ⟨ha0 n, hat n⟩), ENNReal.coe_toNNReal (hat n)]
  let S (n : ℕ) : Current (Fin k) := (Current.sum (I n) ν).smul (r n)
  have hS n : (S n).mass = 1 := by
    rw [Current.mass_smul, Current.mass, Current.sum_apply, hr]
    exact ENNReal.inv_mul_cancel (ha0 n) (hat n)
  let u : Ultrafilter ℕ := hyperfilter ℕ
  obtain ⟨ρ, hρ⟩ := Current.exists_tendsTo u S (C := 1) (.of_forall fun n ↦ by simp [hS])
  refine ⟨ρ, hρ.isLine (.of_forall fun n ↦ (Current.isLine_sum _ fun s _ ↦ hν s).smul _), ?_, ?_⟩
  · have := hρ.mass
    simp only [hS] at this
    exact tendsto_nhds_unique this tendsto_const_nhds ▸ one_ne_zero
  -- the difference of the two images of `S n` tends to zero
  let err (n : ℕ) : ℝ≥0∞ := (a n)⁻¹ * ((μ (n + 1)).mass + (μ (-n)).mass)
  have herr : Tendsto err atTop (𝓝 0) := by
    by_cases hsum : ∑' s, (ν s).mass = ∞
    · have h1 : Tendsto a atTop (𝓝 ∞) :=
        hsum ▸ CompleteLattice.summable.hasSum.comp Finset.tendsto_Icc_neg
      have h2 : Tendsto (fun n ↦ (a n)⁻¹ * (C + C : ℝ≥0∞)) atTop (𝓝 0) := by
        simpa using ENNReal.Tendsto.mul_const (tendsto_inv_iff.mpr h1)
          (.inr (by simp : (C + C : ℝ≥0∞) ≠ ∞))
      refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds h2 (fun _ ↦ zero_le)
        fun n ↦ ?_
      exact mul_le_mul_right (add_le_add (hμ _) (hμ _)) _
    · have h1 := ENNReal.tendsto_cofinite_zero_of_tsum_ne_top hsum
      have h2 : Tendsto (fun n : ℕ ↦ (ν (n + 1)).mass) atTop (𝓝 0) :=
        h1.comp (Nat.cofinite_eq_atTop ▸ Function.Injective.tendsto_cofinite
          (f := fun n : ℕ ↦ (n + 1 : ℤ)) fun m n h ↦ by simpa using h)
      have h3 : Tendsto (fun n : ℕ ↦ (ν (-n)).mass) atTop (𝓝 0) :=
        h1.comp (Nat.cofinite_eq_atTop ▸ Function.Injective.tendsto_cofinite
          (f := fun n : ℕ ↦ (-n : ℤ)) fun m n h ↦ by simpa using h)
      have h4 : Tendsto (fun n : ℕ ↦ (ν 0).mass⁻¹ * (C₀ * ((ν (n + 1)).mass + (ν (-n)).mass)))
          atTop (𝓝 0) := by
        simpa using ENNReal.Tendsto.const_mul (ENNReal.Tendsto.const_mul (h2.add h3)
          (.inr (ENNReal.coe_ne_top (r := C₀)))) (.inr (ENNReal.inv_ne_top.mpr hν0))
      refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds h4 (fun _ ↦ zero_le)
        fun n ↦ ?_
      rw [mul_add (C₀ : ℝ≥0∞)]
      exact mul_le_mul' (ENNReal.inv_le_inv.mpr (ha n)) (add_le_add (hC₀ _) (hC₀ _))
  have htel (f : ℤ → ℝ≥0∞) (n : ℕ) :
      ∑ s ∈ I n, f (s + 1) + f (-n) = ∑ s ∈ I n, f s + f (n + 1) := by
    have h1 : ∑ s ∈ I n, f (s + 1) = ∑ s ∈ Finset.Icc (-n + 1 : ℤ) (n + 1), f s := by
      rw [← Finset.map_add_right_Icc, Finset.sum_map]
      rfl
    have h2 := Finset.insert_Icc_add_one_left_eq_Icc (a := (-n : ℤ)) (b := n + 1) (by omega)
    have h3 := Finset.insert_Icc_right_eq_Icc_add_one (a := (-n : ℤ)) (b := n) (by omega)
    rw [h1, add_comm, ← Finset.sum_insert (by simp), h2, ← h3, Finset.sum_insert (by simp),
      add_comm]
  have h0 : Current.TendsTo (fun n ↦ (Current.sum (I n) μ).smul (r n)) u (ρ.map θ₀ hθ₀) :=
    (hρ.map hθ₀).congr (.of_forall fun n ↦ by simp only [S, Current.map_smul', Current.map_sum, h₀])
  have h1 : Current.TendsTo (fun n ↦ (Current.sum (I n) fun s ↦ μ (s + 1)).smul (r n)) u
      (ρ.map θ₁ hθ₁) :=
    (hρ.map hθ₁).congr (.of_forall fun n ↦ by simp only [S, Current.map_smul', Current.map_sum, h₁])
  refine Current.ext_of_isClopen fun v K hK hKv ↦ ?_
  have hle s : (μ s).toMeasure K ≤ (μ s).mass :=
    (measure_mono hKv).trans_eq ((μ s).measure_through v)
  have happ (η : ℤ → Current ι) n : ((Current.sum (I n) η).smul (r n)).toMeasure K =
      (a n)⁻¹ * ∑ s ∈ I n, (η s).toMeasure K := by
    rw [← hr, ← Current.sum_apply]
    rfl
  have h0 := h0 v K hK hKv
  have h1 := h1 v K hK hKv
  have herr := herr.mono_left Nat.hyperfilter_le_atTop
  simp only [happ] at h0 h1
  refine le_antisymm (le_of_tendsto_of_tendsto' h0 (by simpa using h1.add herr) fun n ↦ ?_)
    (le_of_tendsto_of_tendsto' h1 (by simpa using h0.add herr) fun n ↦ ?_)
  · rw [← mul_add]
    refine mul_le_mul_right (le_self_add.trans ((htel (fun s ↦ (μ s).toMeasure K) n).ge.trans ?_)) _
    exact add_le_add_right ((hle _).trans le_add_self) _
  · rw [← mul_add]
    refine mul_le_mul_right (le_self_add.trans ((htel (fun s ↦ (μ s).toMeasure K) n).le.trans ?_)) _
    exact add_le_add_right ((hle _).trans le_self_add) _

/-- An atomless transition does not have a cyclic group, because the limit set of a cyclic group is
countable. -/
private lemma not_isCyclic {e : FreeGroup ι ≃* A} {ε δ : Bool} {d : H} {μ μ' : Current ι}
    (h : IsTransition φ e ε δ d μ μ') (h0 : μ.mass ≠ 0) (hμ : ∀ p, μ.toMeasure {p} = 0) :
    ¬IsCyclic ↥((edge φ e ε).range ⊓ MulAut.conj d • (edge φ e (!δ)).range) := by
  intro hc
  obtain ⟨k, θ₀, θ₁, hθ, ν, hν, rfl, -⟩ := h
  have := hθ.isCyclic_range hc
  let Z : Set (Flow ι × Flow ι) := {ξ | ξ.IsRational} ×ˢ {ξ | ξ.IsRational}
  have hZ : Z.Countable := Flow.countable_setOf_isRational.prod Flow.countable_setOf_isRational
  have hrat (g : FreeGroup ι) {ξ : Flow (Fin k)} (hξ : ξ.IsEnd) :
      (g • Flow.map θ₀ hθ.injective_left ξ).IsRational := by
    obtain ⟨h1, r, hr, h2⟩ := Flow.isRational_of_mem_limitSet (E := θ₀.range)
      (Flow.limitSet_range hθ.injective_left ▸ Set.mem_image_of_mem _ hξ)
    refine ⟨Flow.isEnd_smul.mpr h1, g * r * g⁻¹, by simpa using hr, ?_⟩
    rw [smul_smul, inv_mul_cancel_right, mul_smul, h2]
  have hae : ∀ᵐ p ∂(ν.map θ₀ hθ.injective_left).toMeasure, p ∈ Z := by
    refine (Measure.ae_sum_iff' hZ.measurableSet).mpr fun c ↦
      (ae_map_iff ?_ hZ.measurableSet).mpr ?_
    · exact (((Flow.continuous_map hθ.injective_left).prodMap
        (Flow.continuous_map hθ.injective_left)).const_smul c.out).aemeasurable
    · exact hν.mono fun p hp ↦ ⟨hrat _ hp.1, hrat _ hp.2.1⟩
  have h1 : (ν.map θ₀ hθ.injective_left).toMeasure Z = 0 := by
    rw [← Set.biUnion_of_singleton Z]
    exact (measure_biUnion_null_iff hZ).mpr fun p _ ↦ hμ p
  have h2 : (ν.map θ₀ hθ.injective_left).toMeasure Set.univ = 0 := by
    rw [← Set.union_compl_self Z]
    exact measure_union_null h1 hae
  exact h0 (measure_mono_null (Set.subset_univ _) h2)

/-- `stat:stationary`, in the form that we use. -/
theorem IsTrajectory.exists_isStationary {e : FreeGroup ι ≃* A} {D C μ ε d}
    (hR : IsRestricted A B φ) (hBS : BSFree (HNNExtension H A B φ))
    (h : IsTrajectory φ e D C μ ε d) :
    ∃ μ, IsStationary (edgeHom φ e) (HNNExtension.t : HNNExtension H A B φ) μ := by
  have hd s : d s = 1 := (h.eq_one_or_isCyclic s).resolve_right
    (not_isCyclic (h.transition s) (h.mass_ne_zero s) (h.measure_singleton hR hBS s))
  have hε s : ε s = ε (s + 1) := by
    by_contra hne
    exact h.essential s hne (hd s ▸ one_mem _)
  have hε0 s : ε s = ε 0 := by
    induction s using Int.induction_on with
    | zero => rfl
    | succ s ih => rw [← hε, ih]
    | pred s ih => rw [hε, sub_add_cancel, ih]
  have ht s : IsTransition φ e (ε 0) (ε 0) 1 (μ s) (μ (s + 1)) := by
    simpa only [hd, hε0] using h.transition s
  obtain ⟨k, θ₀, θ₁, hθ, -⟩ := ht 0
  choose ν hν h₀ h₁ using fun s ↦ (ht s).exists_eq hθ
  obtain ⟨ρ, hρ, hρ0, heq⟩ := exists_average hθ.injective_left hθ.injective_right h.mass_le
    (h.mass_ne_zero 0) hν h₀ h₁
  have hmass : (ρ.map θ₀ hθ.injective_left).mass ≠ 0 := by
    obtain ⟨C, hC⟩ := Current.exists_mass_map_le hθ.injective_left
    exact fun h ↦ hρ0 (by simpa [h] using (hC ρ).2)
  -- the constant trajectory
  have hconst : IsTrajectory φ e {1} (ρ.map θ₀ hθ.injective_left).mass.toNNReal
      (fun _ ↦ ρ.map θ₀ hθ.injective_left) (fun _ ↦ ε 0) (fun _ ↦ 1) :=
    ⟨fun _ ↦ hmass, fun _ ↦ (ENNReal.coe_toNNReal (Current.mass_lt_top _).ne).ge,
      fun _ ↦ Finset.mem_singleton_self 1, fun _ h ↦ (h rfl).elim, fun _ ↦ .inl rfl,
      fun _ ↦ ⟨k, θ₀, θ₁, hθ, ρ, hρ, rfl, heq.symm⟩⟩
  refine ⟨ρ.map θ₀ hθ.injective_left, hmass, (Current.isLine_map _ _).mpr hρ,
    hconst.measure_singleton hR hBS 0, ?_⟩
  obtain hε | hε : ε 0 = false ∨ ε 0 = true := by simp
  · refine ⟨k, θ₁, θ₀, hθ.injective_right, hθ.injective_left, ρ, fun x ↦ ?_, heq.symm, rfl⟩
    rw [← of_edge_false, edgeHom, MonoidHom.comp_apply]
    simpa [hε] using congrArg HNNExtension.of (hθ.eq x).symm
  · refine ⟨k, θ₀, θ₁, hθ.injective_left, hθ.injective_right, ρ, fun x ↦ ?_, rfl, heq.symm⟩
    rw [← of_edge_false, edgeHom, MonoidHom.comp_apply]
    simpa [hε] using congrArg HNNExtension.of (hθ.eq x)

omit [Finite ι] [DecidableEq ι] in
/-- The edge group and the stable letter of the HNN extension satisfy our assumptions. -/
theorem IsRestricted.exists_isSystem (e : FreeGroup ι ≃* A) (hR : IsRestricted A B φ)
    (hBS : BSFree (HNNExtension H A B φ)) :
    ∃ height, IsSystem (edgeHom φ e) (HNNExtension.t : HNNExtension H A B φ) height := by
  let height : HNNExtension H A B φ →* Multiplicative ℤ := HNNExtension.lift 1 (.ofAdd 1) (by simp)
  have hinj := HNNExtension.of_injective (φ := φ)
  have hA (c : FreeGroup ι) : edge φ e false c ∈ A ↔ ∃ c', edge φ e true c' = edge φ e false c := by
    rw [← MonoidHom.mem_range, range_edge_true]
  have hB (c : FreeGroup ι) : edge φ e true c ∈ B ↔ ∃ c', edge φ e false c' = edge φ e true c := by
    rw [← MonoidHom.mem_range, range_edge_false]
  refine ⟨height, hinj.comp (edge_injective φ e true), fun x ↦ ?_, HNNExtension.lift_t .., ?_, ?_,
    fun {c} hc {v} hv {m n} hm hn heq ↦ ?_⟩
  · exact HNNExtension.lift_of ..
  · convert hR.inert_left.comap e using 1
    ext c
    refine Iff.trans ?_ (hB c).symm
    simp only [Subgroup.mem_comap, Subgroup.mem_pointwise_smul_iff_inv_smul_mem]
    refine exists_congr fun c' ↦ ?_
    rw [← hinj.eq_iff, of_edge_false, ← map_inv, MulAut.smul_def, MulAut.conj_apply, inv_inv,
      mul_inv_eq_iff_eq_mul, ← eq_inv_mul_iff_mul_eq, ← mul_assoc]
    rfl
  · convert hR.inert_right.comap e using 1
    ext c
    refine Iff.trans ?_ (hA c).symm
    simp only [Subgroup.mem_comap, Subgroup.mem_pointwise_smul_iff_inv_smul_mem]
    refine exists_congr fun c' ↦ ?_
    rw [← hinj.eq_iff, of_edge_false, ← map_inv, MulAut.smul_def, MulAut.conj_apply, inv_inv]
    rfl
  · refine not_bsFree_of_commensurates φ hR.hyperbolic hR.torsionFree
      (fun h ↦ hc (edge_injective φ e true (h.trans (map_one _).symm))) (fun x h hx ↦ hv ?_) hm hn
      heq hBS
    have := congrArg height hx
    simpa [height, mul_inv_cancel_comm] using this

end Gersten
