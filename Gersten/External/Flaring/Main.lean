module

public import Gersten.External
import Gersten.External.Flaring.Distance
import Gersten.External.Flaring.Integral
import Gersten.External.Flaring.Runs
import Gersten.External.Slim
import Gersten.Hyperbolic
import Mathlib.Logic.Equiv.Fin.Rotate
import Mathlib.Tactic.Group

/-!
# Annular flaring

An HNN extension of a hyperbolic group along free quasiconvex subgroups is hyperbolic if its
essential annuli flare.
-/

public section

open HNNExtension Finset
open scoped Pointwise

namespace Gersten

private lemma walkIntegral_eq {V : Type*} {Γ : SimpleGraph V} (f r : V → ℤ) {u v : V}
    (p : Γ.Walk u v) : walkIntegral f r p =
      ∑ i ∈ range p.length, cochain f r (p.getVert i) (p.getVert (i + 1)) := by
  induction p with
  | nil => simp [walkIntegral]
  | cons h p ih =>
    rw [SimpleGraph.Walk.length_cons, sum_range_succ', add_comm]
    simp only [SimpleGraph.Walk.getVert_cons_succ, SimpleGraph.Walk.getVert_zero, zero_add]
    rw [← ih]
    simp [walkIntegral, cochain]

variable {H : Type} [Group H] {A B : Subgroup H} {φ : A ≃* B}

/-- A closed walk in a Cayley graph is a loop. -/
private lemma exists_isLoop {S : Set H} {U : Set (HNNExtension H A B φ)}
    (hU : ∀ u ∈ U, (∃ h ∈ S, u = of h) ∨ ∃ ε, u = stableLetter φ ε)
    {a : HNNExtension H A B φ} (p : (SimpleGraph.mulCayley U).Walk a a) (hinv : ∀ u ∈ U, u⁻¹ ∈ U) :
    ∃ σ, IsLoop S (finRotate p.length) (fun i ↦ p.getVert i) σ ∧
      ∀ i, p.getVert (finRotate p.length i) = p.getVert (i + 1) := by
  have hrot (i : Fin p.length) : p.getVert (finRotate p.length i) = p.getVert (i + 1) := by
    obtain ⟨n, hn⟩ : ∃ n, p.length = n + 1 := ⟨p.length - 1, by have := i.2; omega⟩
    have h₁ : ((finRotate p.length i : Fin p.length) : ℕ) =
        if (i : ℕ) = n then 0 else (i : ℕ) + 1 := by
      generalize p.length = m at *
      subst hn
      rw [coe_finRotate]
      simp [Fin.ext_iff]
    rw [h₁]
    split_ifs with h
    · rw [h, ← hn]
      simp
    · rfl
  have hstep (i : Fin p.length) : ∃ o : Option Bool,
      (o = none → ∃ h ∈ S, p.getVert (i + 1) = p.getVert i * of h) ∧
        ∀ ε, o = some ε → p.getVert (i + 1) = p.getVert i * stableLetter φ ε := by
    have h₁ := ((SimpleGraph.mulCayley_adj U _ _).mp (p.adj_getVert_succ i.2)).2
    have h₂ : (p.getVert i)⁻¹ * p.getVert (i + 1) ∈ U := h₁.elim id fun h ↦ by
      simpa using hinv _ h
    obtain ⟨h, hh, h₃⟩ | ⟨ε, h₃⟩ := hU _ h₂
    · exact ⟨none, fun _ ↦ ⟨h, hh, by rw [← h₃, mul_inv_cancel_left]⟩, by simp⟩
    · exact ⟨some ε, by simp, fun η hη ↦ by
        rw [← Option.some.inj hη, ← h₃, mul_inv_cancel_left]⟩
  choose σ hσ using hstep
  refine ⟨σ, ⟨fun i hi ↦ ?_, fun i ε hi ↦ ?_⟩, hrot⟩
  · rw [hrot]
    exact (hσ i).1 hi
  · rw [hrot]
    exact (hσ i).2 ε hi

/-- An HNN extension of a hyperbolic group along free quasiconvex subgroups with flaring annuli
is hyperbolic. -/
theorem annularFlaring : AnnularFlaring := by
  intro H _ A B φ ι _ _ e hH hA hB hfl
  obtain ⟨S, hS, δ, M, κ, hd⟩ := exists_isEdgeDist φ e hH hA hB
  obtain ⟨C, hC⟩ := hd.exists_sum_norm_le (exists_three_mul_le hfl)
  have hS₁ (h : H) (hh : h ∈ S) : Group.cayleyWordDist S 1 h ≤ 1 := by
    rw [Group.cayleyWordDist_one_left]
    exact Group.cayleyWordLength_le_of_mem (by rwa [Group.cayleyBall_one])
  let U : Set (HNNExtension H A B φ) := of '' S ∪ Set.range (stableLetter φ)
  have hUS (u) (hu : u ∈ U) : (∃ h ∈ S, u = of h) ∨ ∃ ε, u = stableLetter φ ε := by
    obtain ⟨h, hh, rfl⟩ | ⟨ε, rfl⟩ := hu
    · exact .inl ⟨h, hh, rfl⟩
    · exact .inr ⟨ε, rfl⟩
  have hinv (u) (hu : u ∈ U) : u⁻¹ ∈ U := by
    obtain ⟨h, hh, rfl⟩ | ⟨ε, rfl⟩ := hUS u hu
    · exact .inl ⟨h⁻¹, by rwa [← hS.2.2.1, Set.inv_mem_inv], map_inv _ _⟩
    · exact .inr ⟨!ε, stableLetter_not ε⟩
  have hU : Group.IsFiniteSymmGenSet U := by
    refine ⟨(hS.1.image _).union (Set.finite_range _), .inl ⟨1, hS.2.1, map_one _⟩,
      Set.ext fun u ↦ ⟨fun hu ↦ inv_inv u ▸ hinv _ hu, hinv u⟩, ?_⟩
    rw [eq_top_iff]
    intro g _
    induction g using HNNExtension.induction_on with
    | of h =>
      have h₁ : h ∈ Subgroup.closure S := hS.2.2.2 ▸ Subgroup.mem_top h
      have h₂ := Subgroup.mem_map_of_mem (of : H →* HNNExtension H A B φ) h₁
      rw [MonoidHom.map_closure] at h₂
      exact Subgroup.closure_mono Set.subset_union_left h₂
    | t => exact Subgroup.subset_closure (.inr ⟨true, rfl⟩)
    | mul g k hg hk => exact mul_mem (hg trivial) (hk trivial)
    | inv g hg => exact inv_mem (hg trivial)
  have hlip {f : HNNExtension H A B φ → ℤ}
      (hf : ∀ u v, (SimpleGraph.mulCayley U).Adj u v → |f u - f v| ≤ 1) :
      IsLip (Group.cayleyWordDist S) f := by
    have h₁ (g u) (hu : u ∈ U) : |f (g * u) - f g| ≤ 1 := by
      obtain h | h := eq_or_ne (g * u) g
      · simp [h]
      · exact hf _ _ ((SimpleGraph.mulCayley_adj U _ _).mpr ⟨h, .inr (by simpa using hu)⟩)
    refine ⟨fun g h ↦ ?_, fun g ε ↦ h₁ g _ (.inr ⟨ε, rfl⟩)⟩
    rw [Group.cayleyWordDist_one_left]
    have h₂ := hS.mem_cayleyBall_cayleyWordLength h
    generalize Group.cayleyWordLength S h = n at h₂
    induction n generalizing h with
    | zero =>
      rw [Group.cayleyBall_zero, Set.mem_singleton_iff] at h₂
      simp [h₂]
    | succ n ih =>
      rw [Group.cayleyBall_succ] at h₂
      obtain ⟨x, hx, y, hy, rfl⟩ := Set.mem_mul.mp h₂
      have h₃ := h₁ (g * of x) (of y) (.inl ⟨y, hy, rfl⟩)
      have h₄ := abs_add_le (f (g * of x * of y) - f (g * of x)) (f (g * of x) - f g)
      rw [sub_add_sub_cancel] at h₄
      rw [map_mul, ← mul_assoc]
      have := ih x hx
      push_cast
      omega
  have hslim : (SimpleGraph.mulCayley U).IsRipsHyperbolic := by
    refine isRipsHyperbolic_of_walkIntegral_le hU.connected_mulCayley
      (C := 98 * (2 * δ + M + 1) ^ 2 * (C + 1) + 8 * (M + 2) ^ 2 * C) fun f r hf hr g p ↦ ?_
    obtain ⟨σ, hσ, hrot⟩ := exists_isLoop hUS p hinv
    obtain ⟨μ, c, hμ, hmin⟩ := hσ.exists_isPairing_min e
    have h₁ := hC _ S _ _ σ μ c hσ hS₁ hμ hmin
    have h₂ := hμ.integral_le hσ hd hS₁ (hlip hf) (hlip hr) h₁
    simp only [hrot, Fintype.card_fin] at h₂
    rw [walkIntegral_eq, ← Fin.sum_univ_eq_sum_range
      (fun i ↦ cochain f r (p.getVert i) (p.getVert (i + 1)))]
    exact_mod_cast h₂
  rw [isHyperbolic_iff]
  refine ⟨Group.fg_iff.mpr ⟨U, hU.2.2.2, hU.1⟩, U, hU, ?_⟩
  have := hU.connected_mulCayley.isRipsHyperbolic_iff_isGromovHyperbolic.mp hslim
  convert this using 2
  exact MetricSpace.ext (Dist.ext (funext₂ fun g h ↦
    congrArg Nat.cast (hU.dist_mulCayley_eq_cayleyWordDist g h).symm))

end Gersten
