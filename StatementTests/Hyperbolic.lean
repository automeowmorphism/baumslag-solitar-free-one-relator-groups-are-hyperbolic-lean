module

public import Gersten
import Gersten.BaumslagSolitar
public import PaperLib.GroupTheory.Equations.GeodesicLanguage
import Gersten.Conjecture
import Gersten.Hyperbolic
import PaperLib.Analysis.KasparovAssembly.ClassifyingSpace
import all Mathlib.Topology.MetricSpace.GromovProduct

/-!
# Tests of the conclusion

The theorem does not use this file. It checks that `IsHyperbolic` agrees with thin triangles, that it can hold
and can fail, and that finite sets in other universes give nothing new.
-/

public section

namespace Gersten.StatementTests

/-- The distance is the word metric of the chosen generators. -/
theorem dist_eq {G : Type*} [Group G] {k : ℕ} (P : Group.Generators G (Fin k)) (g h : G) :
    (let _ := P.normedGroup; dist g h) = (P.wordLength (g⁻¹ * h) : ℝ) := rfl

/-- The definition, written with the word length alone. -/
theorem isHyperbolic_unfold {G : Type*} [Group G] : IsHyperbolic G ↔
    ∃ (k : ℕ) (P : Group.Generators G (Fin k)) (δ : ℝ), ∀ w x y z : G,
      min (((P.wordLength (w⁻¹ * x) : ℝ) + P.wordLength (w⁻¹ * y) - P.wordLength (x⁻¹ * y)) / 2)
          (((P.wordLength (w⁻¹ * y) : ℝ) + P.wordLength (w⁻¹ * z) - P.wordLength (y⁻¹ * z)) / 2) - δ ≤
        ((P.wordLength (w⁻¹ * x) : ℝ) + P.wordLength (w⁻¹ * z) - P.wordLength (x⁻¹ * z)) / 2 :=
  Iff.rfl

theorem finite_hyperbolic (G : Type*) [Group G] [Finite G] : IsHyperbolic G :=
  isHyperbolic_iff.mpr (TauCeti.isWordHyperbolicGroup_of_finite G)

theorem int_hyperbolic : IsHyperbolic (Multiplicative ℤ) :=
  isHyperbolic_iff.mpr TauCeti.isWordHyperbolicGroup_multiplicative_int

theorem int_sq_not_hyperbolic : ¬IsHyperbolic (Multiplicative ℤ × Multiplicative ℤ) := fun h ↦
  TauCeti.not_isWordHyperbolicGroup_prod_multiplicative_int (isHyperbolic_iff.mp h)

theorem isHyperbolic_congr {G H : Type*} [Group G] [Group H] (e : G ≃* H) :
    IsHyperbolic G ↔ IsHyperbolic H := by
  rw [isHyperbolic_iff, isHyperbolic_iff, MulEquiv.isWordHyperbolicGroup_iff e]

/-- The paper's definition, for triangles of vertices: in a Cayley graph, geodesic triangles are
uniformly thin. -/
theorem isHyperbolic_iff_slim {G : Type*} [Group G] : IsHyperbolic G ↔
    ∃ S : Set G, Group.IsFiniteSymmGenSet S ∧ (SimpleGraph.mulCayley S).IsRipsHyperbolic := by
  rw [isHyperbolic_iff]
  have key {S : Set G} (hS : Group.IsFiniteSymmGenSet S) :
      (SimpleGraph.mulCayley S).IsRipsHyperbolic ↔
        @Metric.IsGromovHyperbolic G hS.wordMetricSpace.toPseudoMetricSpace := by
    rw [hS.connected_mulCayley.isRipsHyperbolic_iff_isGromovHyperbolic]
    have : hS.connected_mulCayley.metricSpace = hS.wordMetricSpace :=
      MetricSpace.ext (Dist.ext (funext₂ fun g h ↦
        congrArg Nat.cast (hS.dist_mulCayley_eq_cayleyWordDist g h)))
    rw [this]
  constructor
  · rintro ⟨-, S, hS, h⟩
    exact ⟨S, hS, (key hS).mpr h⟩
  · rintro ⟨S, hS, h⟩
    exact ⟨Group.fg_iff.mpr ⟨S, hS.2.2.2, hS.1⟩, S, hS, (key hS).mp h⟩

/-- The choice of generators does not matter: one finite generating set works if and only if each does. -/
theorem isHyperbolic_iff_slim_of {G : Type*} [Group G] {S : Set G} (hS : Group.IsFiniteSymmGenSet S) :
    IsHyperbolic G ↔ (SimpleGraph.mulCayley S).IsRipsHyperbolic := by
  rw [isHyperbolic_iff, TauCeti.isWordHyperbolicGroup_iff_of_isFiniteSymmGenSet hS,
    hS.connected_mulCayley.isRipsHyperbolic_iff_isGromovHyperbolic]
  have : hS.connected_mulCayley.metricSpace = hS.wordMetricSpace :=
    MetricSpace.ext (Dist.ext (funext₂ fun g h ↦
      congrArg Nat.cast (hS.dist_mulCayley_eq_cayleyWordDist g h)))
  rw [this]

/-- A finite set in any universe gives nothing new. -/
theorem conjecture_univ {X : Type*} [Finite X] (r : FreeGroup X)
    (h : ∀ m n : ℤ, m ≠ 0 → n ≠ 0 →
      ¬∃ H : Subgroup (PresentedGroup {r}), Nonempty (H ≃* BaumslagSolitar m n)) :
    IsHyperbolic (PresentedGroup {r}) := by
  obtain ⟨k, ⟨e⟩⟩ := Finite.exists_equiv_fin X
  let E := PresentedGroup.equivPresentedGroup {r} e
  have hr : FreeGroup.freeGroupCongr e '' {r} = {FreeGroup.freeGroupCongr e r} :=
    Set.image_singleton
  have key : ∀ s : Set (FreeGroup (Fin k)), s = {FreeGroup.freeGroupCongr e r} →
      PresentedGroup {r} ≃* PresentedGroup s → IsHyperbolic (PresentedGroup {r}) := by
    rintro _ rfl E
    refine (isHyperbolic_congr E).mpr (conjecture _ _ fun m n hm hn hH ↦ h m n hm hn ?_)
    obtain ⟨f, hf⟩ := exists_subgroup_iff.mp hH
    exact exists_subgroup_iff.mpr ⟨E.symm.toMonoidHom.comp f, E.symm.injective.comp hf⟩
  exact key _ hr E

end Gersten.StatementTests
