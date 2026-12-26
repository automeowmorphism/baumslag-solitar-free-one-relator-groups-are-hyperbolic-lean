module

public import Mathlib.Geometry.Group.WordMetric
public import Mathlib.GroupTheory.PresentedGroup
public import Mathlib.Topology.MetricSpace.GromovProduct

/-!
# Gersten's conjecture on one-relator groups

A one-relator group with no Baumslag–Solitar subgroup is hyperbolic. We only state the conjecture.
A proof is claimed in OpenAI, *Baumslag–Solitar-free one-relator groups are hyperbolic* (2026).
-/

@[expose] public section

namespace Gersten

/-- A group is hyperbolic if the word metric of some finite generating family satisfies Gromov's
four-point condition. -/
def IsHyperbolic (G : Type*) [Group G] : Prop :=
  ∃ (k : ℕ) (P : Group.Generators G (Fin k)) (δ : ℝ),
    let _ := P.normedGroup
    ∀ w x y z : G, min (Metric.gromovProduct w x y) (Metric.gromovProduct w y z) - δ ≤
      Metric.gromovProduct w x z

/-- The Baumslag–Solitar group `⟨a, t | t aᵐ t⁻¹ = aⁿ⟩`, with `a = of 0` and `t = of 1`. -/
abbrev BaumslagSolitar (m n : ℤ) : Type :=
  PresentedGroup
    {(.of 1 * .of 0 ^ m * (.of 1)⁻¹ * (.of 0 ^ n)⁻¹ : FreeGroup (Fin 2))}

/-- **Gersten's conjecture**: a finitely generated one-relator group with no subgroup isomorphic to
`BS(m, n)`, for any nonzero integers `m` and `n`, is hyperbolic. -/
def Conjecture : Prop :=
  ∀ (X : Type) [Finite X] (r : FreeGroup X),
    (∀ m n : ℤ, m ≠ 0 → n ≠ 0 →
      ¬ ∃ f : BaumslagSolitar m n →* PresentedGroup {r}, Function.Injective f) →
    IsHyperbolic (PresentedGroup {r})

/-- **Gersten's conjecture** in its usual form: a finitely generated one-relator group with no subgroup
isomorphic to `BS(1, n)`, for any nonzero integer `n`, is hyperbolic. -/
def UsualConjecture : Prop :=
  ∀ (X : Type) [Finite X] (r : FreeGroup X),
    (∀ n : ℤ, n ≠ 0 →
      ¬ ∃ f : BaumslagSolitar 1 n →* PresentedGroup {r}, Function.Injective f) →
    IsHyperbolic (PresentedGroup {r})

end Gersten
