module

public import Mathlib.Geometry.Group.WordMetric
public import Mathlib.GroupTheory.PresentedGroup
public import Mathlib.Topology.MetricSpace.GromovProduct

/-!
# Gersten's conjecture on one-relator groups

A one-relator group with no Baumslag–Solitar subgroup is hyperbolic. This is Theorem 1.1 of OpenAI,
*Baumslag–Solitar-free one-relator groups are hyperbolic* (25 September 2026).

The definitions use only mathlib.

* `IsHyperbolic`: the word metric of some finite generating family satisfies Gromov's four-point
  condition. The paper asks for uniformly thin geodesic triangles in a Cayley graph, which is
  equivalent.
* `BaumslagSolitar m n`: the group `⟨a, t | t aᵐ t⁻¹ = aⁿ⟩`.
* `Conjecture`: the theorem as a proposition. The set `X` is finite and may be empty. The relator `r` is
  arbitrary: it may be trivial or a proper power. All nonzero `m` and `n`, of either sign, are excluded.

The conjecture is often stated with only the groups `BS(1, n)` excluded. That version implies this one
at once. The paper calls the two equivalent, but the converse is not proved here.

The proof follows the plan of the paper but is not a line-by-line check of it. Many lemmas are
proved in another way, proved only in part, or replaced. The published theorems that the proof uses
are proved too, mostly by other routes than in the original articles. `DIFFERENCES.md` has the full
list.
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

/-- **Gersten's conjecture** holds: if the group `⟨X | r⟩`, with `X` finite, has no subgroup isomorphic to
`BS(m, n)` for any nonzero integers `m` and `n`, then it is hyperbolic. -/
theorem conjecture : Conjecture := by
  sorry

end Gersten
