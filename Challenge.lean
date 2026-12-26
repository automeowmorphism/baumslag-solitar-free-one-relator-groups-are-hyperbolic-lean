module

public import Mathlib.Geometry.Group.WordMetric
public import Mathlib.GroupTheory.PresentedGroup
public import Mathlib.Topology.MetricSpace.GromovProduct

/-!
# Gersten's conjecture on one-relator groups

A one-relator group with no Baumslag–Solitar subgroup is hyperbolic. This is Theorem 1.1 of OpenAI,
*Baumslag–Solitar-free one-relator groups are hyperbolic* (25 September 2026).

There are two forms of the conjecture. Both are proved in `Gersten/Conjecture.lean`, and this file only
states them.

* `Conjecture` excludes the groups `BS(m, n)`, for all nonzero integers `m` and `n`. This is Theorem 1.1 of
  the paper.
* `UsualConjecture` excludes only the groups `BS(1, n)`, for all nonzero integers `n`. This is the usual form.

The usual form excludes fewer groups, so it implies the other at once. The two are equivalent, because every
`BS(m, n)` with nonzero `m` and `n` contains some `BS(1, k)` with nonzero `k`. This is proved in
`Gersten/BaumslagSolitar.lean`.

In both, the set `X` is finite and may be empty, and the relator `r` is arbitrary: it may be trivial or a
proper power. The definitions use only mathlib.

* `IsHyperbolic`: the word metric of some finite generating family satisfies Gromov's four-point
  condition. The paper asks for uniformly thin geodesic triangles in a Cayley graph, which is
  equivalent.
* `BaumslagSolitar m n`: the group `⟨a, t | t aᵐ t⁻¹ = aⁿ⟩`.

The proof follows the plan of the paper but is not a line-by-line check of it. Many lemmas are
proved in another way, proved only in part, or replaced. The published theorems that the proof uses
are proved too, mostly by other routes than in the original articles. `DIFFERENCES.md` compares the
two proofs, one numbered result of the paper at a time.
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
    let G := PresentedGroup {r}
    (∀ m n : ℤ, m ≠ 0 → n ≠ 0 →
      ¬ ∃ H : Subgroup G, Nonempty (H ≃* BaumslagSolitar m n)) →
    IsHyperbolic G

/-- **Gersten's conjecture** holds: if the group `⟨X | r⟩`, with `X` finite, has no subgroup isomorphic to
`BS(m, n)` for any nonzero integers `m` and `n`, then it is hyperbolic. -/
theorem conjecture : Conjecture := by
  sorry

/-- **Gersten's conjecture** in its usual form: a finitely generated one-relator group with no subgroup
isomorphic to `BS(1, n)`, for any nonzero integer `n`, is hyperbolic. -/
def UsualConjecture : Prop :=
  ∀ (X : Type) [Finite X] (r : FreeGroup X),
    let G := PresentedGroup {r}
    (∀ n : ℤ, n ≠ 0 →
      ¬ ∃ H : Subgroup G, Nonempty (H ≃* BaumslagSolitar 1 n)) →
    IsHyperbolic G

/-- **Gersten's conjecture** holds in its usual form: if the group `⟨X | r⟩`, with `X` finite, has no
subgroup isomorphic to `BS(1, n)` for any nonzero integer `n`, then it is hyperbolic. -/
theorem usualConjecture : UsualConjecture := by
  sorry

end Gersten
