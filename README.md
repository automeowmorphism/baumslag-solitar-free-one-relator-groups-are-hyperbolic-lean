# Gersten's conjecture in Lean

This repository proves Gersten's conjecture on one-relator groups in Lean 4:

> Let X be a finite set and let r be an element of the free group F(X). If the group G = ⟨X | r⟩ contains no
> subgroup isomorphic to BS(m, n) = ⟨a, t | t aᵐ t⁻¹ = aⁿ⟩ for any nonzero integers m and n, then G is hyperbolic.

This is Theorem 1.1 of OpenAI,
[*Baumslag–Solitar-free one-relator groups are hyperbolic*](https://github.com/openai/math/tree/25d68c071b4859f800ddbe07a3d51f37830104d2/preprints/Baumslag-Solitar-free-one-relator-groups-are-hyperbolic-September-25-2026)
(25 September 2026), published without a Lean certificate. The question goes back to S. M. Gersten, *Problems on
automatic groups* (1992).

- The statement is in [`Challenge.lean`](Challenge.lean), and uses only mathlib.
- The proof ends in [`Gersten/Conjecture.lean`](Gersten/Conjecture.lean). It has no `sorry`, and uses only the axioms
  `propext`, `Classical.choice` and `Quot.sound`.

## Where the proof comes from

The proof is from OpenAI's preprint. The Lean proof follows its overall plan and changes many of the steps.
It also uses theorems of earlier authors:

- Magnus: the Freiheitssatz.
- Newman: the spelling theorem.
- Collins: intersections of Magnus subgroups and of their conjugates.
- Linton: strong inertia of these intersections.
- Bestvina and Feighn, and Kapovich: annular flaring implies that the group is hyperbolic.
- Brinkmann: an automorphism of a free group of finite rank with no periodic conjugacy classes is expanding.

[`DIFFERENCES.md`](DIFFERENCES.md#the-cited-theorems) says how each one is stated and proved here.

## What to know before relying on this

- **The paper is an unrefereed preprint written by an AI system.**
- **This Lean code was written by an AI system too** (Claude, by Anthropic). It has been checked by Lean and by independent
  proof checkers.
- **The Lean proof is not the paper's proof line by line.** It has the same main theorem, the same combination theorem and the
  same overall plan. But many lemmas are proved in another way, proved only in part, or replaced:
  - The final induction proves hyperbolicity and quasiconvexity together. The paper cites Linton for quasiconvexity.
  - The Magnus splitting is built in one way, not in two cases, and its geometric clauses are not stated.
  - Stabilizers of two-sided paths replace the paper's "small graph" and its carriers.
- **The published theorems that the proof uses are proved here,** or in PaperLib, mostly by other routes than in the original
  articles, and some in a weaker form that is enough. This covers theorems of Brinkmann, Collins, Bestvina–Feighn, Kapovich,
  Linton, Newman, and Magnus. Nothing here checks the original proofs. The other routes use ideas of Bestvina and Handel,
  Howie and Short, and Mineyev and Dicks.
- **The conjecture is often stated with only the groups BS(1, n) excluded.** That version assumes less, so it implies the one
  proved here. The paper calls the two equivalent, but that is not formalized.
- **Not formalized:** the paper's Theorem 1.2 on Magnus subgraphs, and its corollary on virtually free-by-cyclic groups.

[`DIFFERENCES.md`](DIFFERENCES.md) goes through the paper label by label.

## The main steps

Numbers are those of the preprint. File names are relative to [`Gersten/`](Gersten), and names of theorems are relative to
the namespace `Gersten`. In the last column, "same" means the same statement up to phrasing, "part" means that only the part
that is needed is proved, and "different route" means that another statement or another argument takes its place.

| Step | Preprint | File | Theorem | Compared with the preprint |
|---|---|---|---|---|
| Nonflaring annuli give a sequence of currents | Proposition 3.12 | [`Annulus/Trajectory.lean`](Gersten/Annulus/Trajectory.lean) | `exists_isTrajectory` | part |
| There is a stationary current | Proposition 4.5 | [`System/Stationary.lean`](Gersten/System/Stationary.lean) | `IsTrajectory.exists_isStationary` | part |
| Returns along carriers | Proposition 5.6 | [`System/PathGroup.lean`](Gersten/System/PathGroup.lean) | `IsSystem.exists_return` | different route |
| The support has no periodic line | Proposition 6.8 | [`System/Periodic.lean`](Gersten/System/Periodic.lean) | `IsStationary.smul_ne` | same |
| Finitely many special rays | Lemma 7.1 | [`System/Special.lean`](Gersten/System/Special.lean) | `IsStationary.finite_specialEnds`, `IsStationary.nonempty_specialEnds` | same |
| The final contradiction | Sections 7.2 and 7.3 | [`System/Ray.lean`](Gersten/System/Ray.lean) | `IsStationary.false` | different route |
| Combination theorem | Theorem 3.1 | [`CombinationProof.lean`](Gersten/CombinationProof.lean) | `combination` | same |
| Magnus splitting | Lemma 8.3 | [`External/Quasiconvex/Split.lean`](Gersten/External/Quasiconvex/Split.lean) | `exists_split` | different route |
| Induction on complexity | Proposition 8.4 | [`External/Quasiconvex/Induction.lean`](Gersten/External/Quasiconvex/Induction.lean) | `isHyperbolic_and_isWordQuasiconvex_letterSubgroup` | different route |
| Gersten's conjecture | Theorem 1.1 | [`Conjecture.lean`](Gersten/Conjecture.lean) | `conjecture` | same |

## Build

```
lake exe cache get
lake build
lake comparator
```

The proof uses [mathlib](https://github.com/leanprover-community/mathlib4),
[Tau Ceti](https://github.com/TauCetiProject/TauCeti) and [PaperLib](https://github.com/google-deepmind/formal-papers).

The files in the folder [`PaperLib`](PaperLib/README.md) are not ours. They are copied unchanged from PaperLib, by The
Formal Papers Authors, under the Apache License 2.0.
