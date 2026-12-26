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
