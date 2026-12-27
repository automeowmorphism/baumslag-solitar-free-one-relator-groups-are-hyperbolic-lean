# Gersten's conjecture in Lean

[Lean statement](Challenge.lean) · [Lean proof](Solution.lean)

This repository proves Gersten's conjecture on one-relator groups in Lean 4:

> Let X be a finite set and let r be an element of the free group F(X). If the group G = ⟨X | r⟩ contains no
> subgroup isomorphic to BS(1, n) = ⟨a, t | t a t⁻¹ = aⁿ⟩ for any nonzero integer n, then G is hyperbolic.

It also proves the version of the preprint below, which excludes BS(m, n) = ⟨a, t | t aᵐ t⁻¹ = aⁿ⟩ for all nonzero
integers m and n. Both statements are in [`Challenge.lean`](Challenge.lean), and use only mathlib.

## Credits

This is Theorem 1.1 of OpenAI,
[*Baumslag–Solitar-free one-relator groups are hyperbolic*](https://github.com/openai/math/tree/25d68c071b4859f800ddbe07a3d51f37830104d2/preprints/Baumslag-Solitar-free-one-relator-groups-are-hyperbolic-September-25-2026)
(25 September 2026), published without a Lean certificate. The question goes back to S. M. Gersten, *Problems on
automatic groups* (1992).

- **The proof is OpenAI's.** The preprint was written by an AI system and is unrefereed.
- **The Lean code was written by Claude,** an AI system by Anthropic. The present wording of both statements was drafted by
  GPT-6.3 Astra, an AI system by OpenAI.
- **The proof uses theorems of earlier authors:** Magnus (the Freiheitssatz), Newman (the spelling theorem), Collins
  (intersections of Magnus subgroups and of their conjugates), Linton (strong inertia of these intersections), Bestvina and
  Feighn, and Kapovich (annular flaring implies hyperbolicity), and Brinkmann (expansion of atoroidal automorphisms of free
  groups). The Lean proofs of these theorems also use ideas of Bestvina and Handel, Howie and Short, McCool and Schupp,
  and Mineyev and Dicks.
- **Another proof:** Kharlampovich and Miasnikov give [another proof](https://arxiv.org/abs/2612.24512) of the conjecture
  (preprint, 15 December 2026), which adapts part of OpenAI's argument. It is not used here.
- **It builds on** [mathlib](https://github.com/leanprover-community/mathlib4),
  [Tau Ceti](https://github.com/TauCetiProject/TauCeti) and
  [PaperLib](https://github.com/google-deepmind/formal-papers). The files in the folder [`PaperLib`](PaperLib/README.md) are
  not ours. They are copied unchanged from PaperLib, by The Formal Papers Authors, under the Apache License 2.0.

## What is covered

- Both statements are proved with no `sorry`, using only the axioms `propext`, `Classical.choice` and `Quot.sound`. The proof
  has been checked by Lean and by independent proof checkers. (`Challenge.lean` only states the theorems, with `sorry`.)
- The cited theorems are proved too, here or in PaperLib, some in a weaker form that is enough. Most have other proofs than in
  the original articles, so nothing here checks those articles.
- **The Lean proof is not the preprint's proof line by line.** It follows the same overall plan, but many lemmas are proved
  in another way, proved only in part, or replaced.
- **Not formalized:** the preprint's Theorem 1.2 on Magnus subgraphs, and its corollary on virtually free-by-cyclic groups.

[`DIFFERENCES.md`](DIFFERENCES.md) says where each step of the preprint is in Lean, and how it differs.

## Build and check

```
lake exe cache get
lake build
lake comparator
```
