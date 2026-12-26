module

public import Gersten.External
import Gersten.External.Collins.Induction
import Gersten.External.Collins.Selection

/-!
# Collins's theorems on letter subgroups

The proof uses ideas of Howie and Short, *Generalising Collins' Theorem* (arXiv:2307.15397), in an
algebraic form: an order that selects highest and lowest edges, and a shortest word in a double
coset.
-/

public section

namespace Gersten

private lemma collins : CollinsIntersection ∧ CollinsConjugate :=
  Collins.collins_of_selection fun _ _ _ _ _ _ _ hq hρ _ _ hP hST hred ↦
    Collins.holds_of_selection hq hρ hP hST hred

/-- Collins, Theorem 1, in the weaker form `CollinsIntersection`. -/
theorem collinsIntersection : CollinsIntersection :=
  collins.1

/-- Collins, Theorem 2. -/
theorem collinsConjugate : CollinsConjugate :=
  collins.2

end Gersten
