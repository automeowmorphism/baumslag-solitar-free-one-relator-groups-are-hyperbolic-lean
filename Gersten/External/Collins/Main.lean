module

public import Gersten.External
import Gersten.External.Collins.Induction
import Gersten.External.Collins.Selection

/-!
# Collins's theorems on letter subgroups

The proof follows extreme edges of cells. This idea is from Howie and Short, *Generalising Collins'
Theorem*, who use pictures. Here it has an algebraic form.
-/

public section

namespace Gersten

private lemma collins : CollinsIntersection ∧ CollinsConjugate :=
  Collins.collins_of_selection fun _ _ _ _ _ _ _ hq hρ _ _ hP hST hred ↦
    Collins.holds_of_selection hq hρ hP hST hred

/-- Collins, Theorem 1. -/
theorem collinsIntersection : CollinsIntersection :=
  collins.1

/-- Collins, Theorem 2. -/
theorem collinsConjugate : CollinsConjugate :=
  collins.2

end Gersten
