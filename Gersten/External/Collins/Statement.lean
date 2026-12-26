module

public import Gersten.External

/-!
# The two halves of the proof of Collins's theorems

The relator is `ρ ^ q`. A selection is a set of positive elements of the group that singles out one
occurrence of each letter of `ρ`. One half of the proof constructs a selection from the Magnus
splitting, by induction. The other half proves both theorems from a selection.
-/

@[expose] public section

open scoped Pointwise

namespace Gersten.Collins

variable {ι : Type}

/-- The start of the edge that the letter at position `i` passes in the Cayley graph. -/
def basePoint (w : List (ι × Bool)) (i : Fin w.length) : FreeGroup ι :=
  .mk (w.take (if w[i].2 then i else i + 1))

variable [DecidableEq ι]

/-- The length of `ρ` minus the number of its letters. -/
def complexity (ρ : FreeGroup ι) : ℕ :=
  ρ.toWord.length - (ρ.toWord.map Prod.fst).toFinset.card

/-- `P` is a semigroup without `1`, and each letter of `ρ` has an occurrence that is higher than
all its other occurrences. -/
structure IsSelection (ρ : FreeGroup ι) (q : ℕ) (P : Set (PresentedGroup {ρ ^ q})) : Prop where
  mul_mem : ∀ g ∈ P, ∀ h ∈ P, g * h ∈ P
  one_notMem : 1 ∉ P
  exists_highest : ∀ i : Fin ρ.toWord.length, ∃ j : Fin ρ.toWord.length,
    ρ.toWord[j].1 = ρ.toWord[i].1 ∧ ∀ k : Fin ρ.toWord.length, k ≠ j →
      ρ.toWord[k].1 = ρ.toWord[i].1 →
        PresentedGroup.mk {ρ ^ q} (basePoint ρ.toWord j * (basePoint ρ.toWord k)⁻¹) ∈ P

/-- `S` and `T` omit different letters of `ρ`. -/
def OmitDistinct (ρ : FreeGroup ι) (S T : Set ι) : Prop :=
  ∃ i ∈ ρ.toWord, ∃ j ∈ ρ.toWord, i.1 ≠ j.1 ∧ i.1 ∉ S ∧ j.1 ∉ T

/-- Both theorems of Collins for `⟨S⟩` and `⟨T⟩`. -/
def Holds (r : FreeGroup ι) (S T : Set ι) : Prop :=
  (∃ c, letterSubgroup r S ⊓ letterSubgroup r T =
    letterSubgroup r (S ∩ T) ⊔ Subgroup.zpowers c) ∧
  ∀ g : PresentedGroup {r},
    IsCyclic ↥(letterSubgroup r S ⊓ MulAut.conj g • letterSubgroup r T) ∨
      g ∈ (letterSubgroup r S : Set (PresentedGroup {r})) * letterSubgroup r T

/-- What the induction gives for a noncyclic group `N` in `⟨S⟩ ∩ g⟨T⟩g⁻¹` if all its elements have
powers that are conjugate into `P`. -/
def IsReducing (ρ : FreeGroup ι) (q : ℕ) (P : Set (PresentedGroup {ρ ^ q})) (S T : Set ι) : Prop :=
  ∀ (g : PresentedGroup {ρ ^ q}) (N : Subgroup (PresentedGroup {ρ ^ q})),
    N ≤ letterSubgroup (ρ ^ q) S ⊓ MulAut.conj g • letterSubgroup (ρ ^ q) T → ¬IsCyclic N →
    (∀ h ∈ N, h ≠ 1 → ∃ n : ℤ, n ≠ 0 ∧ ∃ k, k⁻¹ * h ^ n * k ∈ P) →
      g ∈ (letterSubgroup (ρ ^ q) S : Set (PresentedGroup {ρ ^ q})) * letterSubgroup (ρ ^ q) T ∧
      (g = 1 → ∃ M ≤ N, ¬IsCyclic M ∧
        ∃ d ∈ letterSubgroup (ρ ^ q) S ⊓ letterSubgroup (ρ ^ q) T,
        ∃ c ∈ letterSubgroup (ρ ^ q) S ⊓ letterSubgroup (ρ ^ q) T,
          MulAut.conj d⁻¹ • M ≤ letterSubgroup (ρ ^ q) (S ∩ T) ⊔ Subgroup.zpowers c)

end Gersten.Collins
