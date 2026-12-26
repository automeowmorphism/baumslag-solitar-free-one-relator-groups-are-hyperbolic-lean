module

public import Gersten.Combination
public import Gersten.Tree.Dir

/-!
# Annuli in an HNN extension

We work with an HNN extension of `H` along `φ : A ≃* B`, where `A` is free with basis
`e : FreeGroup ι ≃* A`. A free element `c` then has two images in `H`, namely `e c` in `A` and
`φ (e c)` in `B`, and the stable letter conjugates the first to the second.
-/

@[expose] public section

open scoped Pointwise

namespace Gersten

variable {H : Type*} [Group H] {A B : Subgroup H} {ι : Type*}

/-- The two embeddings of the edge group in the vertex group. The first, for `true`, has range `A`,
and the second has range `B`. The paper writes `f ε` for `edge φ e ε` and `l ε` for
`edge φ e (!ε)`. -/
def edge (φ : A ≃* B) (e : FreeGroup ι ≃* A) : Bool → FreeGroup ι →* H
  | true => A.subtype.comp e.toMonoidHom
  | false => B.subtype.comp (e.trans φ).toMonoidHom

variable (φ : A ≃* B) (e : FreeGroup ι ≃* A)

lemma edge_injective (ε : Bool) : Function.Injective (edge φ e ε) := by
  cases ε
  · exact B.subtype_injective.comp (e.trans φ).injective
  · exact A.subtype_injective.comp e.injective

lemma range_edge_true : (edge φ e true).range = A := by
  rw [edge, MonoidHom.range_comp, MonoidHom.range_eq_top.mpr e.surjective, ← MonoidHom.range_eq_map,
    A.range_subtype]

lemma range_edge_false : (edge φ e false).range = B := by
  rw [edge, MonoidHom.range_comp, MonoidHom.range_eq_top.mpr (e.trans φ).surjective,
    ← MonoidHom.range_eq_map, B.range_subtype]

/-- A bridge between edges of signs `ε` and `δ` is essential if the path it defines in the
Bass–Serre tree does not backtrack. -/
def IsEssential (ε δ : Bool) (a : H) : Prop := ε ≠ δ → a ∉ (edge φ e ε).range

/-- An essential algebraic annulus with `2 * m + 1` rows. Row `s` has the sign `ε s` and the element
`c s`, and the bridge `a s` joins it to row `s + 1`. Values outside the range are ignored. -/
structure IsAnnulus (m : ℕ) (ε : ℤ → Bool) (a : ℤ → H) (c : ℤ → FreeGroup ι) : Prop where
  ne_one : ∀ s ∈ Set.Icc (-m : ℤ) m, c s ≠ 1
  row : ∀ s ∈ Set.Ico (-m : ℤ) m,
    edge φ e (ε s) (c s) = a s * edge φ e (!ε (s + 1)) (c (s + 1)) * (a s)⁻¹
  essential : ∀ s ∈ Set.Ico (-m : ℤ) m, IsEssential φ e (ε s) (ε (s + 1)) (a s)

end Gersten
