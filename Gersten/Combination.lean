module

public import Gersten
public import Gersten.StronglyInert
public import Mathlib.GroupTheory.HNNExtension
public import Mathlib.GroupTheory.FreeGroup.IsFreeGroup
public import PaperLib.GroupTheory.GeometricHyperbolic.WordHyperbolic

/-!
# The restricted combination theorem

This file states Theorem `ann:combination` of the paper.
-/

@[expose] public section

open scoped Pointwise

namespace Gersten

/-- `G` has no subgroup isomorphic to `BS(m, n)` with `m, n ≠ 0`. -/
def BSFree (G : Type*) [Group G] : Prop :=
  ∀ m n : ℤ, m ≠ 0 → n ≠ 0 → ¬∃ f : BaumslagSolitar m n →* G, Function.Injective f

/-- The hypotheses on the vertex group `H`, the edge groups `A` and `B`, and the isomorphism `φ`
in the restricted combination theorem. -/
structure IsRestricted {H : Type*} [Group H] (A B : Subgroup H) (φ : A ≃* B) : Prop where
  torsionFree : ∀ h : H, IsOfFinOrder h → h = 1
  hyperbolic : IsHyperbolic H
  free : IsFreeGroup A
  fg : A.FG
  quasiconvex_left : A.IsWordQuasiconvex
  quasiconvex_right : B.IsWordQuasiconvex
  /-- Condition (i): `M ∩ gNg⁻¹` is cyclic unless `g ∈ MN`, for `M, N ∈ {A, B}`. -/
  isCyclic_or_mem : ∀ M ∈ ({A, B} : Set (Subgroup H)), ∀ N ∈ ({A, B} : Set (Subgroup H)),
    ∀ g : H, IsCyclic ↥(M ⊓ MulAut.conj g • N) ∨ g ∈ (M : Set H) * N
  /-- Condition (ii) for `I = A ∩ B`, as a subgroup of `A`. -/
  inert_left : IsStronglyInert (B.subgroupOf A)
  /-- Condition (ii) for `J = t⁻¹It`, which consists of the `a ∈ A` with `φ a ∈ A`. -/
  inert_right : IsStronglyInert ((A.subgroupOf B).comap φ.toMonoidHom)

/-- The restricted combination theorem, `ann:combination`. -/
def Combination : Prop :=
  ∀ (H : Type) [Group H] (A B : Subgroup H) (φ : A ≃* B), IsRestricted A B φ →
    BSFree (HNNExtension H A B φ) → IsHyperbolic (HNNExtension H A B φ)

end Gersten
