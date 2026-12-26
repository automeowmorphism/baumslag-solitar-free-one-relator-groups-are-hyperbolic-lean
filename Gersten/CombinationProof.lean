module

public import Gersten.External
import Gersten.System.Ray

/-!
# Proof of the restricted combination theorem

This file proves `ann:combination` from annular flaring and Brinkmann's theorem.
-/

public section

namespace Gersten

/-- A finitely generated free group has a finite basis. -/
private lemma exists_basis {G : Type*} [Group G] (hfree : IsFreeGroup G) (hfg : Group.FG G) :
    ∃ k : ℕ, Nonempty (FreeGroup (Fin k) ≃* G) := by
  obtain ⟨k, θ, hθ, hrange⟩ := exists_injective_range_eq (ι := IsFreeGroup.Generators G)
    (E := ⊤)
    ((Group.fg_iff_subgroup_fg _).mp (IsMulFG.of_surjective ((Subgroup.topEquiv.symm : FreeGroup _ ≃*
      (⊤ : Subgroup _)).toMonoidHom.comp (IsFreeGroup.toFreeGroup G).toMonoidHom)
      (Subgroup.topEquiv.symm.surjective.comp (IsFreeGroup.toFreeGroup G).surjective)))
  exact ⟨k, ⟨(MulEquiv.ofBijective θ ⟨hθ, MonoidHom.range_eq_top.mp hrange⟩).trans
    (IsFreeGroup.toFreeGroup G).symm⟩⟩

/-- `ann:combination` -/
theorem combination (hflare : AnnularFlaring) (hbr : BrinkmannExpansion) : Combination := by
  intro H _ A B φ hR hBS
  by_contra hG
  obtain ⟨k, ⟨e⟩⟩ := exists_basis hR.free hR.fg
  obtain ⟨D, C, μ, ε, d, htraj⟩ := exists_isTrajectory hflare e hR hG
  obtain ⟨ν, hν⟩ := htraj.exists_isStationary hR hBS
  obtain ⟨height, hS⟩ := hR.exists_isSystem e hBS
  exact hν.false hbr hS

end Gersten
