module

public import Gersten.External
import Gersten.BaumslagSolitar
import Gersten.External.Brinkmann.Top
import Gersten.External.Collins.Main
import Gersten.External.Dehn
import Gersten.External.Quasiconvex.Induction
import Gersten.Relator

/-!
# Gersten's conjecture

This file proves Theorem `thm:main`. A relator that is not a proper power is the circuit of a graph
presentation, to which the Magnus induction applies.
-/

public section

open TauCeti

namespace Gersten

/-- `thm:main`, Gersten's conjecture: a one-relator group without Baumslag–Solitar subgroups is
hyperbolic. -/
theorem conjecture : Conjecture := by
  classical
  intro ι _ r _ hBS
  obtain ⟨s, hs, ⟨e⟩⟩ := exists_isCyclicallyReduced r
  refine IsHyperbolic.congr ?_ e
  by_cases h1 : s = 1
  · subst h1
    refine dehnPresentationHyperbolic ι {1} (Set.finite_singleton 1) fun v hv hv1 ↦ (hv1 ?_).elim
    exact (Subgroup.normalClosure_le_normal (N := ⊥) (by simp)) hv
  by_cases hpow : IsProperPower s
  · obtain ⟨w, n, hn, rfl⟩ := isProperPower_iff.mp hpow
    exact isHyperbolic_of_pow hn (by rintro rfl; exact h1 (one_pow n))
      (isCyclicallyReduced_of_pow (by omega) hs)
  · obtain ⟨X, T, O, hO, _, -, e', hX, -⟩ := exists_graphPresentation hs h1 hpow
    obtain ⟨E, -⟩ := exists_mulEquiv_presentedGroup (T := T) hO
    let f := E.trans e'.symm
    refine (isHyperbolic_and_isWordQuasiconvex_letterSubgroup brinkmannExpansion collinsIntersection
      collinsConjugate hX ?_).1.congr f
    exact BSFree.of_injective (fun m n hm hn hf ↦ hBS m n hm hn (exists_subgroup_iff.mpr hf))
      (e.toMonoidHom.comp f.toMonoidHom) (e.injective.comp f.injective)

/-- Gersten's conjecture in its usual form: a one-relator group without subgroups `BS(1, n)`, `n ≠ 0`, is
hyperbolic. -/
theorem usualConjecture : UsualConjecture := by
  intro X _ r _ h
  refine conjecture X r fun m n hm hn hH ↦ ?_
  obtain ⟨f, hf⟩ := exists_subgroup_iff.mp hH
  obtain ⟨k, hk, g, hg⟩ := exists_baumslagSolitar_one hm hn
  exact h k hk (exists_subgroup_iff.mpr ⟨f.comp g, hf.comp hg⟩)

end Gersten
