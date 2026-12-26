module

public import Gersten.External.Collins.Lift
import Mathlib.Tactic.Group

/-!
# A selection from the Magnus splitting

An element of the one-relator group is positive if its height is positive, or if it comes from a
positive element of the vertex group.
-/

public section

open FreeGroup

namespace Gersten.Collins

variable {ι : Type} [DecidableEq ι] {m : ι → ℤ} {y : ι} {lo hi : ι → ℤ} {ρ : FreeGroup ι}
  {ρ₀ : FreeGroup (Layer y lo hi)} {q : ℕ}

omit [DecidableEq ι] in
lemma height_flat (hy : m y = 1) (w : FreeGroup (Layer y lo hi)) : height m (flat m w) = 1 := by
  refine DFunLike.congr_fun (f := (height m).comp (flat m)) (g := 1)
    (FreeGroup.ext_hom _ _ fun p ↦ ?_) w
  refine Multiplicative.toAdd.injective ?_
  simp [hy]

/-- The elements of positive height and the images of the positive elements of the vertex group. -/
@[expose] def positive (H : PresentedGroup {ρ ^ q} →* Multiplicative ℤ)
    (f : PresentedGroup {ρ₀ ^ q} →* PresentedGroup {ρ ^ q}) (P₀ : Set (PresentedGroup {ρ₀ ^ q})) :
    Set (PresentedGroup {ρ ^ q}) := {g | 0 < (H g).toAdd} ∪ f '' P₀

theorem isSelection_positive (hy : m y = 1) (hL : IsLift m ρ.toWord ρ₀.toWord)
    (htop : ∀ a ∈ ρ.toWord, ∃ b ∈ ρ₀.toWord, b.1.1 = (a.1, hi a.1))
    {H : PresentedGroup {ρ ^ q} →* Multiplicative ℤ} (hH : ∀ w, H (.mk _ w) = height m w)
    {f : PresentedGroup {ρ₀ ^ q} →* PresentedGroup {ρ ^ q}}
    (hf : ∀ w, f (.mk _ w) = .mk _ (flat m w)) (hinj : Function.Injective f)
    {P₀ : Set (PresentedGroup {ρ₀ ^ q})} (hP₀ : IsSelection ρ₀ q P₀) :
    IsSelection ρ q (positive H f P₀) := by
  have hHf (x) : H (f x) = 1 := by
    obtain ⟨w, rfl⟩ := PresentedGroup.mk_surjective _ x
    rw [hf, hH, height_flat hy]
  refine ⟨?_, ?_, fun ⟨i, hi⟩ ↦ ?_⟩
  · rintro g (hg | ⟨x, hx, rfl⟩) h (hh | ⟨x', hx', rfl⟩)
    · exact .inl (by
        simp only [Set.mem_ofPred_eq, _root_.map_mul, toAdd_mul] at hg hh ⊢
        omega)
    · exact .inl (by simpa [hHf] using hg)
    · exact .inl (by simpa [hHf] using hh)
    · exact .inr ⟨_, hP₀.mul_mem x hx x' hx', _root_.map_mul ..⟩
  · rintro (h | ⟨x, hx, hx1⟩)
    · simp at h
    · rw [(injective_iff_map_eq_one f).mp hinj x hx1] at hx
      exact hP₀.one_notMem hx
  · obtain ⟨b, hb, hbi⟩ := htop _ (List.getElem_mem hi)
    obtain ⟨i', hi', rfl⟩ := List.getElem_of_mem hb
    obtain ⟨⟨j, hj⟩, hji, hjk⟩ := hP₀.exists_highest ⟨i', hi'⟩
    have hj' : j < ρ.toWord.length := by rw [← hL.length_eq]; exact hj
    have h1 := (hL.getElem_eq j hj' hj).1
    replace hji : ρ₀.toWord[j].1 = ρ₀.toWord[i'].1 := hji
    rw [hji, hbi, Prod.mk.injEq] at h1
    refine ⟨⟨j, hj'⟩, h1.1.symm, fun ⟨k, hk⟩ hkj hki ↦ ?_⟩
    have hk' : k < ρ₀.toWord.length := by rw [hL.length_eq]; exact hk
    have h2 := (hL.getElem_eq k hk hk').1
    have hle := ρ₀.toWord[k].1.2.2.2
    replace hki : ρ.toWord[k].1 = ρ.toWord[i].1 := hki
    rw [h2, hki] at hle
    dsimp only at hle
    rw [h1.2] at hle
    rcases hle.lt_or_eq with hlt | heq
    · refine .inl ?_
      rw [Set.mem_ofPred_eq, hH, _root_.map_mul, _root_.map_inv, toAdd_mul, toAdd_inv]
      omega
    · refine .inr ⟨_, hjk ⟨k, hk'⟩ (fun h ↦ hkj (Fin.ext (Fin.mk.inj h)))
        (Subtype.ext ?_), ?_⟩
      · change ρ₀.toWord[k].1.1 = ρ₀.toWord[i'].1.1
        rw [h2, hbi, hki, heq, h1.2]
      · have h3 := hL.flat_basePoint j hj' hj
        have h4 := hL.flat_basePoint k hk hk'
        rw [hf, ← h3, ← h4, heq, _root_.map_mul, _root_.map_inv]
        congr 1
        group

end Gersten.Collins
