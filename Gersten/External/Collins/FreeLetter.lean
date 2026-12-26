module

public import Gersten.External.Collins.Statement
import TauCeti.GroupTheory.FreeGroup.CyclicallyReduced

/-!
# Adding a free letter

We add a letter to the alphabet that does not occur in the relator. A selection for the larger
alphabet gives one for the smaller alphabet.
-/

public section

open FreeGroup

namespace Gersten.Collins

variable {ι : Type}

/-- The homomorphism that removes the new letter. -/
@[expose] def forget : FreeGroup (Option ι) →* FreeGroup ι :=
  FreeGroup.lift fun x ↦ x.elim 1 .of

@[simp] lemma forget_some (x : ι) : forget (.of (some x)) = .of x := FreeGroup.lift_apply_of

@[simp] lemma forget_none : forget (.of (none : Option ι)) = 1 := FreeGroup.lift_apply_of

lemma forget_map (w : FreeGroup ι) : forget (.map some w) = w :=
  DFunLike.congr_fun (f := forget.comp (FreeGroup.map some)) (g := MonoidHom.id _)
    (FreeGroup.ext_hom _ _ fun x ↦ by simp) w

variable [DecidableEq ι]

/-- A positive power of a cyclically reduced word is the repeated word. -/
lemma toWord_pow_of_isCyclicallyReduced {ρ : FreeGroup ι} (hρ : IsCyclicallyReduced ρ.toWord)
    (q : ℕ) : (ρ ^ q).toWord = (List.replicate q ρ.toWord).flatten := by
  conv_lhs => rw [← FreeGroup.mk_toWord (x := ρ), FreeGroup.pow_mk, FreeGroup.toWord_mk]
  exact (hρ.flatten_replicate q).isReduced.reduce_eq

lemma isCyclicallyReduced_pow {ρ : FreeGroup ι} (hρ : IsCyclicallyReduced ρ.toWord) (q : ℕ) :
    IsCyclicallyReduced (ρ ^ q).toWord := by
  rw [toWord_pow_of_isCyclicallyReduced hρ]
  exact hρ.flatten_replicate q

lemma mem_toWord_pow {ρ : FreeGroup ι} (hρ : IsCyclicallyReduced ρ.toWord) {q : ℕ} (hq : q ≠ 0)
    {a : ι × Bool} : a ∈ (ρ ^ q).toWord ↔ a ∈ ρ.toWord := by
  rw [toWord_pow_of_isCyclicallyReduced hρ]
  simp [hq]

lemma toWord_map_some (ρ : FreeGroup ι) :
    (FreeGroup.map some ρ).toWord = ρ.toWord.map fun a ↦ (some a.1, a.2) := by
  conv_lhs => rw [← FreeGroup.mk_toWord (x := ρ), FreeGroup.map.mk, FreeGroup.toWord_mk]
  refine FreeGroup.IsReduced.reduce_eq ((List.isChain_map _).mpr ?_)
  exact FreeGroup.isReduced_toWord.imp fun a b h hab ↦ h (Option.some_injective _ hab)

lemma isCyclicallyReduced_map_some {ρ : FreeGroup ι} (hρ : IsCyclicallyReduced ρ.toWord) :
    IsCyclicallyReduced (FreeGroup.map some ρ).toWord := by
  refine ⟨FreeGroup.isReduced_toWord, fun a ha b hb hab ↦ ?_⟩
  rw [toWord_map_some, List.getLast?_map] at ha
  rw [toWord_map_some, List.head?_map] at hb
  obtain ⟨a, ha', rfl⟩ := Option.mem_map.mp ha
  obtain ⟨b, hb', rfl⟩ := Option.mem_map.mp hb
  exact hρ.2 a ha' b hb' (Option.some_injective _ hab)

lemma complexity_map_some (ρ : FreeGroup ι) :
    complexity (FreeGroup.map some ρ) = complexity ρ := by
  have : ((FreeGroup.map some ρ).toWord.map Prod.fst).toFinset =
      (ρ.toWord.map Prod.fst).toFinset.image some := by
    ext x; simp [toWord_map_some]
  rw [complexity, this, Finset.card_image_of_injective _ (Option.some_injective _),
    toWord_map_some, List.length_map, complexity]

lemma notMem_map_some (ρ : FreeGroup ι) : ∀ a ∈ (FreeGroup.map some ρ).toWord, a.1 ≠ none := by
  intro a ha
  rw [toWord_map_some] at ha
  obtain ⟨b, -, rfl⟩ := List.mem_map.mp ha
  exact Option.some_ne_none _

/-- A selection for the larger alphabet restricts to the smaller one. -/
lemma IsSelection.of_map_some {ρ : FreeGroup ι} {q : ℕ}
    {P : Set (PresentedGroup {FreeGroup.map some ρ ^ q})}
    (hP : IsSelection (FreeGroup.map some ρ) q P) : ∃ P, IsSelection ρ q P := by
  let f : PresentedGroup {ρ ^ q} →* PresentedGroup {FreeGroup.map some ρ ^ q} :=
    QuotientGroup.map _ _ (FreeGroup.map some) <| Subgroup.normalClosure_le_normal <| by
      rintro _ rfl
      exact Subgroup.subset_normalClosure (map_pow ..)
  have hlen : (FreeGroup.map some ρ).toWord.length = ρ.toWord.length := by simp [toWord_map_some]
  have hget (i : ℕ) (h : i < ρ.toWord.length) (h') :
      (FreeGroup.map some ρ).toWord[i]'h' = (some ρ.toWord[i].1, ρ.toWord[i].2) := by
    simp [toWord_map_some]
  have hbase (i : ℕ) (h : i < ρ.toWord.length) (h') :
      basePoint (FreeGroup.map some ρ).toWord ⟨i, h'⟩ =
        FreeGroup.map some (basePoint ρ.toWord ⟨i, h⟩) := by
    simp only [basePoint, Fin.getElem_fin, hget i h, FreeGroup.map.mk, List.map_take]
    rw [toWord_map_some]
  refine ⟨f ⁻¹' P, fun g hg h hh ↦ ?_, fun h ↦ hP.one_notMem (by simpa using h), fun ⟨i, hi⟩ ↦ ?_⟩
  · rw [Set.mem_preimage, _root_.map_mul]
    exact hP.mul_mem _ hg _ hh
  · obtain ⟨⟨j, hj⟩, hji, hjk⟩ := hP.exists_highest ⟨i, hlen ▸ hi⟩
    have hj' : j < ρ.toWord.length := hlen ▸ hj
    simp only [Fin.getElem_fin, hget i hi, hget j hj', Option.some_inj] at hji
    refine ⟨⟨j, hj'⟩, hji, fun ⟨k, hk⟩ hkj hki ↦ ?_⟩
    have := hjk ⟨k, hlen ▸ hk⟩ (fun h ↦ hkj (Fin.ext (Fin.mk.inj h))) (by
      simpa only [Fin.getElem_fin, hget i hi, hget k hk, Option.some_inj] using hki)
    rw [hbase j hj', hbase k hk, ← _root_.map_inv, ← _root_.map_mul] at this
    exact this

end Gersten.Collins
