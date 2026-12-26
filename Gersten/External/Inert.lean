module

public import Gersten.External
import Gersten.External.EchelonInert
import PaperLib.GroupTheory.OneRelator.Magnus

/-!
# Strong inertia from Collins's Theorem 1

We prove the external input `LetterSubgroupInert` from Collins's theorem on intersections of Magnus
subgroups. It is the case that we use of Lemma 2.10 of Linton's *One-relator hierarchies*.
-/

public section

namespace Gersten

/-- The Freiheitssatz: `⟨S⟩` is free on the letters in `S`. -/
private lemma exists_mulEquiv {ι : Type} [DecidableEq ι] {r : FreeGroup ι} {S : Set ι}
    (hr : FreeGroup.IsCyclicallyReduced r.toWord) (hS : Omits S r) :
    ∃ e : FreeGroup S ≃* letterSubgroup r S, ∀ x, (e (.of x) : PresentedGroup {r}) = .of x.1 := by
  obtain ⟨a, ha, haS⟩ := hS
  let f : FreeGroup S →* PresentedGroup {r} := FreeGroup.lift fun x ↦ .of x
  have hf : Function.Injective f := by
    let k : S → {x // x ≠ a} := fun x ↦ ⟨x, fun h ↦ haS (h ▸ x.2)⟩
    have hk : f = (FreeGroup.lift fun x : {x // x ≠ a} ↦ PresentedGroup.of (rels := {r}) x).comp
        (FreeGroup.map k) := by
      ext x; simp [f, k]
    rw [hk]
    exact (PresentedGroup.magnus_freiheitssatz hr ha).comp
      (FreeGroup.map_injective fun x y h ↦ Subtype.ext (congrArg (fun z : {x // x ≠ a} ↦ z.1) h))
  have hrange : f.range = letterSubgroup r S := by
    rw [FreeGroup.range_lift_eq_closure, letterSubgroup]
    congr 1
    ext x; simp
  exact ⟨(MonoidHom.ofInjective hf).trans (MulEquiv.subgroupCongr hrange), fun x ↦
    (FreeGroup.lift_apply_of : f (.of x) = _)⟩

theorem letterSubgroupInert_of_collins (h : CollinsIntersection) : LetterSubgroupInert := by
  intro ι _ _ r S T hr hS hT
  obtain ⟨c, hc⟩ := h ι r S T hr hS hT
  obtain ⟨e, he⟩ := exists_mulEquiv hr hS
  have hcS : c ∈ letterSubgroup r S :=
    (hc.ge.trans inf_le_left) (Subgroup.mem_sup_right (Subgroup.mem_zpowers c))
  let Y : Set S := {x | x.1 ∈ T}
  let E := Subgroup.closure (insert (e.symm ⟨c, hcS⟩) (FreeGroup.of '' Y))
  let φ : FreeGroup S →* PresentedGroup {r} := (letterSubgroup r S).subtype.comp e.toMonoidHom
  have hφ : Function.Injective φ := (letterSubgroup r S).subtype_injective.comp e.injective
  have hφe (x) : φ (e.symm x) = x := congrArg Subtype.val (e.apply_symm_apply x)
  have hY : φ '' (FreeGroup.of '' Y) = PresentedGroup.of '' (S ∩ T) := by
    ext x
    constructor
    · rintro ⟨_, ⟨y, hy, rfl⟩, rfl⟩
      exact ⟨y, ⟨y.2, hy⟩, (he y).symm⟩
    · rintro ⟨y, ⟨hyS, hyT⟩, rfl⟩
      exact ⟨_, ⟨⟨y, hyS⟩, hyT, rfl⟩, he _⟩
  have hmap : E.map φ = letterSubgroup r S ⊓ letterSubgroup r T := by
    rw [hc, MonoidHom.map_closure, Set.image_insert_eq, hφe, hY, Set.insert_eq,
      Subgroup.closure_union, sup_comm, ← Subgroup.zpowers_eq_closure]
    rfl
  have hE : (letterSubgroup r T).subgroupOf (letterSubgroup r S) = E.comap e.symm.toMonoidHom := by
    ext x
    have h1 : e.symm x ∈ E ↔ (x : PresentedGroup {r}) ∈ E.map φ := by
      rw [← hφe x, Subgroup.mem_map_iff_mem hφ]
    rw [Subgroup.mem_subgroupOf, Subgroup.mem_comap, MulEquiv.coe_toMonoidHom, h1, hmap,
      Subgroup.mem_inf]
    exact (and_iff_right x.2).symm
  rw [hE]
  exact (isStronglyInert_closure_insert Y _).comap e.symm

end Gersten
