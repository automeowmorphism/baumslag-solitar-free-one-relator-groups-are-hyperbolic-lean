module

public import Gersten.Magnus.Basis
import PaperLib.GroupTheory.OneRelator.MagnusHelpers
import TauCeti.GroupTheory.GraphOfGroups.Rank

/-!
# From relators to graph presentations and back
-/

public section

open TauCeti SerreGraph

namespace Gersten

/-- A graph presentation of rank at most one, whose relator is not a proper power, has trivial
group. -/
lemma GraphPresentation.subsingleton_π₁ (X : GraphPresentation) (hX : X.rank ≤ 1)
    (h : ¬IsProperPower X.relator) : Subsingleton X.π₁ := by
  have := X.finite_V
  have := X.finite_E
  have hfg := X.connected.fg_pathGroup X.base
  have hrank := X.connected.rank_pathGroup_add_card X.base
  have hle : Group.rank (SerreGraph.PathGroup X.graph X.base) ≤ 1 := by
    unfold GraphPresentation.rank at hX
    omega
  obtain ⟨g, hg⟩ : ∃ g : SerreGraph.PathGroup X.graph X.base, ∀ x, x ∈ Subgroup.zpowers g := by
    obtain ⟨S, hS, hS'⟩ := Group.rank_spec (SerreGraph.PathGroup X.graph X.base)
    rw [← hS, Finset.card_le_one_iff_subset_singleton] at hle
    obtain ⟨g, hg⟩ := hle
    refine ⟨g, fun x ↦ ?_⟩
    have hx : x ∈ Subgroup.closure (S : Set (SerreGraph.PathGroup X.graph X.base)) := by
      rw [hS']; trivial
    rw [Subgroup.zpowers_eq_closure]
    exact Subgroup.closure_mono (by exact_mod_cast hg) hx
  obtain ⟨k, hk⟩ := Subgroup.mem_zpowers_iff.mp (hg X.relator)
  have hk1 : k.natAbs = 1 := by
    by_contra hne
    refine h ?_
    rcases Nat.lt_or_ge k.natAbs 2 with hlt | hge
    · obtain rfl : k = 0 := by omega
      exact isProperPower_iff.mpr ⟨1, 2, le_rfl, by simpa using hk.symm⟩
    · rcases Int.natAbs_eq k with hpos | hneg
      · exact isProperPower_iff.mpr ⟨g, k.natAbs, hge, by rw [← hk, ← zpow_natCast, ← hpos]⟩
      · exact isProperPower_iff.mpr ⟨g⁻¹, k.natAbs, hge, by
          rw [← hk, ← zpow_natCast, inv_zpow, ← zpow_neg, ← hneg]⟩
  refine QuotientGroup.subsingleton_iff.mpr (eq_top_iff.mpr fun x _ ↦ ?_)
  have hmem : X.relator ∈ Subgroup.normalClosure {X.relator} :=
    Subgroup.subset_normalClosure rfl
  have hgmem : g ∈ Subgroup.normalClosure {X.relator} := by
    rcases Int.natAbs_eq k with hpos | hneg
    · rw [hk1] at hpos
      rw [← hk, hpos] at hmem ⊢
      simpa using hmem
    · rw [hk1] at hneg
      rw [← hk, hneg] at hmem ⊢
      simpa using hmem
  exact (Subgroup.zpowers_le.mpr hgmem) (hg x)

variable {X : GraphPresentation} {T : X.graph.SpanningTree} {O : Set X.graph.E}

/-- The presentation of `X.π₁` given by a spanning tree. -/
theorem exists_mulEquiv_presentedGroup (hO : X.graph.IsOrientation O) :
    ∃ E : X.π₁ ≃* PresentedGroup {hol (letter T O) X.rel},
      ∀ ρ : X.graph.Path X.base X.base,
        E (QuotientGroup.mk (.ofPath ρ)) = PresentedGroup.mk _ (hol (letter T O) ρ) := by
  let e := T.pathGroupEquivFreeGroup X.base hO
  refine ⟨QuotientGroup.congr _ _ e ?_, fun ρ ↦ ?_⟩
  · rw [Subgroup.map_normalClosure _ _ e.surjective, Set.image_singleton]
    exact congrArg (fun x ↦ Subgroup.normalClosure {x}) (equiv_ofPath hO X.rel)
  · exact congrArg (PresentedGroup.mk _) (equiv_ofPath hO ρ)

lemma not_isProperPower_hol (hO : X.graph.IsOrientation O) (hX : ¬IsProperPower X.relator) :
    ¬IsProperPower (hol (letter T O) X.rel) := by
  rw [← equiv_ofPath hO, MulEquiv.isProperPower_map_iff]
  exact hX

private lemma exists_path {ι : Type} (v : (rose ι).V) (l : List (ι × Bool)) :
    ∃ p : (rose ι).Path v v, Path.darts (rose ι) p = l := by
  induction l with
  | nil => exact ⟨.nil, Path.darts_nil _ _⟩
  | cons a l ih =>
    obtain ⟨p, hp⟩ := ih
    refine ⟨((rose ι).dart a).toPath.comp p, (Path.darts_comp _ _ _).trans ?_⟩
    exact (congrArg (· ++ _) (Path.darts_toPath _ _)).trans (congrArg₂ List.cons (dart_val _ _) hp)

/-- A cyclically reduced relator is the circuit of a graph presentation. The letters are the edges
outside a spanning tree. -/
theorem exists_graphPresentation {ι : Type} [Finite ι] [DecidableEq ι] {r : FreeGroup ι}
    (hr : FreeGroup.IsCyclicallyReduced r.toWord) (h1 : r ≠ 1) (hpow : ¬IsProperPower r) :
    ∃ (X : GraphPresentation) (T : X.graph.SpanningTree) (O : Set X.graph.E)
      (_ : X.graph.IsOrientation O) (_ : DecidableEq ↥(O \ T.darts)) (ε : ι ≃ ↥(O \ T.darts))
      (e : PresentedGroup {r} ≃* PresentedGroup {hol (letter T O) X.rel}),
      ¬IsProperPower X.relator ∧ (∀ i, e (.of i) = .of (ε i)) ∧
        ∀ S, Omits S r → Omits (ε '' S) (hol (letter T O) X.rel) := by
  classical
  let v : (rose ι).V := PUnit.unit
  obtain ⟨p, hp⟩ := exists_path v r.toWord
  let O : Set (rose ι).E := {e | e.2 = true}
  have hO : (rose ι).IsOrientation O := (isOrientation_iff _ _).mpr fun e ↦ by
    obtain ⟨i, b⟩ := e
    change b = true ↔ ¬(!b) = true
    simp
  let ε : ι ≃ ↥(O \ (roseTree ι).darts) :=
    { toFun i := ⟨(i, true), rfl, fun h ↦ by rw [roseTree_darts] at h; exact h⟩
      invFun e := e.1.1
      left_inv _ := rfl
      right_inv := by
        rintro ⟨⟨i, b⟩, hb, h⟩
        obtain rfl : b = true := hb
        rfl }
  let X : GraphPresentation :=
    { graph := .rose ι
      finite_V := inferInstanceAs (Finite PUnit)
      finite_E := inferInstanceAs (Finite (ι × Bool))
      connected := rose_connected ι
      base := v
      rel := p
      rel_ne_nil := by
        rintro rfl
        rw [Path.darts_nil] at hp
        exact h1 (FreeGroup.toWord_eq_nil_iff.mp hp.symm)
      isCyclicallyReduced := by
        rw [Path.isCyclicallyReduced_iff_isChain, hp]
        have hrev (x y : ι × Bool) (h : x.1 = y.1 → x.2 = y.2) : y ≠ (rose ι).rev x := by
          rintro rfl
          simp at h
        have hchain := hr.isReduced.imp hrev
        exact List.isChain_append.mpr
          ⟨hchain, hchain, fun x hx y hy ↦ hrev x y (hr.2 x hx y hy)⟩ }
  have hrel : hol (letter (roseTree ι) O) X.rel = FreeGroup.freeGroupCongr ε r := by
    have key (l : List (ι × Bool)) : (l.map (letter (roseTree ι) O)).prod =
        FreeGroup.freeGroupCongr ε (.mk l) := by
      induction l with
      | nil => exact (map_one _).symm
      | cons e l ih =>
        have he : letter (roseTree ι) O e = FreeGroup.freeGroupCongr ε (.mk [e]) := by
          have h (i : ι) : letter (roseTree ι) O (i, true) = .of (ε i) :=
            GraphOfGroups.π₁Tree.dartWord_of_mem (ε i).2
          obtain ⟨i, _ | _⟩ := e
          · refine (letter_rev hO (i, true)).trans ?_
            rw [h]
            rfl
          · exact h i
        refine List.prod_cons.trans ?_
        rw [ih, he, ← map_mul, FreeGroup.mul_mk]
        rfl
    exact (congrArg (fun l ↦ (l.map (letter (roseTree ι) O)).prod) hp).trans
      ((key r.toWord).trans (by rw [r.mk_toWord]))
  have hset : FreeGroup.freeGroupCongr ε '' {r} = {hol (letter (roseTree ι) O) X.rel} := by
    rw [Set.image_singleton, hrel]
  refine ⟨X, roseTree ι, O, hO, inferInstance, ε, (PresentedGroup.equivPresentedGroup {r} ε).trans
    (QuotientGroup.quotientMulEquivOfEq (congrArg _ hset)), fun h ↦ hpow ?_, fun i ↦ rfl, ?_⟩
  · rw [← equiv_ofPath hO] at hrel
    rw [← MulEquiv.isProperPower_map_iff (FreeGroup.freeGroupCongr ε), ← hrel,
      MulEquiv.isProperPower_map_iff]
    exact h
  · rintro S ⟨i, hi, hiS⟩
    refine ⟨ε i, ?_, fun ⟨j, hj, h⟩ ↦ hiS (ε.injective h ▸ hj)⟩
    obtain ⟨a, ha, rfl⟩ := List.mem_map.mp hi
    rw [hrel]
    exact List.mem_map.mpr ⟨_, (FreeGroup.toWord_map_of_injective ε.injective r).symm ▸
      List.mem_map_of_mem ha, rfl⟩

end Gersten
