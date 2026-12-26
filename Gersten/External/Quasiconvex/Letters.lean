module

public import Gersten.External.Quasiconvex.Avoid
public import Gersten.External.Quasiconvex.Subset
public import Gersten.Magnus.GraphPresentation
public import TauCeti.Combinatorics.Graph.Serre.AddEdge
import TauCeti.GroupTheory.GraphOfGroups.Rank

/-!
# Letters and loops

A spanning tree of `X` gives a presentation of `X.π₁` with one relator. We compare its letter
subgroups with the subgroups of loops that avoid an edge.
-/

public section

open TauCeti SerreGraph

namespace Gersten

variable {X : GraphPresentation} {T : X.graph.SpanningTree} {O : Set X.graph.E}

lemma card_letters (hO : X.graph.IsOrientation O) : Nat.card ↥(O \ T.darts) = X.rank := by
  have := X.finite_V
  have := X.finite_E
  have := (T.fg_pathGroup_iff X.base hO).mpr inferInstance
  have h := X.connected.rank_pathGroup_add_card X.base
  rw [T.rank_pathGroup X.base hO] at h
  unfold GraphPresentation.rank
  omega

/-- The loops with darts in `W` give the letters in `W`. -/
lemma map_loopSubgroup (hO : X.graph.IsOrientation O) {W : Set X.graph.E}
    (hW : ∀ e ∈ W, X.graph.rev e ∈ W) (hT : T.darts ⊆ W)
    {E : X.π₁ ≃* PresentedGroup {hol (letter T O) X.rel}}
    (hE : ∀ ρ : X.graph.Path X.base X.base,
      E (QuotientGroup.mk (.ofPath ρ)) = PresentedGroup.mk _ (hol (letter T O) ρ)) :
    (loopSubgroup X W hW).map E.toMonoidHom =
      letterSubgroup (hol (letter T O) X.rel) (lettersIn T O W) := by
  rw [letterSubgroup_eq_map]
  refine le_antisymm ?_ ?_
  · rintro _ ⟨_, h, rfl⟩
    obtain ⟨ρ, hρ, rfl⟩ := mem_loopSubgroup.mp h
    exact ⟨_, hol_mem_closure_lettersIn hW ρ hρ, (hE ρ).symm⟩
  · rintro _ ⟨x, hx, rfl⟩
    rw [lettersIn_eq hW] at hx
    obtain ⟨α, rfl⟩ := exists_path_of_mem_closure hO (exists_path_restrict hW hT) hx X.base
    refine ⟨_, mem_loopSubgroup.mpr ⟨push (X.graph.restrictInclusion W hW) α, fun e he ↦ ?_, rfl⟩,
      hE _⟩
    replace he : e ∈ (Path.darts _ α).map Subtype.val :=
      darts_push (X.graph.restrictInclusion W hW) α ▸ he
    obtain ⟨f, -, rfl⟩ := List.mem_map.mp he
    exact f.2

/-- Deleting the edge of a letter leaves a connected graph that contains the tree. -/
lemma darts_subset_deleteEdge (d : ↥(O \ T.darts)) :
    T.darts ⊆ {e | X.graph.toGeomEdge e ≠ X.graph.toGeomEdge d.1} := by
  intro e he h
  rcases X.graph.toGeomEdge_eq_toGeomEdge_iff.mp h with h | h
  · exact d.2.2 (h ▸ he)
  · exact d.2.2 (h ▸ T.rev_mem e he)

lemma lettersIn_deleteEdge (hO : X.graph.IsOrientation O) (d : ↥(O \ T.darts)) :
    lettersIn T O {e | X.graph.toGeomEdge e ≠ X.graph.toGeomEdge d.1} = {d}ᶜ := by
  ext l
  rw [mem_lettersIn, Set.mem_compl_singleton_iff]
  refine not_congr ⟨fun h ↦ ?_, fun h ↦ h ▸ rfl⟩
  exact Subtype.ext (congrArg (fun x : O ↦ x.1) (hO.bijective_toGeomEdge.1
    (a₁ := ⟨l.1, l.2.1⟩) (a₂ := ⟨d.1, d.2.1⟩) h))

lemma connected_deleteEdge (d : ↥(O \ T.darts)) : (X.graph.deleteEdge d.1).Connected :=
  (nonempty_spanningTree_iff _).mp ⟨T.restrict _ _ (darts_subset_deleteEdge d)⟩

/-- The relator passes the edge of each of its letters. -/
lemma exists_mem_rel_notMem_deleteEdge (hO : X.graph.IsOrientation O) [DecidableEq ↥(O \ T.darts)]
    {d : ↥(O \ T.darts)} (hd : d ∈ (hol (letter T O) X.rel).toWord.map Prod.fst) :
    ∃ e ∈ Path.darts _ X.rel, e ∉ {e | X.graph.toGeomEdge e ≠ X.graph.toGeomEdge d.1} := by
  by_contra! h
  have h₁ := hol_mem_closure_lettersIn (T := T) (O := O) (fun e he ↦ by simpa using he) X.rel h
  rw [lettersIn_deleteEdge hO] at h₁
  exact mem_of_mem_toWord h₁ hd rfl

end Gersten
