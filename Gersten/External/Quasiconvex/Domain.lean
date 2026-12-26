module

public import Gersten.Magnus.Splitting

/-!
# Domains for a graph without some of its edges

Let `R` be a set of darts of `Γ` that contains a spanning tree. A domain in a cyclic cover of the
graph with the darts `R` gives one for `Γ`, in which the character is zero on the other darts. The
overlaps of the domain contain no lifts of these other darts, and we can choose their spanning trees
in the lift of `R`.
-/

@[expose] public section

open TauCeti SerreGraph

namespace Gersten

/-- The image of a spanning tree under a morphism that is bijective on vertices. -/
lemma exists_spanningTree_image {J U : SerreGraph.{0, 0}} (hU : U.Connected) {i : J.Hom U}
    (hV : Function.Bijective i.mapV) (hE : Function.Injective i.mapE) (T : J.SpanningTree) :
    ∃ T' : U.SpanningTree, T'.darts = i.mapE '' T.darts := by
  obtain ⟨T', hT'⟩ := exists_spanningTree_extending hU hV.1 hE T
  refine ⟨T', Set.Subset.antisymm (fun e he ↦ ?_) (Set.image_subset_iff.mpr hT')⟩
  obtain ⟨u, hu⟩ := hV.2 (U.src e)
  obtain ⟨u', hu'⟩ := hV.2 (U.tgt e)
  have h₁ := T.mapPath_path_of_injective i T' hT' (fun _ _ _ h ↦ hE h) u u'
  have h₂ := T'.eq_path (p := (Quiver.Hom.toPath (U.dart e))) (by
    rw [Path.isReduced_iff_isChain, Path.darts_toPath]
    exact List.isChain_singleton _) (by simpa using he)
  have h₃ : Path.darts _ (push i (T.path u u')) = [e] := by
    have h₄ : Path.darts _ (T'.path (i.mapV u) (i.mapV u')) =
        Path.darts _ (T'.path (U.src e) (U.tgt e)) := by rw [hu, hu']
    rw [← h₂, Path.darts_toPath, dart_val] at h₄
    rw [← h₄]
    exact congrArg _ h₁
  rw [darts_push] at h₃
  obtain ⟨f, hf, rfl⟩ := List.mem_map.mp (h₃ ▸ List.mem_singleton_self e)
  exact ⟨f, T.mem_of_mem_darts_path hf, rfl⟩

variable {Γ : SerreGraph.{0, 0}} {R : Set Γ.E} {hR : ∀ e ∈ R, Γ.rev e ∈ R}

namespace DomainData

variable (D : DomainData (Γ.restrict R hR))

open Classical in
/-- The domain of `Γ` in which the character is zero on the darts outside `R`. -/
noncomputable def extend : DomainData Γ where
  w e := if h : e ∈ R then D.w ⟨e, h⟩ else 0
  K := D.K
  hi e := if h : e ∈ R then D.hi ⟨e, h⟩ else -1
  w_rev e := by
    by_cases h : e ∈ R
    · rw [dite_eq_left h, dite_eq_left (hR e h)]
      exact D.w_rev ⟨e, h⟩
    · have h' : Γ.rev e ∉ R := fun h' ↦ h (by simpa using hR _ h')
      simp [h, h']
  hi_rev e := by
    by_cases h : e ∈ R
    · rw [dite_eq_left h, dite_eq_left (hR e h), dite_eq_left h]
      exact D.hi_rev ⟨e, h⟩
    · have h' : Γ.rev e ∉ R := fun h' ↦ h (by simpa using hR _ h')
      simp [h, h']
  hi_le e := by
    have := D.K_pos
    split_ifs with h
    exacts [D.hi_le _, by omega]
  le_hi e := by
    split_ifs with h
    exacts [D.le_hi _, by simp]
  K_pos := D.K_pos

variable {D}

lemma extend_w {e : Γ.E} (h : e ∈ R) : D.extend.w e = D.w ⟨e, h⟩ := dite_eq_left h

lemma extend_w_of_notMem {e : Γ.E} (h : e ∉ R) : D.extend.w e = 0 := dite_eq_right h

lemma extend_hi {e : Γ.E} (h : e ∈ R) : D.extend.hi e = D.hi ⟨e, h⟩ := dite_eq_left h

lemma extend_hi_of_notMem {e : Γ.E} (h : e ∉ R) : D.extend.hi e = -1 := dite_eq_right h

variable (D) in
/-- The translates of the domain without the other darts. -/
noncomputable def extendHom (s : ℕ) : (D.graph s).Hom (D.extend.graph s) where
  mapV x := ⟨(x.1.1, x.1.2), x.2⟩
  mapE x := ⟨(x.1.1.1, x.1.2), by
    have := x.2
    refine ⟨this.1, ?_, ?_⟩
    · dsimp only
      rw [extend_w x.1.1.2]
      exact this.2.1
    · dsimp only
      rw [extend_hi x.1.1.2]
      exact this.2.2⟩
  map_src _ := rfl
  map_rev x := Subtype.ext (Prod.ext rfl (by
    dsimp [graph]
    rw [extend_w x.1.1.2]))

lemma extendHom_mapV_bijective (s : ℕ) : Function.Bijective (D.extendHom s).mapV :=
  ⟨fun _ _ h ↦ h, fun x ↦ ⟨x, rfl⟩⟩

lemma extendHom_mapE_injective (s : ℕ) : Function.Injective (D.extendHom s).mapE := by
  intro x y h
  exact Subtype.ext (Prod.ext (Subtype.ext (congrArg (fun z ↦ z.1.1) h))
    (congrArg (fun z ↦ z.1.2) h))

lemma mem_range_extendHom {s : ℕ} {x : (D.extend.graph s).E} (hx : x.1.1 ∈ R) :
    x ∈ Set.range (D.extendHom s).mapE := by
  have := x.2
  rw [extend_w hx, extend_hi hx] at this
  exact ⟨⟨(⟨x.1.1, hx⟩, x.1.2), this⟩, rfl⟩

lemma exists_path_mem (h : (D.graph 0).Connected) (s : ℕ) (u u' : (D.extend.graph s).V) :
    ∃ p : (D.extend.graph s).Path u u', ∀ f ∈ Path.darts _ p, f.1.1 ∈ R := by
  obtain ⟨u, rfl⟩ := (extendHom_mapV_bijective s).2 u
  obtain ⟨u', rfl⟩ := (extendHom_mapV_bijective s).2 u'
  obtain ⟨p⟩ := (preconnected_iff _).mp ((connected_iff _).mp (connected_graph h s)).2 u u'
  refine ⟨push (D.extendHom s) p, fun f hf ↦ ?_⟩
  rw [darts_push] at hf
  obtain ⟨g, -, rfl⟩ := List.mem_map.mp hf
  exact g.1.1.2

lemma isTree_extend (h : (D.graph 0).IsTree) : (D.extend.graph 0).IsTree := by
  refine (isTree_iff _).mpr ⟨?_, (isAcyclic_iff _).mpr fun u p hp ↦ ?_⟩
  · obtain ⟨⟨v⟩, -⟩ := (connected_iff _).mp h.connected
    exact (connected_iff _).mpr ⟨⟨v⟩, (preconnected_iff _).mpr fun u u' ↦
      ⟨(exists_path_mem h.connected 0 u u').choose⟩⟩
  · have hrange (e : (D.extend.graph 0).E) : e ∈ Set.range (D.extendHom 0).mapE := by
      refine mem_range_extendHom ?_
      by_contra h'
      have := e.2
      rw [extend_hi_of_notMem h'] at this
      push_cast at this
      omega
    by_contra h₀
    obtain ⟨u', p', hp'⟩ := exists_closed_lift (extendHom_mapV_bijective 0).1 p (fun h' ↦
      h₀ (Path.darts_injective _ (h'.trans (Path.darts_nil _ _).symm))) fun e _ ↦ hrange e
    have hred : Path.IsReduced _ p' := by
      rw [Path.isReduced_iff_isChain, ← hp', List.isChain_map] at hp
      rw [Path.isReduced_iff_isChain]
      exact hp.imp fun e f h hef ↦ h (by rw [hef, (D.extendHom 0).map_rev])
    refine h₀ (Path.darts_injective _ ?_)
    rw [← hp', IsTree.eq_nil_of_isReduced _ h p' hred, Path.darts_nil, Path.darts_nil, List.map_nil]

/-- A spanning tree of `m + 2` translates that lies over `R` and spans both overlaps. -/
lemma exists_spanningTree_extend (h : (D.graph 0).Connected) (m : ℕ) :
    ∃ T : (D.extend.graph (m + 1 + 1)).SpanningTree, (∀ e ∈ T.darts, e.1.1 ∈ R) ∧
      (∀ u u', ∃ p : (D.extend.graph (m + 1)).Path u u',
        ∀ f ∈ Path.darts _ p, (D.extend.incl (m + 1)).mapE f ∈ T.darts) ∧
      ∀ u u', ∃ p : (D.extend.graph (m + 1)).Path u u',
        ∀ f ∈ Path.darts _ p, (D.extend.shift (m + 1)).mapE f ∈ T.darts := by
  obtain ⟨T₀, hi, hj⟩ := D.exists_spanningTree m h
  have hconn (s) : (D.extend.graph s).Connected := by
    obtain ⟨⟨v⟩, -⟩ := (connected_iff _).mp (connected_graph h s)
    exact (connected_iff _).mpr ⟨⟨v⟩, (preconnected_iff _).mpr fun u u' ↦
      ⟨(exists_path_mem h s u u').choose⟩⟩
  obtain ⟨T, hT⟩ := exists_spanningTree_image (hconn _) (extendHom_mapV_bijective (D := D) _)
    (extendHom_mapE_injective _) T₀
  refine ⟨T, ?_, fun u u' ↦ ?_, fun u u' ↦ ?_⟩
  · rw [hT]
    rintro _ ⟨e, -, rfl⟩
    exact e.1.1.2
  · obtain ⟨u, rfl⟩ := (extendHom_mapV_bijective _).2 u
    obtain ⟨u', rfl⟩ := (extendHom_mapV_bijective _).2 u'
    obtain ⟨p, hp⟩ := hi u u'
    refine ⟨push (D.extendHom _) p, fun f hf ↦ ?_⟩
    rw [darts_push] at hf
    obtain ⟨g, hg, rfl⟩ := List.mem_map.mp hf
    exact hT ▸ ⟨_, hp g hg, rfl⟩
  · obtain ⟨u, rfl⟩ := (extendHom_mapV_bijective _).2 u
    obtain ⟨u', rfl⟩ := (extendHom_mapV_bijective _).2 u'
    obtain ⟨p, hp⟩ := hj u u'
    refine ⟨push (D.extendHom _) p, fun f hf ↦ ?_⟩
    rw [darts_push] at hf
    obtain ⟨g, hg, rfl⟩ := List.mem_map.mp hf
    exact hT ▸ ⟨_, hp g hg, rfl⟩

end DomainData

/-- The domain that we use to split `X`. The last property says that the support of the relator is
connected by darts on which the character is zero. -/
theorem exists_domainData_restrict (X : GraphPresentation) {R : Set X.graph.E}
    {hR : ∀ e ∈ R, X.graph.rev e ∈ R} (hconn : (X.graph.restrict R hR).Connected)
    (hrank : 2 ≤ Nat.card (X.graph.restrict R hR).GeomEdge + 1 - Nat.card X.graph.V) :
    ∃ D : DomainData (X.graph.restrict R hR), (D.graph 0).IsTree ∧
      ((Path.darts X.graph X.rel).map D.extend.w).sum = 0 ∧
      ∀ e ∈ Path.darts X.graph X.rel, ∃ p : X.graph.Path (X.graph.src e) (X.graph.tgt e),
        ∀ f ∈ Path.darts X.graph p, D.extend.w f = 0 ∧
          (f ∈ Path.darts X.graph X.rel ∨ X.graph.rev f ∈ Path.darts X.graph X.rel) := by
  classical
  have := X.finite_V
  have := X.finite_E
  have : Finite (X.graph.restrict R hR).E := Subtype.finite
  have : Finite (X.graph.restrict R hR).V := X.finite_V
  obtain ⟨T, hT⟩ := exists_tree X
  let S : Set (X.graph.restrict R hR).E := {e | e.1 ∈ T.darts}
  obtain ⟨T', hT'⟩ := (X.graph.restrict R hR).exists_spanningTree_superset hconn S
    (fun e he ↦ T.rev_mem e.1 he) (by
      refine (isAcyclic_restrict_iff _ _ _).mpr fun u p hp hpS ↦ ?_
      have h₁ := T.eq_path ((X.graph.isReduced_restrictInclusion_mapPath_iff R hR p).mpr hp)
        fun e he ↦ by
          rw [Hom.darts_mapPath] at he
          obtain ⟨d, hd, rfl⟩ := List.mem_map.mp he
          exact hpS d hd
      refine Quiver.Path.eq_nil_of_length_zero p ?_
      rw [← Prefunctor.length_mapPath (X.graph.restrictInclusion R hR).toPrefunctor, h₁,
        T.path_self,
        Quiver.Path.length_nil])
  let L : List (X.graph.restrict R hR).E :=
    (Path.darts X.graph X.rel).filterMap fun e ↦ if h : e ∈ R then some ⟨e, h⟩ else none
  obtain ⟨w, hw, hTw, hgen, hsum⟩ := exists_weights hconn hrank T' L
  obtain ⟨D, rfl, hD⟩ := exists_domainData hw T' hTw hgen
  refine ⟨D, hD, ?_, fun e he ↦ ?_⟩
  · rw [← hsum]
    simp only [L]
    induction Path.darts X.graph X.rel with
    | nil => simp
    | cons e l ih =>
      by_cases h : e ∈ R
      · simp [h, ih, DomainData.extend_w h]
      · simp [h, ih, DomainData.extend_w_of_notMem h]
  · obtain ⟨p, hp⟩ := hT e he
    refine ⟨p, fun f hf ↦ ⟨?_, (hp f hf).2⟩⟩
    by_cases h : f ∈ R
    · rw [DomainData.extend_w h]
      exact hTw _ (hT' (hp f hf).1)
    · exact DomainData.extend_w_of_notMem h

end Gersten
