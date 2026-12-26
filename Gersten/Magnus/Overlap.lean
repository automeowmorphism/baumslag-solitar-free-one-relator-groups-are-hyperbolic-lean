module

public import Gersten.Magnus.Basis
public import Gersten.Magnus.Domain
public import Gersten.Magnus.HNN

/-!
# The two overlaps of a domain

We choose one basis for both overlaps, and turn the gluing of a domain along its overlaps into an
HNN extension of a one-relator group.
-/

@[expose] public section

open TauCeti SerreGraph

namespace Gersten

variable {J₀ J U : SerreGraph.{0, 0}}

/-- The paths in the image of an injective morphism lift. -/
lemma exists_lift {i : J.Hom U} (hV : Function.Injective i.mapV) {a b : U.V} (p : U.Path a b)
    (hp : ∀ e ∈ Path.darts U p, e ∈ Set.range i.mapE) {u : J.V} (hu : i.mapV u = a) :
    ∃ (u' : J.V) (p' : J.Path u u'), i.mapV u' = b ∧
      (Path.darts J p').map i.mapE = Path.darts U p := by
  induction p with
  | nil => exact ⟨u, .nil, hu, by simp⟩
  | cons p e ih =>
    obtain ⟨e, rfl, rfl⟩ := e
    obtain ⟨u', p', hu', hp'⟩ := ih fun f hf ↦ hp f (by simp [hf])
    obtain ⟨f, rfl⟩ := hp e (by simp)
    obtain rfl : J.src f = u' := hV (by rw [hu', i.map_src])
    exact ⟨J.tgt f, p'.cons (J.dart f), (Hom.map_tgt J i f).symm, by simp [hp']⟩

/-- The circuits in the image of an injective morphism lift. -/
lemma exists_closed_lift {i : J.Hom U} (hV : Function.Injective i.mapV) {a : U.V} (p : U.Path a a)
    (h0 : Path.darts U p ≠ []) (hp : ∀ e ∈ Path.darts U p, e ∈ Set.range i.mapE) :
    ∃ (u : J.V) (p' : J.Path u u), (Path.darts J p').map i.mapE = Path.darts U p := by
  obtain ⟨f, hf⟩ := hp _ (List.head_mem h0)
  have hu : i.mapV (J.src f) = a := by
    rw [← i.map_src, hf]
    exact Path.src_eq_of_mem_head?_darts U p (List.head_mem_head? h0)
  obtain ⟨u', p', hu', hp'⟩ := exists_lift hV p hp hu
  obtain rfl : J.src f = u' := hV (hu.trans hu'.symm)
  exact ⟨_, p', hp'⟩

/-- A spanning tree of a subgraph extends to a spanning tree. -/
lemma exists_spanningTree_extending (hU : U.Connected) {i : J.Hom U}
    (hV : Function.Injective i.mapV) (hE : Function.Injective i.mapE) (T : J.SpanningTree) :
    ∃ T' : U.SpanningTree, ∀ e ∈ T.darts, i.mapE e ∈ T'.darts := by
  have hS : ∀ e ∈ i.mapE '' T.darts, U.rev e ∈ i.mapE '' T.darts := by
    rintro _ ⟨e, he, rfl⟩
    exact ⟨J.rev e, T.rev_mem e he, i.map_rev e⟩
  obtain ⟨T', hT'⟩ := U.exists_spanningTree_superset hU (i.mapE '' T.darts) hS <| by
    rw [isAcyclic_iff]
    intro u p hp
    refine Path.darts_injective _ ?_
    rw [Path.darts_nil]
    by_contra h0
    let p₁ : U.Path u u := (U.restrictInclusion _ hS).toPrefunctor.mapPath p
    have hd : Path.darts U p₁ = (Path.darts _ p).map Subtype.val := Hom.darts_mapPath _ _ p
    have hp₁ : Path.IsReduced U p₁ := (isReduced_restrictInclusion_mapPath_iff U _ hS p).mpr hp
    obtain ⟨v, p', hp'⟩ := exists_closed_lift hV p₁ (by simpa [hd] using h0) fun e he ↦ by
      rw [hd] at he
      obtain ⟨⟨_, f, -, rfl⟩, -, rfl⟩ := List.mem_map.mp he
      exact ⟨f, rfl⟩
    have hred : Path.IsReduced J p' := by
      rw [Path.isReduced_iff_isChain, ← hp', List.isChain_map] at hp₁
      rw [Path.isReduced_iff_isChain]
      exact hp₁.imp fun e f h hef ↦ h (by rw [hef, i.map_rev])
    have := T.eq_path hred fun e he ↦ by
      have : i.mapE e ∈ Path.darts U p₁ := hp' ▸ List.mem_map_of_mem he
      rw [hd] at this
      obtain ⟨⟨_, f, hf, rfl⟩, -, hfe⟩ := List.mem_map.mp this
      exact hE hfe ▸ hf
    rw [this, T.path_self, Path.darts_nil, List.map_nil, hd] at hp'
    exact h0 (List.map_eq_nil_iff.mp hp'.symm)
  exact ⟨T', fun e he ↦ hT' ⟨e, he, rfl⟩⟩

/-- Let the spanning tree `T` contain a spanning tree of the subgraph `J₀` of `J`. If all edges at
the other vertices of `J` lie in `J`, then `T` spans `J`. -/
lemma exists_tree_path {a : J₀.Hom J} {i : J.Hom U} (hV : Function.Injective i.mapV)
    (T₀ : J₀.SpanningTree) (T : U.SpanningTree) (hT : ∀ e ∈ T₀.darts, i.mapE (a.mapE e) ∈ T.darts)
    (z : J₀.V)
    (h : ∀ u, u ∈ Set.range a.mapV ∨ ∀ e, U.tgt e = i.mapV u → e ∈ Set.range i.mapE) (u u' : J.V) :
    ∃ p : J.Path u u', ∀ f ∈ Path.darts J p, i.mapE f ∈ T.darts := by
  have key {y : U.V} (p : U.Path (i.mapV (a.mapV z)) y) (hp : ∀ e ∈ Path.darts U p, e ∈ T.darts) :
      ∀ u, i.mapV u = y → ∃ p : J.Path (a.mapV z) u, ∀ f ∈ Path.darts J p, i.mapE f ∈ T.darts := by
    induction p with
    | nil =>
      intro u hu
      obtain rfl := hV hu
      exact ⟨.nil, by simp⟩
    | cons p e ih =>
      obtain ⟨e, rfl, rfl⟩ := e
      intro u hu
      rcases h u with ⟨v, rfl⟩ | h
      · refine ⟨push a (T₀.path z v), fun f hf ↦ ?_⟩
        rw [darts_push] at hf
        obtain ⟨g, hg, rfl⟩ := List.mem_map.mp hf
        exact hT g (T₀.mem_of_mem_darts_path hg)
      · obtain ⟨f, rfl⟩ := h e hu.symm
        obtain rfl : J.tgt f = u := hV (by rw [hu, i.map_tgt])
        obtain ⟨p', hp'⟩ := ih (fun f hf ↦ hp f (by simp [hf])) (J.src f) (i.map_src f).symm
        exact ⟨p'.cons (J.dart f), by simpa [or_imp, forall_and] using ⟨hp', hp _ (by simp)⟩⟩
  have key' (u) := key (T.path _ (i.mapV u)) (fun e he ↦ T.mem_of_mem_darts_path he) u rfl
  obtain ⟨p, hp⟩ := key' u
  obtain ⟨p', hp'⟩ := key' u'
  refine ⟨p.reverse.comp p', fun f hf ↦ ?_⟩
  rw [Path.darts_comp, List.mem_append, Path.darts_reverse] at hf
  rcases hf with hf | hf
  · obtain ⟨g, hg, rfl⟩ : ∃ g ∈ Path.darts J p, J.rev g = f := by simpa using hf
    rw [i.map_rev]
    exact T.rev_mem _ (hp g hg)
  · exact hp' f hf

/-- The HNN splitting of `mag:splitting`, in a presentation `⟨ι | r⟩` of the vertex group in which
the two overlaps are generated by the letters `S` and `S'`. -/
theorem IsGluing.exists_hnnExtension {X : GraphPresentation} {i j : J.Hom U}
    {p : U.Hom X.graph} (h : IsGluing i j p) (hJ : J.Connected) (hU : U.Connected)
    (hi : Function.Injective i.mapE) (hj : Function.Injective j.mapE) {x₀ : J.V}
    (hx₀ : p.mapV (i.mapV x₀) = X.base) (q : U.Path (i.mapV x₀) (j.mapV x₀)) {b : U.V}
    {l : U.Path b b} (hl : (Path.darts U l).map p.mapE = Path.darts X.graph X.rel)
    (hlr : Path.IsCyclicallyReduced U l) (T : U.SpanningTree) {O : Set U.E}
    (hO : U.IsOrientation O) [DecidableEq ↥(O \ T.darts)] {S S' : Set ↥(O \ T.darts)}
    (hS : ∀ x, x ∈ Subgroup.closure (FreeGroup.of '' S) ↔
      ∃ α : J.Path x₀ x₀, hol (letter T O) (push i α) = x)
    (hS' : ∀ x, x ∈ Subgroup.closure (FreeGroup.of '' S') ↔
      ∃ α : J.Path x₀ x₀, hol (letter T O) ((q.comp (push j α)).comp q.reverse) = x)
    (hr : Omits S (hol (letter T O) l)) (hr' : Omits S' (hol (letter T O) l)) :
    ∃ φ : letterSubgroup (hol (letter T O) l) S ≃* letterSubgroup (hol (letter T O) l) S',
      (∀ a : letterSubgroup (hol (letter T O) l) S, ∃ α : J.Path x₀ x₀,
        (a : PresentedGroup {hol (letter T O) l}) =
        PresentedGroup.mk _ (hol (letter T O) (push i α)) ∧
        (φ a : PresentedGroup {hol (letter T O) l}) =
          PresentedGroup.mk _ (hol (letter T O) ((q.comp (push j α)).comp q.reverse))) ∧
      ∃ F : HNNExtension (PresentedGroup {hol (letter T O) l}) _ _ φ ≃* X.π₁,
        (∀ (α : U.Path (i.mapV x₀) (i.mapV x₀)) (ρ : X.graph.Path X.base X.base),
          Path.darts _ ρ = (Path.darts _ α).map p.mapE →
            F (.of (PresentedGroup.mk _ (hol (letter T O) α))) = QuotientGroup.mk (.ofPath ρ)) ∧
        ∀ ρ : X.graph.Path X.base X.base, Path.darts _ ρ = (Path.darts _ q).map p.mapE →
          F HNNExtension.t = QuotientGroup.mk (.ofPath ρ) := by
  set r := hol (letter T O) l
  have hcr : FreeGroup.IsCyclicallyReduced r.toWord := isCyclicallyReduced_toWord hO hlr
  let E := T.pathGroupEquivFreeGroup (i.mapV x₀) hO
  have hE (α) : E (.ofPath α) = hol (letter T O) α := equiv_ofPath hO α
  -- the two embeddings of the edge group in the free group
  let f₁ : PathGroup J x₀ →* FreeGroup ↥(O \ T.darts) := E.toMonoidHom.comp (PathGroup.map i rfl)
  let f₂ : PathGroup J x₀ →* FreeGroup ↥(O \ T.darts) := E.toMonoidHom.comp
    ((PathGroup.mulEquivOfPath q).symm.toMonoidHom.comp (PathGroup.map j rfl))
  have hf₁ (α) : f₁ (.ofPath α) = hol (letter T O) (push i α) := by
    change E (PathGroup.map i rfl (.ofPath α)) = _
    rw [map_ofPath, hE]
  have hf₂ (α) : f₂ (.ofPath α) = hol (letter T O) ((q.comp (push j α)).comp q.reverse) := by
    change E ((PathGroup.mulEquivOfPath q).symm (PathGroup.map j rfl (.ofPath α))) = _
    rw [map_ofPath, PathGroup.mulEquivOfPath_symm, PathGroup.mulEquivOfPath_ofPath, hE,
      Quiver.Path.reverse_reverse]
  have hf₁i : Function.Injective f₁ :=
    E.injective.comp (PathGroup.map_injective i (fun _ _ _ h ↦ hi h) rfl)
  have hf₂i : Function.Injective f₂ := E.injective.comp
    ((PathGroup.mulEquivOfPath q).symm.injective.comp
      (PathGroup.map_injective j (fun _ _ _ h ↦ hj h) rfl))
  have key {f : PathGroup J x₀ →* FreeGroup ↥(O \ T.darts)} (hf : Function.Injective f)
      {S : Set ↥(O \ T.darts)} (hr : Omits S r)
      (hS : ∀ x, x ∈ Subgroup.closure (FreeGroup.of '' S) ↔ ∃ α, f (.ofPath α) = x) :
      ∃ ψ : PathGroup J x₀ ≃* letterSubgroup r S, ∀ g, (ψ g : PresentedGroup {r}) =
        PresentedGroup.mk {r} (f g) := by
    let f' := (PresentedGroup.mk {r}).comp f
    have hf' : Function.Injective f' := by
      rw [injective_iff_map_eq_one]
      intro g hg
      induction g using PathGroup.induction_on with | h α => ?_
      exact (injective_iff_map_eq_one f).mp hf _
        (eq_one_of_mk_eq_one hcr hr ((hS _).mpr ⟨α, rfl⟩) hg)
    have hrange : f'.range = letterSubgroup r S := by
      have : f.range = Subgroup.closure (FreeGroup.of '' S) := by
        ext x
        rw [hS]
        refine ⟨?_, fun ⟨α, hα⟩ ↦ ⟨_, hα⟩⟩
        rintro ⟨g, rfl⟩
        obtain ⟨α, rfl⟩ := PathGroup.ofPath_surjective g
        exact ⟨α, rfl⟩
      rw [MonoidHom.range_comp, this, MonoidHom.map_closure, Set.image_image]
      rfl
    exact ⟨(MonoidHom.ofInjective hf').trans (MulEquiv.subgroupCongr hrange), fun g ↦ rfl⟩
  obtain ⟨ψ₁, hψ₁⟩ := key hf₁i hr (by simpa only [hf₁] using hS)
  obtain ⟨ψ₂, hψ₂⟩ := key hf₂i hr' (by simpa only [hf₂] using hS')
  refine ⟨ψ₁.symm.trans ψ₂, fun a ↦ ?_, ?_⟩
  · obtain ⟨g, rfl⟩ := ψ₁.surjective a
    obtain ⟨α, rfl⟩ := PathGroup.ofPath_surjective g
    exact ⟨α, by rw [hψ₁, hf₁], by
      rw [MulEquiv.trans_apply, MulEquiv.symm_apply_apply, hψ₂, hf₂]⟩
  obtain ⟨c⟩ := U.preconnected_iff.mp (U.connected_iff.mp hU).2 (i.mapV x₀) b
  suffices ∃ F : HNNExtension (PresentedGroup {r}) _ _ (ψ₁.symm.trans ψ₂) ≃* X.π₁,
      (∀ (α : U.Path (i.mapV x₀) (i.mapV x₀)) (ρ : X.graph.Path X.base X.base),
        Path.darts _ ρ = (Path.darts _ α).map p.mapE →
          F (.of (((PresentedGroup.mk {r}).comp E.toMonoidHom) (.ofPath α))) =
            QuotientGroup.mk (.ofPath ρ)) ∧
      ∀ ρ : X.graph.Path X.base X.base, Path.darts _ ρ = (Path.darts _ q).map p.mapE →
        F HNNExtension.t = QuotientGroup.mk (.ofPath ρ) by
    obtain ⟨F, hF, hF'⟩ := this
    refine ⟨F, fun α ρ hρ ↦ ?_, hF'⟩
    rw [← hF α ρ hρ, ← hE]
    rfl
  refine h.exists_mulEquiv_hnnExtension hJ hU hx₀ q l hl c
    ((PresentedGroup.mk {r}).comp E.toMonoidHom)
    ((PresentedGroup.mk_surjective _).comp E.surjective) ?_ ?_ ?_
  · have hconj : E (.ofPath ((c.comp l).comp c.reverse)) =
        hol (letter T O) c * r * (hol (letter T O) c)⁻¹ := by
      rw [hE, hol_comp, hol_comp, hol_reverse (letter_rev hO)]
    have hnc : Subgroup.normalClosure {r} =
        (Subgroup.normalClosure {.ofPath ((c.comp l).comp c.reverse)}).map E.toMonoidHom := by
      rw [Subgroup.map_normalClosure _ _ E.surjective, Set.image_singleton]
      change _ = Subgroup.normalClosure {E _}
      rw [hconj]
      refine le_antisymm (Subgroup.normalClosure_le_normal ?_)
        (Subgroup.normalClosure_le_normal ?_) <;> rintro _ rfl
      · have := (Subgroup.normalClosure_normal (s := {hol (letter T O) c * r *
          (hol (letter T O) c)⁻¹})).conj_mem _ (Subgroup.subset_normalClosure rfl)
          (hol (letter T O) c)⁻¹
        simpa [mul_assoc] using this
      · exact Subgroup.normalClosure_normal.conj_mem _ (Subgroup.subset_normalClosure rfl) _
    ext g
    refine (PresentedGroup.mk_eq_one_iff).trans ?_
    rw [hnc]
    exact Subgroup.mem_map_iff_mem E.injective
  · intro a
    obtain ⟨g, rfl⟩ := ψ₁.surjective a
    obtain ⟨α, rfl⟩ := PathGroup.ofPath_surjective g
    refine ⟨α, ?_⟩
    rw [hψ₁, hf₁]
    exact congrArg _ (hE _)
  · intro α
    have h1 : PresentedGroup.mk {r} (E (.ofPath (push i α))) = ψ₁ (.ofPath α) := by
      rw [hψ₁, hf₁, hE]
    refine ⟨(congrArg (· ∈ letterSubgroup r S) h1).mpr (SetLike.coe_mem _), ?_⟩
    have h2 : (⟨_, (congrArg (· ∈ letterSubgroup r S) h1).mpr (SetLike.coe_mem _)⟩ :
      letterSubgroup r S) = ψ₁ (.ofPath α) := Subtype.ext h1
    refine (congrArg (fun x ↦ ((ψ₁.symm.trans ψ₂) x : PresentedGroup {r})) h2).trans ?_
    rw [MulEquiv.trans_apply, MulEquiv.symm_apply_apply, hψ₂, hf₂]
    exact congrArg _ (hE _).symm

end Gersten
