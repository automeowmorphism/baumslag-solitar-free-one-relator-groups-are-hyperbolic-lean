module

public import Gersten.External.Quasiconvex.Domain
public import Gersten.Magnus.Basis

/-!
# Parts of a cyclic cover

In a union of `s` translates of a domain we keep the lifts of the darts of `R`, and the lifts of the
other darts whose height lies in a set `I`. Gluing two overlaps of such a part gives the base graph.
-/

@[expose] public section

open TauCeti SerreGraph

namespace Gersten

/-- The restriction of a morphism to subgraphs. -/
def restrictHom {Γ Δ : SerreGraph.{0, 0}} (f : Γ.Hom Δ) {S : Set Γ.E} {hS : ∀ e ∈ S, Γ.rev e ∈ S}
    {S' : Set Δ.E} {hS' : ∀ e ∈ S', Δ.rev e ∈ S'} (h : ∀ e ∈ S, f.mapE e ∈ S') :
    (Γ.restrict S hS).Hom (Δ.restrict S' hS') where
  mapV := f.mapV
  mapE e := ⟨f.mapE e.1, h _ e.2⟩
  map_src e := f.map_src e.1
  map_rev e := Subtype.ext (f.map_rev e.1)

/-- A path with darts in `S` is a path of the restricted graph. -/
lemma exists_restrict_path_darts {Γ : SerreGraph.{0, 0}} {S : Set Γ.E}
    (hS : ∀ e ∈ S, Γ.rev e ∈ S) {a b : Γ.V} (p : Γ.Path a b) (hp : ∀ e ∈ Path.darts _ p, e ∈ S) :
    ∃ q : (Γ.restrict S hS).Path a b, (Path.darts _ q).map Subtype.val = Path.darts _ p := by
  obtain ⟨q, hq⟩ := Γ.exists_restrict_path S hS p hp
  exact ⟨q, (Hom.darts_mapPath _ _ q).symm.trans (congrArg _ hq)⟩

variable {Γ : SerreGraph.{0, 0}} {R : Set Γ.E} {hR : ∀ e ∈ R, Γ.rev e ∈ R}

namespace DomainData

variable (D : DomainData (Γ.restrict R hR)) (s : ℕ) (I : Set ℤ)

/-- The lifts of the darts of `R`, and the lifts of the other darts with height in `I`. -/
def partDarts : Set (D.extend.graph s).E := {x | x.1.1 ∈ R ∨ x.1.2 ∈ I}

lemma rev_mem_partDarts : ∀ x ∈ D.partDarts s I, (D.extend.graph s).rev x ∈ D.partDarts s I := by
  intro x hx
  by_cases h : x.1.1 ∈ R
  · exact .inl (hR _ h)
  · refine .inr ?_
    change x.1.2 + D.extend.w x.1.1 ∈ I
    rw [extend_w_of_notMem h, add_zero]
    exact hx.resolve_left h

/-- The graph with these darts. -/
noncomputable abbrev part : SerreGraph.{0, 0} :=
  (D.extend.graph s).restrict (D.partDarts s I) (D.rev_mem_partDarts s I)

/-- The covering map. -/
noncomputable def partProj : (D.part s I).Hom Γ :=
  (D.extend.proj s).comp ((D.extend.graph s).restrictInclusion _ (D.rev_mem_partDarts s I))

variable {s I} {I' : Set ℤ}

/-- The inclusion of `s` translates in `s + 1` translates. -/
noncomputable def partIncl (h : I ⊆ I') : (D.part s I).Hom (D.part (s + 1) I') :=
  restrictHom (D.extend.incl s) fun _ hx ↦ hx.imp id fun hx ↦ h hx

/-- The deck transformation of height one. -/
noncomputable def partShift (h : ∀ n ∈ I, n + 1 ∈ I') : (D.part s I).Hom (D.part (s + 1) I') :=
  restrictHom (D.extend.shift s) fun _ hx ↦ hx.imp id fun hx ↦ h _ hx

variable {D}

instance [Finite Γ.V] : Finite (D.part s I).V := inferInstanceAs (Finite (D.extend.graph s).V)

instance [Finite Γ.E] : Finite (D.part s I).E :=
  inferInstanceAs (Finite (D.partDarts s I))

lemma partIncl_mapE_injective (h : I ⊆ I') : Function.Injective (D.partIncl (s := s) h).mapE :=
  fun _ _ h ↦ Subtype.ext (D.extend.incl_mapE_injective s (congrArg Subtype.val h))

lemma partShift_mapE_injective (h : ∀ n ∈ I, n + 1 ∈ I') :
    Function.Injective (D.partShift (s := s) h).mapE :=
  fun _ _ h ↦ Subtype.ext (D.extend.shift_mapE_injective s (congrArg Subtype.val h))

lemma height_of_notMem {x : (D.extend.graph s).E} (hx : x.1.1 ∉ R) : 0 ≤ x.1.2 ∧ x.1.2 < s := by
  have := x.2
  rw [extend_hi_of_notMem hx] at this
  omega

lemma exists_path_part (h : (D.graph 0).Connected) (u u' : (D.part s I).V) :
    ∃ p : (D.part s I).Path u u', ∀ f ∈ Path.darts _ p, f.1.1.1 ∈ R := by
  obtain ⟨p, hp⟩ := exists_path_mem h s u u'
  obtain ⟨p', hp'⟩ := exists_restrict_path_darts (D.rev_mem_partDarts _ I) p
        fun e he ↦ .inl (hp e he)
  refine ⟨p', fun f hf ↦ hp _ ?_⟩
  rw [← hp']
  exact List.mem_map_of_mem hf

lemma connected_part (h : (D.graph 0).Connected) : (D.part s I).Connected := by
  obtain ⟨⟨v⟩, -⟩ := (connected_iff _).mp (connected_graph h s)
  exact (connected_iff _).mpr ⟨⟨v⟩, (preconnected_iff _).mpr fun u u' ↦
    ⟨(exists_path_part h u u').choose⟩⟩

/-- Gluing the overlaps gives the base graph. The other darts have the heights `α, …, β`. -/
lemma isGluing_part {m : ℕ} {α β : ℤ} (hα : 0 ≤ α) (hαβ : α ≤ β) (hβ : β ≤ m)
    (hi : Set.Icc α (β - 1) ⊆ Set.Icc α β)
    (hj : ∀ n ∈ Set.Icc α (β - 1), n + 1 ∈ Set.Icc α β) :
    IsGluing (D.partIncl (s := m) hi) (D.partShift hj) (D.partProj (m + 1) (Set.Icc α β)) := by
  have hg := D.extend.isGluing m
  -- a lift at height `n` of a dart outside `R`
  let lift (e : Γ.E) (he : e ∉ R) (s : ℕ) (n : ℤ) (h₀ : 0 ≤ n) (hn : n < s) :
      (D.extend.graph s).E :=
    ⟨(e, n), h₀, by simpa [extend_w_of_notMem he] using h₀, by
      dsimp only; rw [extend_hi_of_notMem he]; omega⟩
  have hlift {e : Γ.E} (he : e ∉ R) {n : ℤ} (hn : n ∈ Set.Icc α β) :
      0 ≤ n ∧ n < (m + 1 : ℕ) := by
    have := hn.1
    have := hn.2
    push_cast
    omega
  refine ⟨hg.mapV_eq, fun e ↦ hg.mapE_eq e.1, fun e ↦ ?_, hg.exists_potential, hg.descend_V,
    fun {N} F hF ↦ ?_⟩
  · by_cases he : e ∈ R
    · obtain ⟨x, rfl⟩ := hg.mapE_surjective e
      exact ⟨⟨x, .inl he⟩, rfl⟩
    · have hn : α ∈ Set.Icc α β := ⟨le_rfl, hαβ⟩
      exact ⟨⟨lift e he _ α (hlift he hn).1 (hlift he hn).2, .inr hn⟩, rfl⟩
  · classical
    let F' : (D.extend.graph (m + 1)).E → N := fun x ↦ if h : x.1.1 ∈ R then F ⟨x, .inl h⟩ else
      F ⟨lift x.1.1 h _ α (hlift h ⟨le_rfl, hαβ⟩).1 (hlift h ⟨le_rfl, hαβ⟩).2, .inr ⟨le_rfl, hαβ⟩⟩
    obtain ⟨g, hg⟩ := hg.descend_E F' fun e ↦ by
      by_cases h : e.1.1 ∈ R
      · refine (dite_eq_left h).trans (Eq.trans ?_ (dite_eq_left h).symm)
        exact hF ⟨e, .inl h⟩
      · refine (dite_eq_right h).trans (Eq.trans ?_ (dite_eq_right h).symm)
        rfl
    refine ⟨g, fun x ↦ (hg x.1).trans ?_⟩
    by_cases h : x.1.1.1 ∈ R
    · exact dite_eq_left h
    · refine (dite_eq_right h).trans ?_
      have key (k : ℕ) (hk : α + k ∈ Set.Icc α β) :
          F ⟨lift x.1.1.1 h _ (α + k) (hlift h hk).1 (hlift h hk).2, .inr hk⟩ =
            F ⟨lift x.1.1.1 h _ α (hlift h ⟨le_rfl, hαβ⟩).1 (hlift h ⟨le_rfl, hαβ⟩).2,
              .inr ⟨le_rfl, hαβ⟩⟩ := by
        induction k with
        | zero => exact congrArg F (Subtype.ext (Subtype.ext (Prod.ext rfl (add_zero α))))
        | succ k ih =>
          have hk' := hk.2
          push_cast at hk'
          rw [← ih ⟨by omega, by omega⟩]
          have := hF ⟨lift x.1.1.1 h m (α + k) (by omega) (by omega),
            .inr (show α + k ∈ Set.Icc α (β - 1) from ⟨by omega, by omega⟩)⟩
          refine Eq.trans ?_ this.symm
          refine congrArg F (Subtype.ext (Subtype.ext (Prod.ext rfl ?_)))
          simp [partShift, restrictHom, shift, lift, add_assoc]
      have hx := x.2.resolve_left h
      obtain ⟨k, hk⟩ := Int.le.dest hx.1
      rw [← key k (hk ▸ hx)]
      refine congrArg F (Subtype.ext (Subtype.ext (Prod.ext rfl ?_)))
      exact hk

/-- A spanning tree of the part over `R` that we use to choose letters. It spans both overlaps, if
these are not trees. -/
lemma exists_spanningTree_part (h : (D.graph 0).IsTree) (m : ℕ) {I : Set ℤ} (hi : I ⊆ I')
    (hj : ∀ n ∈ I, n + 1 ∈ I') : ∃ T : (D.part (m + 1) I').SpanningTree,
      (∀ e ∈ T.darts, e.1.1.1 ∈ R) ∧ ((D.part m I).IsAcyclic ∨
        (∀ u u', ∃ p : (D.part m I).Path u u',
          ∀ f ∈ Path.darts _ p, (D.partIncl hi).mapE f ∈ T.darts) ∧
        ∀ u u', ∃ p : (D.part m I).Path u u',
          ∀ f ∈ Path.darts _ p, (D.partShift hj).mapE f ∈ T.darts) := by
  have hrestr {s : ℕ} {T₀ : (D.extend.graph s).SpanningTree} (hT₀ : ∀ e ∈ T₀.darts, e.1.1 ∈ R) :
      ∃ T : (D.part s I').SpanningTree, ∀ e, e ∈ T.darts ↔ e.1 ∈ T₀.darts :=
    ⟨T₀.restrict _ _ fun e he ↦ .inl (hT₀ e he), fun _ ↦ T₀.mem_restrict_darts ..⟩
  obtain _ | m := m
  · obtain ⟨T₁⟩ := SerreGraph.exists_spanningTree _ (connected_graph h.connected 1)
    have hconn : (D.extend.graph 1).Connected := by
      obtain ⟨⟨v⟩, -⟩ := (connected_iff _).mp (connected_graph h.connected 1)
      exact (connected_iff _).mpr ⟨⟨v⟩, (preconnected_iff _).mpr fun u u' ↦
        ⟨(exists_path_mem h.connected 1 u u').choose⟩⟩
    obtain ⟨T₀, hT₀⟩ := exists_spanningTree_image hconn (extendHom_mapV_bijective (D := D) _)
      (extendHom_mapE_injective _) T₁
    have hT₀' : ∀ e ∈ T₀.darts, e.1.1 ∈ R := by
      rw [hT₀]
      rintro _ ⟨e, -, rfl⟩
      exact e.1.1.2
    obtain ⟨T, hT⟩ := hrestr hT₀'
    refine ⟨T, fun e he ↦ hT₀' _ ((hT e).mp he), .inl ((isAcyclic_iff _).mpr fun u p hp ↦ ?_)⟩
    have := (isTree_extend h).isAcyclic
    refine Quiver.Path.eq_nil_of_length_zero p ?_
    have h₁ := (isAcyclic_iff _).mp this u _
      (((D.extend.graph 0).isReduced_restrictInclusion_mapPath_iff _ _ p).mpr hp)
    have h₂ := congrArg Quiver.Path.length h₁
    rw [Prefunctor.length_mapPath] at h₂
    exact h₂
  · obtain ⟨T₀, hT₀, hTi, hTj⟩ := exists_spanningTree_extend h.connected m
    obtain ⟨T, hT⟩ := hrestr hT₀
    refine ⟨T, fun e he ↦ hT₀ _ ((hT e).mp he), .inr ⟨fun u u' ↦ ?_, fun u u' ↦ ?_⟩⟩
    · obtain ⟨p, hp⟩ := hTi u u'
      obtain ⟨p', hp'⟩ := exists_restrict_path_darts (D.rev_mem_partDarts _ I) p
        fun e he ↦ .inl (hT₀ _ (hp e he))
      refine ⟨p', fun f hf ↦ (hT _).mpr (hp _ ?_)⟩
      rw [← hp']
      exact List.mem_map_of_mem hf
    · obtain ⟨p, hp⟩ := hTj u u'
      obtain ⟨p', hp'⟩ := exists_restrict_path_darts (D.rev_mem_partDarts _ I) p
        fun e he ↦ .inl (hT₀ _ (hp e he))
      refine ⟨p', fun f hf ↦ (hT _).mpr (hp _ ?_)⟩
      rw [← hp']
      exact List.mem_map_of_mem hf

end DomainData

end Gersten
