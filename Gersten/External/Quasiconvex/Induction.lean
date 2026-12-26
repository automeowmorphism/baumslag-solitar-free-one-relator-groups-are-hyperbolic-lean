module

public import Gersten.Main
public import Gersten.External.Quasiconvex.Letters
import Gersten.CombinationProof
import Gersten.External.Flaring.Main
import Gersten.External.Inert
import Gersten.External.Quasiconvex.Projection
import Gersten.External.Quasiconvex.Split
import Gersten.Hyperbolic
import Gersten.Magnus.GraphPresentation
import Gersten.Relator
import PaperLib.GroupTheory.OneRelator.Magnus
import TauCeti.Combinatorics.Graph.Serre.Card

/-!
# Letter subgroups are quasiconvex

We prove by induction on the complexity that the group of a graph presentation is hyperbolic and
that its letter subgroups are quasiconvex. The two statements need each other. The edge groups of
the splitting are letter subgroups of a simpler group, and the projection argument for the letter
subgroups needs the hyperbolic HNN extension.
-/

public section

open TauCeti SerreGraph
open scoped Pointwise

namespace Gersten

/-- The conclusion of the induction. -/
private def IsGood (X : GraphPresentation) : Prop :=
  IsHyperbolic X.π₁ ∧ ∀ (T : X.graph.SpanningTree) (O : Set X.graph.E)
    (_ : X.graph.IsOrientation O) (_ : DecidableEq ↥(O \ T.darts)) (S : Set ↥(O \ T.darts)),
    Omits S (hol (letter T O) X.rel) →
      (letterSubgroup (hol (letter T O) X.rel) S).IsWordQuasiconvex

/-- If every element of `T` is commensurate with a conjugate only in the obvious way, then the same
holds in an isomorphic group. -/
private lemma isCyclic_inf_of_map {G H : Type*} [Group G] [Group H] (e : G ≃* H) {M : Subgroup G}
    {g : G} (h : IsCyclic ↥(M.map e.toMonoidHom ⊓ MulAut.conj (e g) • M.map e.toMonoidHom)) :
    IsCyclic ↥(M ⊓ MulAut.conj g • M) := by
  have hmem (x : ↥(M ⊓ MulAut.conj g • M)) :
      e x ∈ M.map e.toMonoidHom ⊓ MulAut.conj (e g) • M.map e.toMonoidHom := by
    obtain ⟨x, hx, hx'⟩ := x
    refine ⟨⟨x, hx, rfl⟩, ?_⟩
    obtain ⟨y, hy, rfl⟩ := hx'
    exact ⟨e y, ⟨y, hy, rfl⟩, by simp⟩
  let f : ↥(M ⊓ MulAut.conj g • M) →*
      ↥(M.map e.toMonoidHom ⊓ MulAut.conj (e g) • M.map e.toMonoidHom) :=
    (e.toMonoidHom.comp (Subgroup.subtype _)).codRestrict _ hmem
  exact isCyclic_of_injective f fun x y hxy ↦
    Subtype.ext (e.injective (congrArg Subtype.val hxy))

variable {X U : GraphPresentation} {T : U.graph.SpanningTree} {O : Set U.graph.E}
  [DecidableEq ↥(O \ T.darts)] {S S' : Set ↥(O \ T.darts)}

/-- The hypotheses of the combination theorem for a splitting over a good graph presentation. -/
private lemma IsGood.isRestricted (hconj : CollinsConjugate) (hinert : LetterSubgroupInert)
    (hU : IsGood U) (hpow : ¬IsProperPower U.relator) (hO : U.graph.IsOrientation O)
    (φ : letterSubgroup (hol (letter T O) U.rel) S ≃* letterSubgroup (hol (letter T O) U.rel) S')
    (hS : Omits S (hol (letter T O) U.rel)) (hS' : Omits S' (hol (letter T O) U.rel)) :
    IsRestricted _ _ φ := by
  have := U.finite_E
  have hr := isCyclicallyReduced_toWord (T := T) hO U.isCyclicallyReduced
  obtain ⟨E, -⟩ := exists_mulEquiv_presentedGroup (T := T) hO
  exact {
    torsionFree _ := PresentedGroup.eq_one_of_isOfFinOrder_of_not_isProperPower
      (not_isProperPower_hol hO hpow)
    hyperbolic := hU.1.congr E
    free := (isFreeGroup_letterSubgroup hr hS).1
    fg := (isFreeGroup_letterSubgroup hr hS).2
    quasiconvex_left := hU.2 T O hO _ S hS
    quasiconvex_right := hU.2 T O hO _ S' hS'
    isCyclic_or_mem := by
      rintro M (rfl | rfl) N (rfl | rfl) g
      · exact hconj _ _ S S hr hS hS g
      · exact hconj _ _ S S' hr hS hS' g
      · exact hconj _ _ S' S hr hS' hS g
      · exact hconj _ _ S' S' hr hS' hS' g
    inert_left := hinert _ _ S S' hr hS hS'
    inert_right := (hinert _ _ S' S hr hS' hS).comap φ }

omit [DecidableEq ↥(O \ T.darts)] in
/-- The vertex group of a splitting contains no Baumslag–Solitar groups. -/
private lemma bsFree_of_split (hO : U.graph.IsOrientation O) (hBS : BSFree X.π₁)
    {φ : letterSubgroup (hol (letter T O) U.rel) S ≃* letterSubgroup (hol (letter T O) U.rel) S'}
    (F : HNNExtension (PresentedGroup {hol (letter T O) U.rel}) _ _ φ ≃* X.π₁) :
    BSFree (HNNExtension (PresentedGroup {hol (letter T O) U.rel}) _ _ φ) ∧ BSFree U.π₁ := by
  have h := hBS.of_injective F.toMonoidHom F.injective
  obtain ⟨E, -⟩ := exists_mulEquiv_presentedGroup (T := T) hO
  exact ⟨h, h.of_injective (HNNExtension.of.comp E.toMonoidHom)
    ((HNNExtension.of_injective _).comp E.injective)⟩

/-- `mag:nonpower-hyperbolicity`, with the letter subgroups. -/
private theorem isGood (hcomb : Combination) (hconj : CollinsConjugate)
    (hinert : LetterSubgroupInert) (X : GraphPresentation) (hpow : ¬IsProperPower X.relator)
    (hBS : BSFree X.π₁) : IsGood X := by
  induction hc : X.complexity using WellFoundedLT.induction generalizing X with
  | ind c ih =>
  subst hc
  have := X.finite_V
  have := X.finite_E
  have hyp : IsHyperbolic X.π₁ := by
    rcases le_or_gt X.rank 1 with hX | hX
    · have := X.subsingleton_π₁ hX hpow
      exact isHyperbolic_iff.mpr (isWordHyperbolicGroup_of_finite _)
    · have huniv : ∀ e ∈ Set.univ, X.graph.rev e ∈ Set.univ := fun _ _ ↦ Set.mem_univ _
      have hconn : (X.graph.restrict Set.univ huniv).Connected := by
        obtain ⟨T⟩ := X.graph.exists_spanningTree X.connected
        exact (nonempty_spanningTree_iff _).mp ⟨T.restrict _ _ (Set.subset_univ _)⟩
      have hrank : 2 ≤ Nat.card (X.graph.restrict Set.univ huniv).GeomEdge + 1 -
          Nat.card X.graph.V := by
        have h₁ := card_E_eq_two_mul_card_geomEdge X.graph
        have h₂ := card_E_eq_two_mul_card_geomEdge (X.graph.restrict Set.univ huniv)
        have h₃ : Nat.card (X.graph.restrict Set.univ huniv).E = Nat.card X.graph.E :=
          Nat.card_congr (Equiv.Set.univ _)
        unfold GraphPresentation.rank at hX
        omega
      obtain ⟨U, T, O, hO, _, S, S', φ, F, hlt, hU, hS, hS', -⟩ := exists_split X hpow hconn hrank
      obtain ⟨hBS', hBSU⟩ := bsFree_of_split hO hBS F
      exact (hcomb _ _ _ φ ((ih _ hlt U hU hBSU rfl).isRestricted hconj hinert hU hO φ hS hS')
        hBS').congr F
  refine ⟨hyp, fun T O hO _ S hS ↦ ?_⟩
  obtain ⟨E, hE⟩ := exists_mulEquiv_presentedGroup (T := T) hO
  have hG := hyp.congr E
  have hr := isCyclicallyReduced_toWord (T := T) hO X.isCyclicallyReduced
  have hcard := card_letters (T := T) hO
  obtain ⟨d, hd, hdS⟩ := hS
  rcases le_or_gt X.rank 2 with hX | hX
  · -- at most one letter
    have hS : S.Subsingleton := by
      intro x hx y hy
      by_contra hxy
      have h₁ : ({d, x, y} : Finset ↥(O \ T.darts)).card = 3 := Finset.card_eq_three.mpr
        ⟨d, x, y, fun h ↦ hdS (h ▸ hx), fun h ↦ hdS (h ▸ hy), hxy, rfl⟩
      have := Fintype.ofFinite ↥(O \ T.darts)
      have h₂ := Finset.card_le_univ ({d, x, y} : Finset ↥(O \ T.darts))
      rw [h₁, Fintype.card_eq_nat_card, hcard] at h₂
      omega
    obtain rfl | ⟨x, rfl⟩ := hS.eq_empty_or_singleton
    · have h : letterSubgroup (hol (letter T O) X.rel) ∅ = Subgroup.zpowers 1 := by
        rw [letterSubgroup, Set.image_empty, Subgroup.closure_empty, Subgroup.zpowers_one_eq_bot]
      exact h ▸ isWordQuasiconvex_zpowers hG 1
    · have h : letterSubgroup (hol (letter T O) X.rel) {x} = Subgroup.zpowers (.of x) := by
        rw [letterSubgroup, Set.image_singleton, Subgroup.zpowers_eq_closure]
      exact h ▸ isWordQuasiconvex_zpowers hG _
  -- all letters except `d`
  have hdr : Omits {d}ᶜ (hol (letter T O) X.rel) := ⟨d, hd, by simp⟩
  refine isWordQuasiconvex_letterSubgroup_of_subset hr hdr
    (fun x hx h ↦ hdS (Set.mem_singleton_iff.mp h ▸ hx)) hG ?_
  have hrank : 2 ≤ Nat.card (X.graph.deleteEdge d.1).GeomEdge + 1 - Nat.card X.graph.V := by
    have h₁ := X.graph.card_deleteEdge_geomEdge_add_one d.1
    unfold GraphPresentation.rank at hX
    omega
  obtain ⟨U, TU, OU, hOU, _, A, B, φ, F, hlt, hU, hA, hB, hsplit⟩ :=
    exists_split X hpow (connected_deleteEdge d) hrank
  obtain ⟨Q, hQ, hQφ, hQF⟩ := hsplit (exists_mem_rel_notMem_deleteEdge hO hd)
  obtain ⟨hBS', hBSU⟩ := bsFree_of_split hOU hBS F
  have hgood := ih _ hlt U hU hBSU rfl
  have hG' := hyp.congr F.symm
  -- the isomorphism from the HNN extension carries the subgroup of the splitting to the letters
  have hmap : (withT φ (letterSubgroup (hol (letter TU OU) U.rel) Q)).map
      (F.trans E).toMonoidHom = letterSubgroup (hol (letter T O) X.rel) {d}ᶜ := by
    rw [← lettersIn_deleteEdge hO d, ← map_loopSubgroup hO (fun e he ↦ by simpa using he)
      (darts_subset_deleteEdge d) hE,
      ← hQF, Subgroup.map_map]
    rfl
  rw [← hmap]
  refine isWordQuasiconvex_map hG' hG (isWordQuasiconvex_withT
    (hgood.isRestricted hconj hinert hU hOU φ hA hB) hBS' hG' (hgood.2 TU OU hOU _ Q hQ) hQφ
    fun g hg ↦ isCyclic_inf_of_map (F.trans E) ?_) _
  rw [hmap]
  refine (hconj _ _ _ _ hr hdr hdr (F.trans E g)).resolve_right fun h ↦ hg ?_
  obtain ⟨x, hx, y, hy, hxy⟩ := Set.mem_mul.mp h
  have hg' : F.trans E g ∈ letterSubgroup (hol (letter T O) X.rel) {d}ᶜ := hxy ▸ mul_mem hx hy
  rw [← hmap] at hg'
  obtain ⟨g', hg', h⟩ := hg'
  exact (F.trans E).injective h ▸ hg'

/-- The letter subgroups of a one-relator group are quasiconvex, if the relator is not a proper
power and the group contains no Baumslag–Solitar groups. We do not assume that the group is
hyperbolic: this is part of the conclusion. -/
theorem isHyperbolic_and_isWordQuasiconvex_letterSubgroup (hbrink : BrinkmannExpansion)
    (hinter : CollinsIntersection) (hconj : CollinsConjugate) {X : GraphPresentation}
    (hpow : ¬IsProperPower X.relator) (hBS : BSFree X.π₁) :
    IsHyperbolic X.π₁ ∧ ∀ (T : X.graph.SpanningTree) (O : Set X.graph.E)
      (_ : X.graph.IsOrientation O) (_ : DecidableEq ↥(O \ T.darts)) (S : Set ↥(O \ T.darts)),
      Omits S (hol (letter T O) X.rel) →
        (letterSubgroup (hol (letter T O) X.rel) S).IsWordQuasiconvex :=
  isGood (combination annularFlaring hbrink) hconj (letterSubgroupInert_of_collins hinter)
    X hpow hBS

end Gersten
