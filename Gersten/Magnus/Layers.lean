module

public import Gersten.Magnus.Overlap
import Mathlib.Basic.Finite.Prod
import Mathlib.Basic.Finite.Sum
import Mathlib.Data.Int.Interval
import TauCeti.Combinatorics.Graph.Serre.Card
import TauCeti.GroupTheory.GraphOfGroups.Rank

/-!
# Unions of translates of a domain

For a domain in the cyclic cover, `D.graph (s + 1)` contains two copies of `D.graph s`, the
overlaps with the translates by `±1`. Gluing them gives the base graph.
-/

@[expose] public section

open TauCeti SerreGraph

namespace Gersten

variable {Γ : SerreGraph.{0, 0}}

namespace DomainData

variable (D : DomainData Γ) (s : ℕ)

variable {D s} in
/-- A function on the vertices that is invariant under translation only depends on the base
vertex. -/
private lemma eq_of_shift_V {N : Type} {F : (D.graph (s + 1)).V → N}
    (hF : ∀ u, F ((D.incl s).mapV u) = F ((D.shift s).mapV u)) (v : Γ.V) (n : ℕ) (h h0) :
    F ⟨(v, n), h⟩ = F ⟨(v, 0), h0⟩ := by
  induction n with
  | zero => rfl
  | succ n ih =>
    have h' := h.2
    dsimp only at h'
    push_cast at h'
    rw [← ih ⟨by simp, by dsimp only; push_cast; omega⟩]
    exact (hF ⟨(v, n), by simp, by dsimp only; omega⟩).symm

variable {D s} in
/-- A function on the darts that is invariant under translation only depends on the base dart. -/
private lemma eq_of_shift_E {N : Type} {F : (D.graph (s + 1)).E → N}
    (hF : ∀ u, F ((D.incl s).mapE u) = F ((D.shift s).mapE u)) (e : Γ.E) (n₀ : ℤ) (n : ℕ) (h h0) :
    F ⟨(e, n₀ + n), h⟩ = F ⟨(e, n₀), h0⟩ := by
  induction n with
  | zero => congr 2; simp
  | succ n ih =>
    have h' := h
    dsimp only at h' h0
    push_cast at h'
    rw [← ih ⟨by dsimp only; omega, by dsimp only; omega, by dsimp only; push_cast; omega⟩]
    let x : (D.graph s).E := ⟨(e, n₀ + n), by dsimp only; omega, by dsimp only; omega,
      by dsimp only; omega⟩
    have hx : ⟨(e, n₀ + ↑(n + 1)), h⟩ = (D.shift s).mapE x :=
      Subtype.ext (Prod.ext rfl (by simp [shift, x, add_assoc]))
    exact (congrArg F hx).trans (hF x).symm

/-- Gluing the two overlaps of a domain gives the base graph. -/
lemma isGluing : IsGluing (D.incl s) (D.shift s) (D.proj (s + 1)) where
  mapV_eq _ := rfl
  mapE_eq _ := rfl
  mapE_surjective e := ⟨⟨(e, max 0 (-D.w e)), by
    have := D.le_hi e
    refine ⟨by dsimp only; omega, by dsimp only; omega, by dsimp only; push_cast; omega⟩⟩, rfl⟩
  exists_potential {N} _ κ := by
    classical
    let κ' (v : Γ.V) (n : ℕ) : N := if h : _ then κ ⟨(v, n), h⟩ else 1
    let P (v : Γ.V) (n : ℕ) : N := Nat.rec 1 (fun n x ↦ x * κ' v n) n
    refine ⟨fun x ↦ P x.1.1 x.1.2.toNat, ?_⟩
    rintro ⟨⟨v, n⟩, h⟩
    obtain ⟨n, rfl⟩ := Int.eq_ofNat_of_zero_le h.1
    change P v (n + 1 : ℤ).toNat = P v (n : ℤ).toNat * _
    rw [show ((n : ℤ) + 1).toNat = n + 1 by omega, Int.toNat_natCast]
    change P v n * κ' v n = _
    rw [show κ' v n = _ from dite_eq_left h]
  descend_V F hF := by
    have := D.K_pos
    refine ⟨fun v ↦ F ⟨(v, 0), le_rfl, by dsimp only; omega⟩, ?_⟩
    rintro ⟨⟨v, n⟩, h⟩
    obtain ⟨n, rfl⟩ := Int.eq_ofNat_of_zero_le h.1
    exact (eq_of_shift_V hF v n h _).symm
  descend_E F hF := by
    refine ⟨fun e ↦ F ⟨(e, max 0 (-D.w e)), by
      have := D.le_hi e
      refine ⟨by dsimp only; omega, by dsimp only; omega, by dsimp only; push_cast; omega⟩⟩, ?_⟩
    rintro ⟨⟨e, n⟩, h⟩
    have h1 := h.1
    have h2 := h.2.1
    dsimp only at h1 h2
    obtain ⟨m, hm⟩ := Int.le.dest (show max 0 (-D.w e) ≤ n by omega)
    subst hm
    exact (eq_of_shift_E hF e _ m h _).symm

lemma incl_mapV_injective : Function.Injective (D.incl s).mapV :=
  fun _ _ h ↦ Subtype.ext (congrArg (fun x : (D.graph (s + 1)).V ↦ x.1) h)

lemma incl_mapE_injective : Function.Injective (D.incl s).mapE :=
  fun _ _ h ↦ Subtype.ext (congrArg (fun x : (D.graph (s + 1)).E ↦ x.1) h)

lemma shift_mapV_injective : Function.Injective (D.shift s).mapV := fun x y h ↦ by
  have := congrArg Subtype.val h
  simp only [shift, Prod.mk.injEq, add_left_inj] at this
  exact Subtype.ext (Prod.ext this.1 this.2)

lemma shift_mapE_injective : Function.Injective (D.shift s).mapE := fun x y h ↦ by
  have := congrArg Subtype.val h
  simp only [shift, Prod.mk.injEq, add_left_inj] at this
  exact Subtype.ext (Prod.ext this.1 this.2)

/-- One spanning tree of a domain `U` spans both `U ∩ τ⁻¹U` and `U ∩ τU`, provided the intersection
of these two overlaps is connected. -/
lemma exists_spanningTree (h : (D.graph 0).Connected) : ∃ T : (D.graph (s + 1 + 1)).SpanningTree,
    (∀ u u', ∃ p : (D.graph (s + 1)).Path u u',
      ∀ f ∈ Path.darts _ p, (D.incl (s + 1)).mapE f ∈ T.darts) ∧
    ∀ u u', ∃ p : (D.graph (s + 1)).Path u u',
      ∀ f ∈ Path.darts _ p, (D.shift (s + 1)).mapE f ∈ T.darts := by
  obtain ⟨T₀⟩ := (D.graph s).exists_spanningTree (connected_graph h s)
  obtain ⟨⟨z⟩, -⟩ := (connected_iff _).mp (connected_graph h s)
  obtain ⟨T, hT⟩ := exists_spanningTree_extending (connected_graph h (s + 1 + 1))
    (i := (D.shift (s + 1)).comp (D.incl s))
    ((D.shift_mapV_injective _).comp (D.incl_mapV_injective _))
    ((D.shift_mapE_injective _).comp (D.incl_mapE_injective _)) T₀
  refine ⟨T, exists_tree_path (a := D.shift s) (D.incl_mapV_injective _) T₀ T hT z ?_,
    exists_tree_path (a := D.incl s) (D.shift_mapV_injective _) T₀ T hT z ?_⟩
  · rintro ⟨⟨v, n⟩, h0, hn⟩
    dsimp only at h0 hn
    push_cast at hn
    by_cases h1 : 1 ≤ n
    · exact .inl ⟨⟨(v, n - 1), by dsimp only; omega, by dsimp only; omega⟩,
        Subtype.ext (Prod.ext rfl (by simp [shift]))⟩
    · refine .inr ?_
      rintro ⟨⟨e, m⟩, he⟩ hem
      have h2 : m + D.w e = n := congrArg (fun x ↦ x.1.2) hem
      have h3 := D.le_hi e
      dsimp only at he
      exact ⟨⟨(e, m), he.1, he.2.1, by dsimp only; push_cast; omega⟩, rfl⟩
  · rintro ⟨⟨v, n⟩, h0, hn⟩
    dsimp only at h0 hn
    push_cast at hn
    by_cases h1 : n ≤ D.K + s
    · exact .inl ⟨⟨(v, n), h0, h1⟩, rfl⟩
    · refine .inr ?_
      rintro ⟨⟨e, m⟩, he⟩ hem
      have h2 : m + D.w e = n + 1 := congrArg (fun x ↦ x.1.2) hem
      have h3 := D.le_hi e
      have h4 := D.hi_le (Γ.rev e)
      rw [D.hi_rev] at h4
      dsimp only at he
      push_cast at he
      exact ⟨⟨(e, m - 1), by dsimp only; omega, by dsimp only; omega, by
        dsimp only; push_cast; omega⟩, Subtype.ext (Prod.ext rfl (by simp [shift]))⟩

instance [Finite Γ.V] : Finite (D.graph s).V :=
  Finite.of_injective (β := Γ.V × Set.Icc 0 (D.K + s))
    (fun x ↦ (x.1.1, ⟨x.1.2, x.2⟩)) fun x y h ↦ by
      simp only [Prod.mk.injEq, Subtype.mk.injEq] at h
      exact Subtype.ext (Prod.ext h.1 h.2)

instance [Finite Γ.E] : Finite (D.graph s).E :=
  Finite.of_injective (β := Γ.E × Set.Icc 0 (D.K + s))
    (fun x ↦ (x.1.1, ⟨x.1.2, x.2.1, by have := x.2; have := D.hi_le x.1.1; omega⟩)) fun x y h ↦ by
      simp only [Prod.mk.injEq, Subtype.mk.injEq] at h
      exact Subtype.ext (Prod.ext h.1 h.2)

/-- The Euler characteristic count of `mag:splitting`: a domain whose overlap is a tree has rank one
less than the base graph. -/
lemma card_geomEdge_lt [Finite Γ.V] [Finite Γ.E] (h : (D.graph 0).IsTree) :
    Nat.card (D.graph 1).GeomEdge + Nat.card Γ.V + 1 ≤
      Nat.card (D.graph 1).V + Nat.card Γ.GeomEdge := by
  classical
  have h0 : Nat.card (D.graph 0).V = Nat.card (D.graph 0).GeomEdge + 1 := by
    obtain ⟨⟨v⟩, -⟩ := (connected_iff _).mp h.connected
    have := h.isAcyclic.subsingleton_pathGroup v
    have := h.connected.rank_pathGroup_add_card v
    rwa [Group.rank_eq_zero, zero_add] at this
  have hE : Nat.card (D.graph 1).E ≤ Nat.card (D.graph 0).E + Nat.card Γ.E := by
    rw [← Nat.card_sum]
    refine Nat.card_le_card_of_injective (fun x ↦ if hx : x.1.2 ≤ D.hi x.1.1 then
      .inl ⟨x.1, x.2.1, x.2.2.1, by simpa using hx⟩ else .inr x.1.1) ?_
    rintro ⟨⟨e, n⟩, hx⟩ ⟨⟨e', n'⟩, hy⟩ hxy
    dsimp only at hx hy hxy
    push_cast at hx hy
    split_ifs at hxy with h1 h2 h2
    · exact Subtype.ext (congrArg (fun x : (D.graph 0).E ↦ x.1) (Sum.inl_injective hxy))
    · obtain rfl : e = e' := by simpa using hxy
      exact Subtype.ext (Prod.ext rfl (by dsimp only; omega))
  have hV : Nat.card (D.graph 0).V + Nat.card Γ.V ≤ Nat.card (D.graph 1).V := by
    have hK := D.K_pos
    rw [← Nat.card_sum]
    refine Nat.card_le_card_of_injective (Sum.elim (D.incl 0).mapV fun v ↦
      ⟨(v, D.K + 1), by dsimp only; omega, by simp⟩) ?_
    refine (D.incl_mapV_injective 0).sumElim (fun v v' h ↦ congrArg (fun x ↦ x.1.1) h)
      fun x v h ↦ ?_
    have h1 := congrArg (fun x ↦ x.1.2) h
    have h2 := x.2.2
    simp only [incl] at h1
    push_cast at h2
    omega
  rw [card_E_eq_two_mul_card_geomEdge, card_E_eq_two_mul_card_geomEdge,
    card_E_eq_two_mul_card_geomEdge] at hE
  omega

end DomainData

end Gersten
