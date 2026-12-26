module

public import Gersten.External.Essential
public import Mathlib.GroupTheory.Rank
import Mathlib.Data.Set.Finite.List
import TauCeti.Combinatorics.Graph.Stallings.Basis
import TauCeti.Combinatorics.Graph.Stallings.Coset.Basic

/-!
# The rank of a subgroup from its action on a subtree

If `K` acts on a subtree `A` with finite quotient, then the quotient is a finite graph with
fundamental group `K`. Its Euler characteristic gives the rank of `K`.
-/

public section

open TauCeti StallingsGraph Subgroup

namespace Gersten

variable {ι : Type*} {K : Subgroup (FreeGroup ι)} {A : Set (FreeGroup ι)}

/-- The part of the coset graph of `K` that `A` covers. -/
private def quotientGraph (hA : IsCocompact K A) : StallingsGraph ι where
  graph := (cosetGraph K).graph.induce (orbit K '' A)
  base := ⟨QuotientGroup.mk 1, 1, hA.one_mem, by simp [orbit]⟩
  label e := (cosetGraph K).label e.1
  label_rev e := (cosetGraph K).label_rev e.1

private lemma mk_true (i : ι) : FreeGroup.mk [(i, true)] = FreeGroup.of i := rfl

private lemma orbit_mul (v g : FreeGroup ι) : orbit K (v * g) = cosetStep K (orbit K v) g := by
  simp [orbit]

private lemma exists_path (hA : IsCocompact K A) {u v : FreeGroup ι} (h : Joined (edges A) u v)
    (hu : u ∈ A) {a b : (quotientGraph hA).graph.V} (ha : a.1 = orbit K u) (hb : b.1 = orbit K v) :
    ∃ p : (quotientGraph hA).graph.Path a b, (quotientGraph hA).read p = u⁻¹ * v := by
  induction h generalizing a b with
  | rel _ _ h =>
    obtain ⟨e, he, rfl, rfl⟩ := h
    have ht : (cosetGraph K).graph.tgt (orbit K e.start, (e.letter, true)) = orbit K e.stop := by
      rw [cosetGraph_tgt, mk_true, Edge.stop, orbit_mul]
    let d : (quotientGraph hA).graph.E := ⟨(orbit K e.start, (e.letter, true)),
      SerreGraph.mem_inducedDarts_iff.mpr ⟨⟨_, he.1, rfl⟩, ht ▸ ⟨_, he.2, rfl⟩⟩⟩
    let q : Quiver.Hom (V := (quotientGraph hA).graph.V) a b :=
      ⟨d, Subtype.ext ha.symm, Subtype.ext (ht.trans hb.symm)⟩
    refine ⟨q.toPath, ((quotientGraph hA).read_toPath q).trans ?_⟩
    simp [Edge.stop, q, d, quotientGraph, mk_true]
  | refl =>
    obtain rfl : a = b := Subtype.ext (ha.trans hb.symm)
    exact ⟨.nil, ((quotientGraph hA).read_nil a).trans (by simp)⟩
  | symm _ _ h ih =>
    obtain ⟨p, hp⟩ := ih (Joined.mem subset_rfl (Joined.symm h) hu) hb ha
    exact ⟨p.reverse, ((quotientGraph hA).read_reverse p).trans (by simp [hp])⟩
  | trans _ y _ h _ ih ih' =>
    have hy : y ∈ A := Joined.mem subset_rfl h hu
    obtain ⟨p, hp⟩ := ih hu ha (b := ⟨orbit K y, y, hy, rfl⟩) rfl
    obtain ⟨q, hq⟩ := ih' hy (a := ⟨orbit K y, y, hy, rfl⟩) rfl hb
    exact ⟨p.comp q, ((quotientGraph hA).read_comp p q).trans (by simp [hp, hq])⟩

/-- A path in the quotient ends at the coset that its word leads to. -/
private lemma path_endpoint (hA : IsCocompact K A) {a b : (quotientGraph hA).graph.V}
    (p : (quotientGraph hA).graph.Path a b) :
    b.1 = cosetStep K a.1 ((quotientGraph hA).read p) := by
  induction p with
  | nil => simp
  | @cons b c p e ih =>
    have hs : e.1.1.1 = b.1 := congrArg Subtype.val e.2.1
    have ht : (cosetGraph K).graph.tgt e.1.1 = c.1 := congrArg Subtype.val e.2.2
    rw [read_cons, ← cosetStep_mul, ← ih, ← ht, cosetGraph_tgt, hs]
    rfl

private lemma quotientGraph_subgroup (hA : IsCocompact K A) :
    (quotientGraph hA).subgroup (quotientGraph hA).base = K := by
  ext g
  constructor
  · intro hg
    obtain ⟨p, rfl⟩ := (mem_subgroup_iff _).mp hg
    exact (cosetStep_one_eq_iff K _).mp (path_endpoint hA p).symm
  · intro hg
    obtain ⟨p, hp⟩ := exists_path hA (hA.joined 1 hA.one_mem g
      (by simpa using hA.mul_mem g hg 1 hA.one_mem)) hA.one_mem
      (a := (quotientGraph hA).base) (b := (quotientGraph hA).base) (by simp [quotientGraph, orbit])
      (by rw [← orbit_eq_iff.mpr ⟨g, hg, (mul_one g).symm⟩]; simp [quotientGraph, orbit])
    exact (mem_subgroup_iff _).mpr ⟨p, by simpa using hp⟩

/-- The Euler characteristic of the quotient of `A` by `K`. -/
lemma IsCocompact.rank_add_ncard (hA : IsCocompact K A) [Group.FG K] :
    Group.rank K + (orbit K '' A).ncard = (edgeOrbit K '' edges A).ncard + 1 := by
  have hsub := quotientGraph_subgroup hA
  have hfold : (quotientGraph hA).IsFolded := (isFolded_def _).mpr fun e f hs hl ↦
    Subtype.ext (Prod.ext (congrArg Subtype.val hs) hl)
  have : Finite (quotientGraph hA).graph.V := hA.finite
  have : Group.FG ((quotientGraph hA).subgroup (quotientGraph hA).base) := by
    rwa [hsub]
  have hconn : (quotientGraph hA).graph.Connected := by
    refine (SerreGraph.connected_iff _).mpr ⟨⟨(quotientGraph hA).base⟩,
      (SerreGraph.preconnected_iff _).mpr ?_⟩
    rintro ⟨_, u, hu, rfl⟩ ⟨_, v, hv, rfl⟩
    exact ⟨(exists_path hA (hA.joined u hu v hv) hu rfl rfl).choose⟩
  have h := (quotientGraph hA).rank_subgroup_add_card (quotientGraph hA).base hfold
    (quotientGraph hA).isOrientation_setOf_label_snd hconn
  rw [Group.rank_congr (MulEquiv.subgroupCongr hsub)] at h
  have hE : Nat.card {e | ((quotientGraph hA).label e).2 = true} =
      (edgeOrbit K '' edges A).ncard := by
    rw [Nat.card_coe_set_eq, ← Set.InjOn.ncard_image
      (f := fun e : (quotientGraph hA).graph.E ↦ (e.1.2.1, e.1.1))]
    · congr 1
      ext ⟨i, q⟩
      constructor
      · rintro ⟨⟨⟨q, i, b⟩, h'⟩, rfl : b = true, h⟩
        obtain ⟨hq, ht⟩ := SerreGraph.mem_inducedDarts_iff.mp h'
        obtain ⟨rfl, rfl⟩ := Prod.ext_iff.mp h
        obtain ⟨v, hv, rfl : orbit K v = q⟩ := hq
        refine ⟨⟨i, v⟩, ⟨hv, ?_⟩, rfl⟩
        rw [cosetGraph_tgt, mk_true] at ht
        obtain ⟨w, hw, h⟩ := ht
        rw [← orbit_mul, orbit_eq_iff] at h
        obtain ⟨k, hk, h⟩ := h
        exact (h.symm ▸ hA.mul_mem k hk w hw : v * .of i ∈ A)
      · rintro ⟨e, he, h⟩
        obtain ⟨rfl, rfl⟩ := Prod.ext_iff.mp h
        refine ⟨⟨(orbit K e.start, (e.letter, true)),
          SerreGraph.mem_inducedDarts_iff.mpr ⟨⟨_, he.1, rfl⟩, ?_⟩⟩, rfl, rfl⟩
        rw [cosetGraph_tgt, mk_true, ← orbit_mul]
        exact ⟨_, he.2, rfl⟩
    · rintro ⟨⟨q, i, b⟩, h1⟩ (rfl : b = true) ⟨⟨q', i', b'⟩, h2⟩ (rfl : b' = true) h
      obtain ⟨rfl, rfl⟩ := Prod.ext_iff.mp h
      rfl
  rw [hE] at h
  exact h

/-- The vertices within distance `n` of `K`. -/
@[expose] def tube (K : Subgroup (FreeGroup ι)) (n : ℕ) : Set (FreeGroup ι) :=
  {v | ∃ k ∈ K, ∃ l : List (Letter ι), l.length ≤ n ∧ v = k * .mk l}

lemma mem_tube {k : FreeGroup ι} (hk : k ∈ K) (n : ℕ) : k ∈ tube K n :=
  ⟨k, hk, [], n.zero_le, by simp [← FreeGroup.one_eq_mk]⟩

private lemma joined_mk {n : ℕ} (l : List (Letter ι)) (hl : l.length ≤ n) :
    Joined (edges (tube K n)) 1 (.mk l) := by
  induction l using List.reverseRecOn with
  | nil => exact .refl _ _
  | append_singleton l a ih =>
    have h1 : FreeGroup.mk l ∈ tube K n := ⟨1, K.one_mem, l, by grind, by simp⟩
    have h2 : FreeGroup.mk (l ++ [a]) ∈ tube K n := ⟨1, K.one_mem, _, hl, by simp⟩
    refine (ih (by grind)).trans ?_
    rw [← FreeGroup.mul_mk] at h2 ⊢
    obtain ⟨i, _ | _⟩ := a
    · have h3 : FreeGroup.mk [(i, false)] = (FreeGroup.of i)⁻¹ := by
        simp [FreeGroup.of, FreeGroup.inv_mk, FreeGroup.invRev]
      rw [h3] at h2 ⊢
      exact .of_isEnds (e := ⟨i, .mk l * (.of i)⁻¹⟩)
        ⟨h2, by simpa [Edge.stop] using h1⟩ (.inr ⟨by simp [Edge.stop], rfl⟩)
    · exact .of_mem (e := ⟨i, .mk l⟩) ⟨h1, h2⟩

variable [Finite ι] in
/-- If `K` is generated by words of length at most `n`, then its `n`-tube is connected. -/
lemma isCocompact_tube {n : ℕ} {s : Set (FreeGroup ι)} (hK : K = .closure s)
    (hs : ∀ g ∈ s, ∃ l : List (Letter ι), l.length ≤ n ∧ g = .mk l) :
    IsCocompact K (tube K n) := by
  have hmul : ∀ k ∈ K, ∀ v ∈ tube K n, k * v ∈ tube K n := by
    rintro k hk _ ⟨k', hk', l, hl, rfl⟩
    exact ⟨k * k', K.mul_mem hk hk', l, hl, (mul_assoc ..).symm⟩
  have hshift {k u v} (hk : k ∈ K) (h : Joined (edges (tube K n)) u v) :
      Joined (edges (tube K n)) (k * u) (k * v) :=
    h.shift fun e he ↦ ⟨by simpa using hmul k hk _ he.1, by simpa using hmul k hk _ he.2⟩
  have h1 {k} (hk : k ∈ K) : Joined (edges (tube K n)) 1 k := by
    have hk' := hk
    rw [hK] at hk'
    induction hk' using Subgroup.closure_induction with
    | mem g hg =>
      obtain ⟨l, hl, rfl⟩ := hs g hg
      exact joined_mk l hl
    | one => exact .refl _ _
    | mul x y hx hy ihx ihy =>
      rw [← hK] at hx hy
      simpa using (ihx hx).trans (by simpa using hshift hx (ihy hy))
    | inv x hx ih =>
      rw [← hK] at hx
      simpa using (hshift (K.inv_mem hx) (ih hx)).symm
  have h2 {v} (hv : v ∈ tube K n) : Joined (edges (tube K n)) 1 v := by
    obtain ⟨k, hk, l, hl, rfl⟩ := hv
    simpa using (h1 hk).trans (by simpa using hshift hk (joined_mk l hl))
  refine ⟨mem_tube K.one_mem n, hmul, fun u hu v hv ↦ (h2 hu).symm.trans (h2 hv), ?_⟩
  refine ((List.finite_length_le (Letter ι) n).image fun l ↦ orbit K (.mk l)).subset ?_
  rintro _ ⟨_, ⟨k, hk, l, hl, rfl⟩, rfl⟩
  exact ⟨l, hl, orbit_eq_iff.mpr ⟨k, hk, rfl⟩⟩

end Gersten
