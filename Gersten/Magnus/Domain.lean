module

public import Gersten.Magnus.Holonomy
public import TauCeti.Combinatorics.Graph.Serre.SpanningTree
import Gersten.Magnus.Acyclic
import Mathlib.Order.Int.LeastGreatest
import Mathlib.SetTheory.Cardinal.NatCard
import Mathlib.Data.Set.Finite.Lattice
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# A finite domain in a cyclic cover

This file proves `mag:tree-domain`. The paper takes a domain with the fewest edges. We construct
one directly by Kruskal's algorithm: ordering the edges of the cover by height, we keep an edge
unless lower edges already join its ends. The rule is invariant under translation, so the kept
occurrences of an edge form an interval.
-/

@[expose] public section

open TauCeti SerreGraph

namespace Gersten

variable {Γ : SerreGraph.{0, 0}}

/-- The heights of the cells of a domain in the cyclic cover with weights `w`, and of its overlap
with its translate. The vertices of the overlap have heights `0, …, K`, and the occurrences of the
dart `e` in the overlap start at the heights `max 0 (-w e), …, hi e`. There may be none. -/
structure DomainData (Γ : SerreGraph.{0, 0}) where
  w : Γ.E → ℤ
  K : ℤ
  hi : Γ.E → ℤ
  w_rev (e) : w (Γ.rev e) = -w e
  hi_rev (e) : hi (Γ.rev e) = hi e + w e
  hi_le (e) : hi e ≤ K
  le_hi (e) : max 0 (-w e) ≤ hi e + 1
  K_pos : 1 ≤ K

namespace DomainData

variable (D : DomainData Γ)

/-- The union of `s` consecutive translates of the domain. For `s = 0` this is the overlap of the
domain with its translate, and for `s = 1` it is the domain. -/
def graph (s : ℕ) : SerreGraph.{0, 0} where
  V := {x : Γ.V × ℤ // 0 ≤ x.2 ∧ x.2 ≤ D.K + s}
  E := {x : Γ.E × ℤ // 0 ≤ x.2 ∧ 0 ≤ x.2 + D.w x.1 ∧ x.2 ≤ D.hi x.1 + s}
  src x := ⟨(Γ.src x.1.1, x.1.2), x.2.1, x.2.2.2.trans (by grind [D.hi_le x.1.1])⟩
  rev x := ⟨(Γ.rev x.1.1, x.1.2 + D.w x.1.1), x.2.2.1, by
    have := x.2; simp only [D.w_rev, D.hi_rev]; omega⟩
  rev_rev x := by simp [D.w_rev]
  rev_ne x h := Γ.rev_ne x.1.1 (congrArg (fun y ↦ y.1.1) h)

variable {D} {s : ℕ}

lemma tgt_val (x : (D.graph s).E) :
    ((D.graph s).tgt x).1 = (Γ.tgt x.1.1, x.1.2 + D.w x.1.1) := rfl

variable (D s)

/-- The covering map. -/
def proj : (D.graph s).Hom Γ where
  mapV x := x.1.1
  mapE x := x.1.1
  map_src _ := rfl
  map_rev _ := rfl

/-- The inclusion of `s` translates in `s + 1` translates. -/
def incl : (D.graph s).Hom (D.graph (s + 1)) where
  mapV x := ⟨x.1, x.2.1, x.2.2.trans (by push_cast; omega)⟩
  mapE x := ⟨x.1, x.2.1, x.2.2.1, x.2.2.2.trans (by push_cast; omega)⟩
  map_src _ := rfl
  map_rev _ := rfl

/-- The deck transformation of height one. -/
def shift : (D.graph s).Hom (D.graph (s + 1)) where
  mapV x := ⟨(x.1.1, x.1.2 + 1), by have := x.2; push_cast; omega⟩
  mapE x := ⟨(x.1.1, x.1.2 + 1), by have := x.2; push_cast; omega⟩
  map_src _ := rfl
  map_rev x := Subtype.ext (Prod.ext rfl (by simp [graph]; omega))

variable {D s}

lemma connected_graph (h : (D.graph 0).Connected) (s : ℕ) : (D.graph s).Connected := by
  induction s with
  | zero => exact h
  | succ s ih =>
    obtain ⟨⟨v⟩, h⟩ := (connected_iff _).mp ih
    have hK := D.K_pos
    let z : (D.graph (s + 1)).V := ⟨(v.1.1, 1), by constructor <;> (dsimp; omega)⟩
    refine (connected_iff _).mpr ⟨⟨z⟩, preconnected_of_forall_nonempty_path _ z ?_⟩
    rintro ⟨⟨u, n⟩, hn, hn'⟩
    dsimp only at hn hn'
    push_cast at hn'
    by_cases hns : n ≤ D.K + s
    · exact ((preconnected_iff _).mp h ⟨(v.1.1, 1), by omega, by dsimp; omega⟩
        ⟨(u, n), hn, hns⟩).map (push (D.incl s))
    · obtain ⟨p⟩ := (preconnected_iff _).mp h ⟨(v.1.1, 0), le_rfl, by dsimp; omega⟩
        ⟨(u, n - 1), by dsimp; omega, by dsimp; omega⟩
      have h1 : (D.shift s).mapV ⟨(u, n - 1), by dsimp; omega, by dsimp; omega⟩ =
        ⟨(u, n), hn, by push_cast; omega⟩ := Subtype.ext (Prod.ext rfl (by simp [shift]))
      exact ⟨(push (D.shift s) p).cast (Subtype.ext (Prod.ext rfl (by simp))) h1⟩

end DomainData

section Kruskal

variable {w : Γ.E → ℤ}

/-- Two vertices of the cyclic cover with weights `w` are joined by a dart `(e, n)`, running from
height `n` to height `n + w e`, for which `R` holds. -/
private def Step (w : Γ.E → ℤ) (R : Γ.E × ℤ → Prop) (x y : Γ.V × ℤ) : Prop :=
  ∃ e n, R (e, n) ∧ x = (Γ.src e, n) ∧ y = (Γ.tgt e, n + w e)

private lemma joined_symm (hw : ∀ e, w (Γ.rev e) = -w e) {R : Γ.E × ℤ → Prop}
    (hR : ∀ e n, R (e, n) → R (Γ.rev e, n + w e)) {x y : Γ.V × ℤ}
    (h : Relation.ReflTransGen (Step w R) x y) : Relation.ReflTransGen (Step w R) y x := by
  induction h with
  | refl => exact .refl
  | tail _ h ih =>
    obtain ⟨e, n, h, rfl, rfl⟩ := h
    exact ih.head ⟨Γ.rev e, n + w e, hR e n h, by simp, by simp [hw]⟩

/-- Two vertices of the cover are joined by a path at heights between `0` and `K`. -/
private abbrev Reach (w : Γ.E → ℤ) (K : ℤ) : Γ.V × ℤ → Γ.V × ℤ → Prop :=
  Relation.ReflTransGen
    (Step w fun f ↦ (0 ≤ f.2 ∧ f.2 ≤ K) ∧ 0 ≤ f.2 + w f.1 ∧ f.2 + w f.1 ≤ K)

private lemma Reach.symm (hw : ∀ e, w (Γ.rev e) = -w e) {K : ℤ} {x y : Γ.V × ℤ}
    (h : Reach w K x y) : Reach w K y x := by
  refine joined_symm hw (fun e n h ↦ ?_) h
  simp only [hw] at h ⊢
  omega

/-- For weights that vanish on a spanning tree and generate `ℤ`, the part of the cover at heights
between `0` and `K` is connected when `K` is large. -/
private lemma exists_reach (hw : ∀ e, w (Γ.rev e) = -w e) (T : Γ.SpanningTree)
    (hT : ∀ e ∈ T.darts, w e = 0) (hgen : AddSubgroup.closure (Set.range w) = ⊤) :
    ∃ L : ℤ, ∀ K, L ≤ K → ∀ v v' n n',
      0 ≤ n → n ≤ K → 0 ≤ n' → n' ≤ K → Reach w K (v, n) (v', n') := by
  have flat (K v v' n) (h0 : 0 ≤ n) (hK : n ≤ K) : Reach w K (v, n) (v', n) := by
    have hp (e) (he : e ∈ Path.darts Γ (T.path v v')) : e ∈ T.darts := T.mem_of_mem_darts_path he
    generalize T.path v v' = p at hp
    induction p with
    | nil => exact .refl
    | cons p e ih =>
      obtain ⟨e, rfl, rfl⟩ := e
      have he := hT e (hp e (by simp))
      exact (ih fun f hf ↦ hp f (by simp [hf])).tail ⟨e, n, by simp [he, h0, hK], rfl, by simp [he]⟩
  let H : AddSubgroup ℤ := {
    carrier := {d | ∃ L : ℤ, 0 ≤ L ∧ ∀ K, L ≤ K → ∀ v v' n, 0 ≤ n → n ≤ K → 0 ≤ n + d → n + d ≤ K →
      Reach w K (v, n) (v', n + d)}
    zero_mem' := ⟨0, le_rfl, fun K _ v v' n h0 hK _ _ ↦ by simpa using flat K v v' n h0 hK⟩
    add_mem' := by
      rintro d d' ⟨L, hL, h⟩ ⟨L', hL', h'⟩
      refine ⟨max (max L L') (|d| + |d'|), by omega, fun K hK v v' n h0 hn h0' hn' ↦ ?_⟩
      have : (0 ≤ n + d ∧ n + d ≤ K) ∨ (0 ≤ n + d' ∧ n + d' ≤ K) := by
        rcases abs_cases d with h | h <;> rcases abs_cases d' with h' | h' <;> omega
      rcases this with ⟨h1, h2⟩ | ⟨h1, h2⟩
      · rw [← add_assoc] at *
        exact (h K (by omega) v v n h0 hn h1 h2).trans (h' K (by omega) v v' _ h1 h2 h0' hn')
      · rw [add_comm d, ← add_assoc] at *
        exact (h' K (by omega) v v n h0 hn h1 h2).trans (h K (by omega) v v' _ h1 h2 h0' hn')
    neg_mem' := by
      rintro d ⟨L, hL, h⟩
      refine ⟨L, hL, fun K hK v v' n h0 hn h0' hn' ↦ ?_⟩
      simpa using (h K hK v' v (n + -d) h0' hn' (by omega) (by omega)).symm hw }
  have hH : (1 : ℤ) ∈ H := by
    have : AddSubgroup.closure (Set.range w) ≤ H := by
      rw [AddSubgroup.closure_le]
      rintro _ ⟨e, rfl⟩
      exact ⟨0, le_rfl, fun K _ v v' n h0 hn h0' hn' ↦ ((flat K v (Γ.src e) n h0 hn).tail
        ⟨e, n, ⟨⟨h0, hn⟩, h0', hn'⟩, rfl, rfl⟩).trans (flat K (Γ.tgt e) v' _ h0' hn')⟩
    exact this (hgen ▸ AddSubgroup.mem_top 1)
  obtain ⟨L, -, h⟩ := hH
  have up (K) (hK : L ≤ K) (v v' n) (m : ℕ) (h0 : 0 ≤ n) (hn : n + m ≤ K) :
      Reach w K (v, n) (v', n + m) := by
    induction m generalizing v' with
    | zero => simpa using flat K v v' n h0 (by simpa using hn)
    | succ m ih =>
      push_cast at hn ⊢
      rw [← add_assoc]
      exact (ih v (by omega)).trans (h K hK v v' _ (by omega) (by omega) (by omega) (by omega))
  refine ⟨L, fun K hK v v' n n' h0 hn h0' hn' ↦ ?_⟩
  rcases le_total n n' with hle | hle
  · obtain ⟨m, rfl⟩ := Int.le.dest hle
    exact up K hK v v' n m h0 hn'
  · obtain ⟨m, rfl⟩ := Int.le.dest hle
    exact (up K hK v' v n' m h0' hn).symm hw

/-- The order in which Kruskal's algorithm visits the darts of the cover: first by the larger height
of the two ends, and then by the label `c` of the edge downstairs. -/
private def height (w : Γ.E → ℤ) (M : ℤ) (c : Γ.E → ℤ) (f : Γ.E × ℤ) : ℤ :=
  M * max f.2 (f.2 + w f.1) + c f.1

/-- The ends of the dart `f` of the cover are joined by lower darts. -/
private def Skipped (w : Γ.E → ℤ) (M : ℤ) (c : Γ.E → ℤ) (f : Γ.E × ℤ) : Prop :=
  Relation.ReflTransGen
    (Step w fun g ↦ 0 ≤ g.2 ∧ 0 ≤ g.2 + w g.1 ∧ height w M c g < height w M c f)
    (Γ.src f.1, f.2) (Γ.tgt f.1, f.2 + w f.1)

variable {M : ℤ} {c : Γ.E → ℤ}

private lemma height_rev (hw : ∀ e, w (Γ.rev e) = -w e) (hc : ∀ e, c (Γ.rev e) = c e) (e n) :
    height w M c (Γ.rev e, n + w e) = height w M c (e, n) := by
  simp [height, hw, hc, max_comm]

private lemma Skipped.rev (hw : ∀ e, w (Γ.rev e) = -w e) (hc : ∀ e, c (Γ.rev e) = c e) {e n}
    (h : Skipped w M c (e, n)) : Skipped w M c (Γ.rev e, n + w e) := by
  unfold Skipped at *
  rw [height_rev hw hc]
  simp only [src_rev, tgt_rev, hw, add_neg_cancel_right]
  refine joined_symm hw (fun e n h ↦ ?_) h
  rw [height_rev hw hc]
  simpa [hw, and_left_comm] using h

private lemma Skipped.shift {e n} (h : Skipped w M c (e, n)) : Skipped w M c (e, n + 1) := by
  have h1 (e : Γ.E) (n : ℤ) : height w M c (e, n + 1) = height w M c (e, n) + M := by
    simp only [height]
    rw [show n + 1 + w e = n + w e + 1 by ring, max_add_add_right]
    ring
  have := Relation.ReflTransGen.lift (fun x : Γ.V × ℤ ↦ (x.1, x.2 + 1))
    (p := Step w fun g ↦ 0 ≤ g.2 ∧ 0 ≤ g.2 + w g.1 ∧ height w M c g < height w M c (e, n + 1))
    (by
      rintro _ _ ⟨e', n', ⟨h2, h3, h4⟩, rfl, rfl⟩
      dsimp only at h2 h3
      refine ⟨e', n' + 1, ⟨by dsimp; omega, by dsimp; omega, ?_⟩, rfl, ?_⟩
      · rw [h1, h1]; omega
      · exact Prod.ext rfl (by dsimp; omega)) _ _ h
  rw [Skipped, show n + 1 + w e = n + w e + 1 by ring]
  exact this

/-- A property of integers `≥ a` that passes to smaller integers holds up to some bound. -/
private lemma exists_threshold {Q : ℤ → Prop} {a B : ℤ} (hQ : ∀ n, a ≤ n → Q (n + 1) → Q n)
    (hB : ∀ n, a ≤ n → Q n → n ≤ B) (haB : a ≤ B + 1) :
    ∃ h, a ≤ h + 1 ∧ h ≤ B ∧ ∀ n, a ≤ n → (n ≤ h ↔ Q n) := by
  by_cases hne : ∃ n, a ≤ n ∧ Q n
  · obtain ⟨m, ⟨hm, hm'⟩, hmax⟩ := Int.exists_greatest_of_bdd (P := fun n ↦ a ≤ n ∧ Q n)
      ⟨B, fun n hn ↦ hB n hn.1 hn.2⟩ hne
    refine ⟨m, by omega, hB m hm hm', fun n hn ↦ ⟨fun hnm ↦ ?_, fun h ↦ hmax n ⟨hn, h⟩⟩⟩
    obtain ⟨d, rfl⟩ := Int.le.dest hnm
    clear hmax hm hne
    induction d with
    | zero => simpa using hm'
    | succ d ih => exact ih (hQ _ (by omega) (by push_cast at hm'; rwa [add_assoc])) (by omega)
  · push Not at hne
    exact ⟨a - 1, by omega, by omega, fun n hn ↦ ⟨fun h ↦ by omega, fun h ↦ (hne n hn h).elim⟩⟩

variable (hc0 : ∀ e, 0 ≤ c e) (hcM : ∀ e, c e < M)
include hc0 hcM

private lemma le_of_height_le {f g : Γ.E × ℤ} (h : height w M c f ≤ height w M c g) :
    max f.2 (f.2 + w f.1) ≤ max g.2 (g.2 + w g.1) := by
  by_contra! hlt
  have := hc0 f.1
  have := hcM g.1
  have := mul_le_mul_of_nonneg_left (Int.add_one_le_of_lt hlt) ((hc0 f.1).trans (hcM f.1).le)
  simp only [height] at h
  linarith

private lemma height_eq (hw : ∀ e, w (Γ.rev e) = -w e)
    (hc : ∀ e f, c e = c f → f = e ∨ f = Γ.rev e) {f g : Γ.E × ℤ}
    (h : height w M c f = height w M c g) : g = f ∨ g = (Γ.rev f.1, f.2 + w f.1) := by
  have hmax := (le_of_height_le hc0 hcM h.le).antisymm (le_of_height_le hc0 hcM h.ge)
  obtain ⟨e, n⟩ := f
  obtain ⟨e', n'⟩ := g
  simp only [height, hmax, add_right_inj] at h
  rcases hc _ _ h with rfl | rfl
  · exact .inl (Prod.ext rfl (by dsimp at hmax ⊢; omega))
  · exact .inr (Prod.ext rfl (by simp only [hw] at hmax ⊢; omega))

end Kruskal

namespace DomainData

variable (D : DomainData Γ)

private lemma joined_of_path {R : Γ.E × ℤ → Prop} {a b : (D.graph 0).V} (p : (D.graph 0).Path a b)
    (hp : ∀ f ∈ Path.darts _ p, R f.1) : Relation.ReflTransGen (Step D.w R) a.1 b.1 := by
  induction p with
  | nil => exact .refl
  | cons p e ih =>
    obtain ⟨e, rfl, rfl⟩ := e
    exact (ih fun f hf ↦ hp f (by simp [hf])).tail ⟨e.1.1, e.1.2, hp e (by simp), rfl, rfl⟩

private lemma path_of_joined {R : Γ.E × ℤ → Prop}
    (hR : ∀ e n, R (e, n) → ∃ h h', Nonempty ((D.graph 0).Path ⟨(Γ.src e, n), h⟩
      ⟨(Γ.tgt e, n + D.w e), h'⟩)) {x y : Γ.V × ℤ} (hx)
    (h : Relation.ReflTransGen (Step D.w R) x y) :
    ∃ hy, Nonempty ((D.graph 0).Path ⟨x, hx⟩ ⟨y, hy⟩) := by
  induction h with
  | refl => exact ⟨hx, ⟨.nil⟩⟩
  | tail _ h ih =>
    obtain ⟨e, n, h, rfl, rfl⟩ := h
    obtain ⟨_, ⟨p⟩⟩ := ih
    obtain ⟨_, h', ⟨q⟩⟩ := hR e n h
    exact ⟨h', ⟨p.comp q⟩⟩

end DomainData

/-- `mag:tree-domain`: a cyclic cover has a domain whose overlap with its translate is a nonempty
tree. As in the paper, we use the coordinates in which the character is zero on a spanning tree;
then the cover is connected exactly when the weights generate `ℤ`. -/
theorem exists_domainData [Finite Γ.E] {w : Γ.E → ℤ} (hw : ∀ e, w (Γ.rev e) = -w e)
    (T : Γ.SpanningTree) (hT : ∀ e ∈ T.darts, w e = 0)
    (hgen : AddSubgroup.closure (Set.range w) = ⊤) :
    ∃ D : DomainData Γ, D.w = w ∧ (D.graph 0).IsTree := by
  -- label the geometric edges
  obtain ⟨M, c, hc0, hcM, hcr, hc⟩ : ∃ (M : ℤ) (c : Γ.E → ℤ), (∀ e, 0 ≤ c e) ∧ (∀ e, c e < M) ∧
      (∀ e, c (Γ.rev e) = c e) ∧ ∀ e f, c e = c f → f = e ∨ f = Γ.rev e :=
    ⟨Nat.card Γ.GeomEdge, fun e ↦ (Finite.equivFin Γ.GeomEdge (Γ.toGeomEdge e)).1, by simp,
      by simp, by simp, fun e f h ↦ Γ.toGeomEdge_eq_toGeomEdge_iff.mp
        ((Finite.equivFin _).injective (Fin.ext (Int.natCast_inj.mp h)))⟩
  obtain ⟨L, hL⟩ := exists_reach hw T hT hgen
  obtain ⟨W, hW⟩ := (Set.finite_range fun e ↦ |w e|).bddAbove
  replace hW (e) : |w e| ≤ W := hW ⟨e, rfl⟩
  obtain ⟨K, hLK, hWK, hK⟩ : ∃ K, L ≤ K ∧ W ≤ K ∧ 1 ≤ K :=
    ⟨max L (max W 1), by omega, by omega, by omega⟩
  replace hW (e) := abs_le.mp ((hW e).trans hWK)
  have hthr (e) := exists_threshold (a := max 0 (-w e)) (B := K)
    (Q := fun n ↦ (n ≤ K ∧ n + w e ≤ K) ∧ ¬Skipped w M c (e, n))
    (fun n _ h ↦ ⟨by omega, fun h' ↦ h.2 h'.shift⟩) (fun n _ h ↦ h.1.1) (by have := hW e; omega)
  choose hi hi1 hi2 hi3 using hthr
  have hle (e) : hi e + w e ≤ hi (Γ.rev e) := by
    have h1 := hi1 (Γ.rev e)
    rw [hw] at h1
    by_cases h : max 0 (-w e) ≤ hi e
    · have h2 := (hi3 e _ h).mp le_rfl
      refine (hi3 (Γ.rev e) _ (by rw [hw]; omega)).mpr ⟨by rw [hw]; omega, fun h' ↦ h2.2 ?_⟩
      simpa [hw] using h'.rev hw hcr
    · omega
  let D : DomainData Γ := {
    w, K, hi
    w_rev := hw
    hi_rev e := le_antisymm (by have := hle (Γ.rev e); rw [rev_rev, hw] at this; omega) (hle e)
    hi_le := hi2
    le_hi := hi1
    K_pos := hK }
  refine ⟨D, rfl, (isTree_iff _).mpr ⟨?_, ?_⟩⟩
  · -- a dart that was skipped has its ends joined by lower darts
    have hD (N : ℕ) : ∀ e n, (0 ≤ n ∧ n ≤ K) ∧ 0 ≤ n + w e ∧ n + w e ≤ K →
        (height w M c (e, n)).toNat = N →
        ∃ h h', Nonempty ((D.graph 0).Path ⟨(Γ.src e, n), h⟩ ⟨(Γ.tgt e, n + w e), h'⟩) := by
      induction N using Nat.strong_induction_on with | ind N ih => ?_
      intro e n he hN
      have h1 : 0 ≤ n ∧ n ≤ K + (0 : ℕ) := by simpa using he.1
      by_cases hs : Skipped w M c (e, n)
      · refine ⟨h1, D.path_of_joined (fun e' n' h ↦ ?_) h1 hs⟩
        obtain ⟨h2, h3, h4⟩ := h
        have h5 := le_of_height_le hc0 hcM h4.le
        dsimp only at h2 h3 h5
        refine ih _ ?_ e' n' (by omega) rfl
        rw [← hN]
        have : 0 ≤ height w M c (e', n') := add_nonneg (mul_nonneg
          ((hc0 e).trans (hcM e).le) (by dsimp; omega)) (hc0 _)
        omega
      · have h2 : n ≤ hi e := (hi3 e n (by omega)).mpr ⟨by omega, hs⟩
        exact ⟨h1, by simpa using he.2, ⟨Quiver.Hom.toPath
          ⟨⟨(e, n), he.1.1, he.2.1, by simpa using h2⟩, rfl, rfl⟩⟩⟩
    obtain ⟨⟨v⟩, -⟩ := (connected_iff _).mp ((nonempty_spanningTree_iff Γ).mp ⟨T⟩)
    refine (connected_iff _).mpr ⟨⟨⟨(v, 0), le_rfl, by dsimp [D]; omega⟩⟩,
      (preconnected_iff _).mpr fun x y ↦ ?_⟩
    have hx := x.2
    have hy := y.2
    have : D.K = K := rfl
    simp only [this] at hx hy
    exact (D.path_of_joined (fun e n h ↦ hD _ e n h rfl) x.2
      (hL K hLK x.1.1 y.1.1 x.1.2 y.1.2 (by omega) (by omega) (by omega) (by omega))).2
  · refine isAcyclic_of_height (fun x ↦ height w M c x.1) (fun x ↦ height_rev hw hcr _ _)
      (fun x y h ↦ (height_eq hc0 hcM hw hc h).imp Subtype.ext Subtype.ext) fun x p ↦ ?_
    by_contra! hlt
    have hx := x.2
    refine ((hi3 x.1.1 x.1.2 (max_le hx.1 (by have := hx.2.1; dsimp only [D] at this; omega))).mp
      (by simpa using hx.2.2)).2 (D.joined_of_path p fun f hf ↦ ⟨f.2.1, f.2.2.1, hlt f hf⟩)

end Gersten
