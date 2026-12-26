module

public import Gersten.Magnus.Layers
import Mathlib.Tactic.LinearCombination
import TauCeti.GroupTheory.GraphOfGroups.Rank

/-!
# Characters and lifts of the relator

This file prepares the proof of `mag:splitting`. We choose the character and the spanning tree that
define a domain, lift the relator to a union of translates of the domain, and show that the
complexity decreases.
-/

@[expose] public section

open TauCeti SerreGraph

namespace Gersten

section Character

/-- One equation on two integers has a primitive solution. -/
private lemma exists_isCoprime (a b : ℤ) : ∃ x y : ℤ, IsCoprime x y ∧ x * a + y * b = 0 := by
  by_cases h : a = 0 ∧ b = 0
  · exact ⟨1, 0, isCoprime_one_left, by simp [h.1]⟩
  have hg : Int.gcd a b ≠ 0 := by rwa [Ne, Int.gcd_eq_zero_iff]
  have hg' : (Int.gcd a b : ℤ) ≠ 0 := by exact_mod_cast hg
  obtain ⟨a', ha⟩ := Int.gcd_dvd_left a b
  obtain ⟨b', hb⟩ := Int.gcd_dvd_right a b
  refine ⟨b', -a', ⟨Int.gcdB a b, -Int.gcdA a b, mul_left_cancel₀ hg' ?_⟩, ?_⟩
  · linear_combination (-Int.gcdA a b) * ha - Int.gcdB a b * hb - Int.gcd_eq_gcd_ab a b
  · linear_combination b' * ha - a' * hb

variable {Γ : SerreGraph.{0, 0}}

open Classical in
/-- The signed count of the dart `d`. -/
private noncomputable def sign (d e : Γ.E) : ℤ := if e = d then 1 else if e = Γ.rev d then -1 else 0

private lemma sign_rev (d e : Γ.E) : sign d (Γ.rev e) = -sign d e := by
  have h := Γ.rev_ne d
  unfold sign
  rw [Γ.rev_injective.eq_iff, show Γ.rev e = d ↔ e = Γ.rev d from
    ⟨fun h ↦ by rw [← h, Γ.rev_rev], fun h ↦ by rw [h, Γ.rev_rev]⟩]
  split_ifs with h1 h2 h2 <;> first | rfl | exact absurd (h1.symm.trans h2) h

/-- In rank at least two there is a surjective character to `ℤ` that is zero on a given spanning
tree and has sum zero on a given list. -/
lemma exists_weights [Finite Γ.V] [Finite Γ.E] (hconn : Γ.Connected)
    (hX : 2 ≤ Nat.card Γ.GeomEdge + 1 - Nat.card Γ.V) (T : Γ.SpanningTree) (L : List Γ.E) :
    ∃ w : Γ.E → ℤ, (∀ e, w (Γ.rev e) = -w e) ∧ (∀ e ∈ T.darts, w e = 0) ∧
      AddSubgroup.closure (Set.range w) = ⊤ ∧ (L.map w).sum = 0 := by
  obtain ⟨⟨v⟩, -⟩ := (connected_iff _).mp hconn
  obtain ⟨O, hO⟩ := Γ.exists_isOrientation
  have hfg := hconn.fg_pathGroup v
  have h1 := hconn.rank_pathGroup_add_card v
  rw [T.rank_pathGroup v hO] at h1
  have h2 : 1 < Nat.card ↥(O \ T.darts) := by
    omega
  obtain ⟨⟨d₁, h₁, h₁'⟩, ⟨d₂, h₂, h₂'⟩, hne⟩ := (Finite.one_lt_card_iff_nontrivial.mp h2)
  replace hne : d₁ ≠ d₂ := fun h ↦ hne (Subtype.ext h)
  obtain ⟨x, y, hxy, h0⟩ := exists_isCoprime (L.map (sign d₁)).sum
    (L.map (sign d₂)).sum
  have hne₁ : d₁ ≠ Γ.rev d₂ := by
    rintro rfl; exact hO.rev_notMem_of_mem _ _ h₂ h₁
  have hne₂ : d₂ ≠ Γ.rev d₁ := by
    rintro rfl; exact hO.rev_notMem_of_mem _ _ h₁ h₂
  refine ⟨fun e ↦ x * sign d₁ e + y * sign d₂ e, fun e ↦ ?_, fun e he ↦ ?_, ?_, ?_⟩
  · simp only [sign_rev]; ring
  · have (d) (hd : d ∉ T.darts) : sign d e = 0 := by
      have h3 : e ≠ d := by rintro rfl; exact hd he
      have h4 : e ≠ Γ.rev d := by
        rintro rfl; exact hd (by simpa using T.rev_mem _ he)
      simp [sign, h3, h4]
    simp [this _ h₁', this _ h₂']
  · obtain ⟨u, v, huv⟩ := hxy
    rw [AddSubgroup.eq_top_iff']
    intro n
    have hx := AddSubgroup.subset_closure (k := Set.range fun e ↦ x * sign d₁ e + y * sign d₂ e)
      ⟨d₁, rfl⟩
    have hy := AddSubgroup.subset_closure (k := Set.range fun e ↦ x * sign d₁ e + y * sign d₂ e)
      ⟨d₂, rfl⟩
    simp only [sign, ite_true, hne, hne.symm, hne₁, hne₂, ite_false, mul_zero, mul_one, zero_add,
      add_zero, SetLike.mem_coe] at hx hy
    have := AddSubgroup.add_mem _ (AddSubgroup.zsmul_mem _ hx (n * u))
      (AddSubgroup.zsmul_mem _ hy (n * v))
    convert! this using 1
    simp only [smul_eq_mul]
    linear_combination (-n) * huv
  · rw [← h0]
    simp [List.sum_map_add, List.sum_map_mul_left]

/-- A spanning tree of the graph that contains a spanning tree of the support of the relator. -/
lemma exists_tree (X : GraphPresentation) : ∃ T : X.graph.SpanningTree,
    ∀ e ∈ Path.darts X.graph X.rel, ∃ p : X.graph.Path (X.graph.src e) (X.graph.tgt e),
      ∀ f ∈ Path.darts X.graph p, f ∈ T.darts ∧
        (f ∈ Path.darts X.graph X.rel ∨ X.graph.rev f ∈ Path.darts X.graph X.rel) := by
  let D : Set X.graph.E :=
    {e | e ∈ Path.darts X.graph X.rel ∨ X.graph.rev e ∈ Path.darts X.graph X.rel}
  have hrev : ∀ e ∈ D, X.graph.rev e ∈ D := fun e he ↦ by
    simpa [D, or_comm] using he
  let A : Set X.graph.V := insert X.base (X.graph.src '' D)
  have hsrc : ∀ e ∈ D, X.graph.src e ∈ A := fun e he ↦ .inr ⟨e, he, rfl⟩
  have htgt : ∀ e ∈ D, X.graph.tgt e ∈ A := fun e he ↦ by
    simpa using hsrc _ (hrev e he)
  have key (e) (he : e ∈ Path.darts X.graph X.rel) :
      Nonempty ((X.graph.subgraph A D hsrc hrev).Path ⟨X.base, .inl rfl⟩
        ⟨X.graph.src e, hsrc e (.inl he)⟩) ∧
      Nonempty ((X.graph.subgraph A D hsrc hrev).Path ⟨X.base, .inl rfl⟩
        ⟨X.graph.tgt e, htgt e (.inl he)⟩) := by
    obtain ⟨q, r, hqr⟩ := Path.exists_eq_cons_comp_of_mem_darts _ X.rel he
    have hq : ∀ f ∈ Path.darts X.graph (q.cons (X.graph.dart e)), f ∈ D := fun f hf ↦ .inl <| by
      rw [hqr, Path.darts_comp, List.mem_append]
      exact .inl hf
    exact ⟨⟨(X.graph.exists_subgraph_path A D hsrc hrev q
        (fun f hf ↦ hq f (by simp [hf])) _ _).choose⟩,
      ⟨(X.graph.exists_subgraph_path A D hsrc hrev _ hq _ _).choose⟩⟩
  have hconn : (X.graph.subgraph A D hsrc hrev).Connected := by
    refine (connected_iff _).mpr ⟨⟨⟨X.base, .inl rfl⟩⟩,
      preconnected_of_forall_nonempty_path _ ⟨X.base, .inl rfl⟩ ?_⟩
    rintro ⟨_, rfl | ⟨e, he, rfl⟩⟩
    · exact ⟨.nil⟩
    · rcases he with he' | he'
      · exact (key e he').1
      · have := (key _ he').2
        simpa only [tgt_rev] using this
  obtain ⟨T₀⟩ := exists_spanningTree _ hconn
  obtain ⟨T, hT⟩ := exists_spanningTree_extending X.connected
    (X.graph.subgraphInclusion_mapV_injective A D hsrc hrev)
    (X.graph.subgraphInclusion_mapE_injective A D hsrc hrev) T₀
  refine ⟨T, fun e he ↦ ⟨push (X.graph.subgraphInclusion A D hsrc hrev)
    (T₀.path ⟨X.graph.src e, hsrc e (.inl he)⟩ ⟨X.graph.tgt e, htgt e (.inl he)⟩), fun f hf ↦ ?_⟩⟩
  replace hf := (congrArg (f ∈ ·) (darts_push _ _)).mp hf
  obtain ⟨g, hg, rfl⟩ := List.mem_map.mp hf
  exact ⟨hT g (T₀.mem_of_mem_darts_path hg), g.2⟩

lemma rel_darts_ne_nil (X : GraphPresentation) : Path.darts X.graph X.rel ≠ [] :=
  fun h ↦ X.rel_ne_nil (Path.darts_injective _ (h.trans (Path.darts_nil _ _).symm))

end Character

/-- The decrease of the complexity. If the lift of the relator identifies no vertices, then we need
that the rank decreases. -/
lemma complexity_lt {X : GraphPresentation} {Δ : SerreGraph.{0, 0}} [Finite Δ.V] {p : Δ.Hom X.graph}
    {b : Δ.V} {l : Δ.Path b b} (hl : (Path.darts _ l).map p.mapE = Path.darts X.graph X.rel)
    (h : Set.InjOn p.mapV {v | ∃ e ∈ Path.darts _ l, Δ.src e = v} →
      Nat.card Δ.GeomEdge + 1 - Nat.card Δ.V < X.rank) :
    toLex (l.length - {v | ∃ e ∈ Path.darts _ l, Δ.src e = v}.ncard,
      Nat.card Δ.GeomEdge + 1 - Nat.card Δ.V) < X.complexity := by
  classical
  set A := {v | ∃ e ∈ Path.darts _ l, Δ.src e = v}
  have hlen : l.length = X.rel.length := by
    rw [← Path.length_darts, ← Path.length_darts, ← hl, List.length_map]
  have himage : {v | ∃ e ∈ Path.darts X.graph X.rel, X.graph.src e = v} =
      p.mapV '' A := by
    ext v
    simp only [← hl, List.mem_map, Set.mem_ofPred_eq, Set.mem_image, A]
    constructor
    · rintro ⟨_, ⟨f, hf, rfl⟩, rfl⟩
      exact ⟨_, ⟨f, hf, rfl⟩, (p.map_src f).symm⟩
    · rintro ⟨_, ⟨f, hf, rfl⟩, rfl⟩
      exact ⟨_, ⟨f, hf, rfl⟩, p.map_src f⟩
  have hle : A.ncard ≤ l.length := by
    have : A = ↑((Path.darts _ l).map Δ.src).toFinset := by
      ext v; simp [A]
    rw [this, Set.ncard_coe_finset, ← Path.length_darts]
    exact (List.toFinset_card_le _).trans (by simp)
  have hle' : (p.mapV '' A).ncard ≤ A.ncard := Set.ncard_image_le
  rw [GraphPresentation.complexity, Prod.Lex.toLex_lt_toLex, himage, hlen]
  rw [hlen] at hle
  by_cases hinj : Set.InjOn p.mapV A
  · right
    exact ⟨by rw [hinj.ncard_image], h hinj⟩
  · left
    have : (p.mapV '' A).ncard ≠ A.ncard := fun h ↦
      hinj (Set.injOn_of_ncard_image_eq h)
    dsimp only
    omega

namespace DomainData

variable {X : GraphPresentation} (D : DomainData X.graph)

/-- The relator lifts to a circuit in the union of `s` translates. -/
def HasLift (s : ℕ) : Prop :=
  ∃ (b : (D.graph s).V) (l : (D.graph s).Path b b),
    (Path.darts _ l).map (D.proj s).mapE = Path.darts X.graph X.rel

variable {D}

/-- A path lifts to the cover from any height, if there is enough room. -/
private lemma exists_path_lift {a b : X.graph.V} (p : X.graph.Path a b) :
    ∃ B : ℤ, 0 ≤ B ∧ ∀ (n : ℤ) (s : ℕ) (x : (D.graph s).V), B ≤ n → n + B ≤ s → x.1 = (a, n) →
      ∃ (y : (D.graph s).V) (p' : (D.graph s).Path x y),
        y.1 = (b, n + ((Path.darts X.graph p).map D.w).sum) ∧
        (Path.darts _ p').map (D.proj s).mapE = Path.darts X.graph p := by
  have hK := D.K_pos
  induction p with
  | nil => exact ⟨0, le_rfl, fun n s x _ _ hx ↦ ⟨x, .nil, by simp [hx], by simp⟩⟩
  | cons p e ih =>
    obtain ⟨e, rfl, rfl⟩ := e
    obtain ⟨B, hB, h⟩ := ih
    refine ⟨B + |D.w e| + |D.hi e| + |((Path.darts X.graph p).map D.w).sum|, by positivity,
      fun n s x hn hs hx ↦ ?_⟩
    have h1 := abs_le.mp (le_refl |((Path.darts X.graph p).map D.w).sum|)
    have h3 := neg_abs_le (D.w e)
    have h4 := neg_abs_le (D.hi e)
    have h5 := abs_nonneg (D.w e)
    have h6 := abs_nonneg (D.hi e)
    obtain ⟨y, p', hy, hp'⟩ := h n s x (by omega) (by omega) hx
    let f : (D.graph s).E := ⟨(e, n + ((Path.darts X.graph p).map D.w).sum), by
      dsimp only; omega, by dsimp only; omega, by dsimp only; omega⟩
    obtain rfl : (D.graph s).src f = y := Subtype.ext hy.symm
    refine ⟨_, p'.cons ((D.graph s).dart f), (tgt_val f).trans ?_, ?_⟩
    · simp [f, add_assoc]
    · rw [Path.darts_cons, List.map_append, hp', Path.darts_cons, dart_val]
      rfl

lemma exists_hasLift (hw : ((Path.darts X.graph X.rel).map D.w).sum = 0) :
    ∃ s, D.HasLift s := by
  have hK := D.K_pos
  obtain ⟨B, hB, h⟩ := exists_path_lift (D := D) X.rel
  obtain ⟨x, hx⟩ : ∃ x : (D.graph (2 * B).toNat).V, x.1 = (X.base, B) :=
    ⟨⟨(X.base, B), by dsimp only; omega⟩, rfl⟩
  obtain ⟨y, p, hy, hp⟩ := h B _ x le_rfl (by omega) hx
  obtain rfl : y = x := Subtype.ext (by rw [hy, hx, hw, add_zero])
  exact ⟨_, _, p, hp⟩

/-- If the character vanishes on every edge of the relator, then one domain contains a lift. -/
lemma hasLift_one (hw : ∀ e ∈ Path.darts X.graph X.rel, D.w e = 0) : D.HasLift 1 := by
  have hK := D.K_pos
  have key {a b : X.graph.V} (p : X.graph.Path a b) (hp : ∀ e ∈ Path.darts X.graph p, D.w e = 0)
      (x : (D.graph 1).V) (hx : x.1 = (a, 0)) :
      ∃ (y : (D.graph 1).V) (p' : (D.graph 1).Path x y), y.1 = (b, 0) ∧
        (Path.darts _ p').map (D.proj 1).mapE = Path.darts X.graph p := by
    induction p with
    | nil => exact ⟨x, .nil, hx, by simp⟩
    | cons p e ih =>
      obtain ⟨e, rfl, rfl⟩ := e
      obtain ⟨y, p', hy, hp'⟩ := ih fun f hf ↦ hp f (by simp [hf])
      have he := hp e (by simp)
      have := D.le_hi e
      let f : (D.graph 1).E := ⟨(e, 0), le_rfl, by simp [he], by dsimp only; push_cast; omega⟩
      obtain rfl : (D.graph 1).src f = y := Subtype.ext hy.symm
      refine ⟨_, p'.cons ((D.graph 1).dart f), (tgt_val f).trans (by simp [f, he]), ?_⟩
      rw [Path.darts_cons, List.map_append, hp', Path.darts_cons, dart_val]
      rfl
  obtain ⟨x, hx⟩ : ∃ x : (D.graph 1).V, x.1 = (X.base, 0) :=
    ⟨⟨(X.base, 0), le_rfl, by dsimp only; omega⟩, rfl⟩
  obtain ⟨y, p, hy, hp⟩ := key X.rel hw x hx
  obtain rfl : y = x := Subtype.ext (hy.trans hx.symm)
  exact ⟨_, p, hp⟩

/-- A lift that is injective on vertices only uses darts on which the character is zero, if the ends
of each dart of the relator are joined by a path in the support of the relator on which the
character is zero. -/
lemma w_eq_zero_of_injOn
    (hT : ∀ e ∈ Path.darts X.graph X.rel, ∃ p : X.graph.Path (X.graph.src e) (X.graph.tgt e),
      ∀ f ∈ Path.darts X.graph p, D.w f = 0 ∧
        (f ∈ Path.darts X.graph X.rel ∨ X.graph.rev f ∈ Path.darts X.graph X.rel))
    {s : ℕ} {b : (D.graph s).V} {l : (D.graph s).Path b b}
    (hl : (Path.darts _ l).map (D.proj s).mapE = Path.darts X.graph X.rel)
    (hinj : Set.InjOn (D.proj s).mapV {v | ∃ e ∈ Path.darts _ l, (D.graph s).src e = v})
    {e : X.graph.E} (he : e ∈ Path.darts X.graph X.rel) : D.w e = 0 := by
  -- the vertices of the lift, as a set of pairs
  let A : Set (X.graph.V × ℤ) := {v | ∃ e ∈ Path.darts _ l, ((D.graph s).src e).1 = v}
  have hA {v n n'} (h : (v, n) ∈ A) (h' : (v, n') ∈ A) : n = n' := by
    obtain ⟨f, hf, hf'⟩ := h
    obtain ⟨g, hg, hg'⟩ := h'
    have := hinj ⟨f, hf, rfl⟩ ⟨g, hg, rfl⟩
      ((congrArg Prod.fst hf').trans (congrArg Prod.fst hg').symm)
    exact congrArg Prod.snd (hf'.symm.trans ((congrArg Subtype.val this).trans hg'))
  have htgt (f) (hf : f ∈ Path.darts _ l) : ((D.graph s).tgt f).1 ∈ A := by
    have := (Path.map_tgt_darts_perm _ l).mem_iff.mp (List.mem_map_of_mem hf)
    obtain ⟨g, hg, hg'⟩ := List.mem_map.mp this
    exact ⟨g, hg, congrArg Subtype.val hg'⟩
  have hlift (f) (hf : f ∈ Path.darts X.graph X.rel) :
      ∃ n, (X.graph.src f, n) ∈ A ∧ (X.graph.tgt f, n + D.w f) ∈ A := by
    rw [← hl] at hf
    obtain ⟨g, hg, rfl⟩ := List.mem_map.mp hf
    exact ⟨g.1.2, ⟨g, hg, rfl⟩, htgt g hg⟩
  have hpath {a b : X.graph.V} (p : X.graph.Path a b)
      (hp : ∀ f ∈ Path.darts X.graph p, D.w f = 0 ∧
        (f ∈ Path.darts X.graph X.rel ∨ X.graph.rev f ∈ Path.darts X.graph X.rel)) {n}
      (hn : (a, n) ∈ A) : (b, n) ∈ A := by
    induction p with
    | nil => exact hn
    | cons p f ih =>
      obtain ⟨f, rfl, rfl⟩ := f
      have hf := hp f (by simp)
      have ih := ih fun f hf ↦ hp f (by simp [hf])
      rcases hf.2 with hf' | hf'
      · obtain ⟨n', h1, h2⟩ := hlift f hf'
        rw [hf.1, add_zero] at h2
        rwa [hA ih h1]
      · obtain ⟨n', h1, h2⟩ := hlift _ hf'
        rw [D.w_rev, hf.1, neg_zero, add_zero, tgt_rev] at h2
        rw [src_rev] at h1
        rwa [hA ih h2]
  obtain ⟨p, hp⟩ := hT e he
  obtain ⟨n, h1, h2⟩ := hlift e he
  have := hA (hpath p hp h1) h2
  omega

end DomainData

end Gersten
