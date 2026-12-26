module

public import Gersten.External.Brinkmann.Cayley
public import Gersten.External.Brinkmann.Stratum
public import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected
public import Mathlib.Data.ZMod.Basic
import Gersten.External.Brinkmann.Retract
import TauCeti.Combinatorics.Graph.Serre.OfSimpleGraph
import Mathlib.Combinatorics.SimpleGraph.Acyclic
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

/-!
# Trees from potentials

A connected graph is a tree if every labelling of its edges has a potential. We attach chains of new
points to a tree in this way.
-/

@[expose] public section

open TauCeti

namespace Gersten.Brinkmann

variable {V X A F : Type*}

lemma exists_isTreeDist_of_potential (G : SimpleGraph X) (hG : G.Connected)
    (hpot : ∀ c : X → X → ZMod 2, (∀ x y, c x y = c y x) →
      ∃ f : X → ZMod 2, ∀ x y, G.Adj x y → f y = f x + c x y) :
    ∃ D : X → X → ℕ, IsTreeDist D ∧ ∀ x y, D x y = 1 ↔ G.Adj x y := by
  classical
  have hT : G.IsTree := ⟨hG, SimpleGraph.isAcyclic_iff_forall_adj_isBridge.mpr fun u v huv ↦ by
    obtain ⟨f, hf⟩ := hpot (fun x y ↦ if s(x, y) = s(u, v) then 1 else 0)
      fun x y ↦ by rw [Sym2.eq_swap]
    rw [SimpleGraph.isBridge_iff]
    rintro ⟨p⟩
    have h1 (x y : X) (p : (G.deleteEdges {s(u, v)}).Walk x y) : f y = f x := by
      induction p with
      | nil => rfl
      | cons h _ ih =>
        rw [SimpleGraph.deleteEdges_adj] at h
        rw [ih, hf _ _ h.1, ite_eq_right (by simpa using h.2), add_zero]
    have h2 := hf u v huv
    rw [h1 _ _ p, ite_eq_left rfl, left_eq_add] at h2
    exact absurd h2 (by decide)⟩
  have hd := isTreeDist_of_isTree ((SimpleGraph.isTree_toSerreGraph_iff G).mpr hT)
  refine ⟨G.toSerreGraph.dist, hd, fun x y ↦ ⟨fun h ↦ ?_, fun h ↦ ?_⟩⟩
  · obtain ⟨p, hp⟩ := TauCeti.SerreGraph.exists_length_eq_dist
      (((SimpleGraph.isTree_toSerreGraph_iff G).mpr hT).nonempty_path x y)
    have h1 : (G.serrePathToWalk p).length = 1 := by
      rw [← SimpleGraph.Walk.length_toSerrePath, SimpleGraph.toSerrePath_serrePathToWalk, hp]
      exact h
    exact SimpleGraph.Walk.adj_of_length_eq_one h1
  · have h1 := SerreGraph.dist_le_length (Γ := G.toSerreGraph)
      (@Quiver.Hom.toPath G.toSerreGraph.V G.toSerreGraph.toQuiver x y (G.toSerreGraphArrow h))
    have h2 : G.toSerreGraph.dist x y ≠ 0 := fun h0 ↦ h.ne ((hd.eq_zero_iff x y).mp h0)
    simp only [Quiver.Path.length_toPath] at h1
    exact le_antisymm h1 (Nat.one_le_iff_ne_zero.mpr h2)

/-- New points `X` are attached to a tree by chains. A positive edge `g` is replaced by an edge
between the two new points `tip g` and `tip (rev g)`. -/
structure IsStar (d e : V → V → ℕ) (org : A → V) (rev : A → A) (up : X → V ⊕ X) (root : X → V)
    (ht : X → ℕ) (tip : A → X) : Prop where
  rev_rev g : rev (rev g) = g
  edge g : d (org g) (org (rev g)) = 1 ∧ e (org g) (org (rev g)) ≠ 0
  exists_dir x y : d x y = 1 → e x y ≠ 0 → ∃ g, org g = x ∧ org (rev g) = y
  ext g g' : org g = org g' → org (rev g) = org (rev g') → g = g'
  root_inl a v : up a = .inl v → root a = v
  root_inr a b : up a = .inr b → root b = root a ∧ ht b < ht a
  tip g : e (org g) (root (tip g)) = 0

/-- The edges of the new tree. -/
inductive StarAdj (d e : V → V → ℕ) (rev : A → A) (up : X → V ⊕ X) (tip : A → X) :
    V ⊕ X → V ⊕ X → Prop
  | zero x y : d x y = 1 → e x y = 0 → StarAdj d e rev up tip (.inl x) (.inl y)
  | up a : StarAdj d e rev up tip (.inr a) (up a)
  | down a : StarAdj d e rev up tip (up a) (.inr a)
  | tip g : StarAdj d e rev up tip (.inr (tip g)) (.inr (tip (rev g)))

/-- Recursion along the chains. -/
lemma exists_rec {M : Type*} {up : X → V ⊕ X} {ht : X → ℕ}
    (hup : ∀ a b, up a = .inr b → ht b < ht a) (t₀ : V → M) (φ : X → M → M) :
    ∃ t : X → M, ∀ a, t a = φ a (Sum.elim t₀ t (up a)) := by
  by_cases hM : IsEmpty X
  · exact ⟨fun a ↦ hM.elim a, fun a ↦ hM.elim a⟩
  obtain ⟨m₀⟩ : Nonempty M := by
    obtain ⟨a⟩ := not_isEmpty_iff.mp hM
    induction hn : ht a using Nat.strong_induction_on generalizing a with
    | ind n ih =>
      cases h : up a with
      | inl v => exact ⟨t₀ v⟩
      | inr b => exact ih _ (hn ▸ hup a b h) b rfl
  let T : ℕ → X → M := Nat.rec (fun _ ↦ m₀) fun _ T a ↦ φ a (Sum.elim t₀ T (up a))
  have hT (n : ℕ) (a : X) : T (n + 1) a = φ a (Sum.elim t₀ (T n) (up a)) := rfl
  have key (n : ℕ) : ∀ m m' a, ht a < n → n ≤ m → n ≤ m' → T m a = T m' a := by
    induction n with
    | zero => omega
    | succ n ih =>
      intro m m' a h1 h2 h3
      obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' (Nat.zero_lt_of_lt h2)
      obtain ⟨m', rfl⟩ := Nat.exists_eq_add_of_le' (Nat.zero_lt_of_lt h3)
      rw [hT, hT]
      cases h : up a with
      | inl v => rfl
      | inr b =>
        have := hup a b h
        simp only [Sum.elim_inr]
        rw [ih m m' b (by omega) (by omega) (by omega)]
  refine ⟨fun a ↦ T (ht a + 1) a, fun a ↦ ?_⟩
  beta_reduce
  rw [hT]
  cases h : up a with
  | inl v => rfl
  | inr b =>
    have := hup a b h
    simp only [Sum.elim_inr]
    rw [key (ht b + 1) (ht a) (ht b + 1) b (by omega) (by omega) le_rfl]

lemma IsTreeDist.exists_zmod_potential {d : V → V → ℕ} (hd : IsTreeDist d) (c : V → V → ZMod 2)
    (hc : ∀ x y, c x y = c y x) : ∃ f : V → ZMod 2, ∀ x y, d x y = 1 → f y = f x + c x y := by
  by_cases hV : IsEmpty V
  · exact ⟨fun x ↦ 0, fun x ↦ hV.elim x⟩
  · obtain ⟨o⟩ := not_isEmpty_iff.mp hV
    obtain ⟨f, -, hf⟩ := hd.exists_potential (G := Multiplicative (ZMod 2))
      (fun x y ↦ .ofAdd (c x y)) (fun x y ↦ by rw [hc, ← ofAdd_neg, ZModModule.neg_eq_self]) o
    exact ⟨fun x ↦ (f x).toAdd, fun x y hxy ↦ by simp [hf x y hxy]⟩

lemma StarAdj.symm {d e : V → V → ℕ} {rev : A → A} {up : X → V ⊕ X} {tip : A → X}
    (hrev : ∀ g, rev (rev g) = g) (hd : ∀ x y, d x y = d y x) (he : ∀ x y, e x y = e y x)
    {a b : V ⊕ X} (h : StarAdj d e rev up tip a b) : StarAdj d e rev up tip b a := by
  cases h with
  | zero x y h1 h2 => exact .zero y x (hd x y ▸ h1) (he x y ▸ h2)
  | up a => exact .down a
  | down a => exact .up a
  | tip g =>
    have := StarAdj.tip (d := d) (e := e) (rev := rev) (up := up) (tip := tip) (rev g)
    rwa [hrev] at this

theorem IsStar.exists_isTreeDist {d e : V → V → ℕ} {org : A → V} {rev : A → A} {up : X → V ⊕ X}
    {root : X → V} {ht : X → ℕ} {tip : A → X} (hS : IsStar d e org rev up root ht tip)
    (hd : IsTreeDist d) (hsymm : ∀ x y, e x y = e y x) (htri : ∀ x y z, e x z ≤ e x y + e y z)
    (hadd : ∀ a x b, Btw d a x b → e a x + e x b = e a b) (hV : Nonempty V) :
    ∃ D : V ⊕ X → V ⊕ X → ℕ, IsTreeDist D ∧ ∀ a b, D a b = 1 ↔ StarAdj d e rev up tip a b := by
  classical
  have hself (x : V) : e x x = 0 := by have := hadd x x x (hd.left x x); omega
  have hup (a b : X) (h : up a = .inr b) : ht b < ht a := (hS.root_inr a b h).2
  have hirr {a b : V ⊕ X} (h : StarAdj d e rev up tip a b) : a ≠ b := by
    cases h with
    | zero x y h1 _ =>
      rintro h
      rw [Sum.inl.inj h, hd.self] at h1
      omega
    | up a => exact fun h ↦ (hup a a h.symm).false
    | down a => exact fun h ↦ (hup a a h).false
    | tip g =>
      intro h
      have h1 := hS.tip g
      have h2 := hS.tip (rev g)
      rw [← Sum.inr.inj h, hsymm] at h2
      have := htri (org g) (root (tip g)) (org (rev g))
      have := (hS.edge g).2
      omega
  let G : SimpleGraph (V ⊕ X) :=
    { Adj := StarAdj d e rev up tip
      symm := ⟨fun _ _ ↦ StarAdj.symm hS.rev_rev hd.comm hsymm⟩
      loopless := ⟨fun _ h ↦ hirr h rfl⟩ }
  refine exists_isTreeDist_of_potential G ?_ fun c hc ↦ ?_
  · -- Every point is joined to the old tree.
    have h1 (a : X) : G.Reachable (.inr a) (.inl (root a)) := by
      induction hn : ht a using Nat.strong_induction_on generalizing a with
      | ind n ih =>
        have h2 : G.Adj (.inr a) (up a) := .up a
        cases h : up a with
        | inl v => rw [hS.root_inl a v h, ← h]; exact h2.reachable
        | inr b =>
          obtain ⟨h3, h4⟩ := hS.root_inr a b h
          rw [h] at h2
          rw [← h3]
          exact h2.reachable.trans (ih _ (hn ▸ h4) b rfl)
    have h0 (x y : V) : e x y = 0 → G.Reachable (.inl x) (.inl y) := by
      induction y using hd.induction_on x with
      | h0 => intro; rfl
      | h y y' hyy' hb ih =>
        intro h
        have := hadd _ _ _ hb
        exact (ih (by omega)).trans (SimpleGraph.Adj.reachable (.zero y y' hyy' (by omega)))
    have h2 (x y : V) : G.Reachable (.inl x) (.inl y) := by
      induction y using hd.induction_on x with
      | h0 => rfl
      | h y y' hyy' _ ih =>
        refine ih.trans ?_
        by_cases he : e y y' = 0
        · exact SimpleGraph.Adj.reachable (.zero y y' hyy' he)
        · obtain ⟨g, rfl, rfl⟩ := hS.exists_dir y y' hyy' he
          have h3 : G.Adj (.inr (tip g)) (.inr (tip (rev g))) := StarAdj.tip g
          exact (h0 _ _ (hS.tip g)).trans ((h1 _).symm.trans (h3.reachable.trans
            ((h1 _).trans (h0 _ _ (hS.tip (rev g))).symm)))
    obtain ⟨o⟩ := hV
    have h3 (a : V ⊕ X) : G.Reachable a (.inl o) := by
      cases a with
      | inl x => exact h2 x o
      | inr a => exact (h1 a).trans (h2 _ o)
    exact { preconnected := fun a b ↦ (h3 a).trans (h3 b).symm, nonempty := ⟨.inl o⟩ }
  · -- A potential on the fibers, then on the chains, then on the old tree.
    have two : (2 : ZMod 2) = 0 := rfl
    obtain ⟨f₀, hf₀⟩ := hd.exists_zmod_potential (fun x y ↦ c (.inl x) (.inl y)) fun x y ↦ hc _ _
    obtain ⟨t, ht'⟩ := exists_rec hup f₀ fun a m ↦ m + c (.inr a) (up a)
    let l (g : A) : ZMod 2 := t (tip g) + f₀ (org g)
    let c' (x y : V) : ZMod 2 := if h : ∃ g, org g = x ∧ org (rev g) = y then
      l h.choose + l (rev h.choose) + c (.inr (tip h.choose)) (.inr (tip (rev h.choose)))
      else c (.inl x) (.inl y)
    have hc1 (g : A) : c' (org g) (org (rev g)) =
        l g + l (rev g) + c (.inr (tip g)) (.inr (tip (rev g))) := by
      have h : ∃ g', org g' = org g ∧ org (rev g') = org (rev g) := ⟨g, rfl, rfl⟩
      have h1 := hS.ext _ g h.choose_spec.1 h.choose_spec.2
      simp only [c', dite_eq_left h, h1]
    have hc0 (x y : V) (h : e x y = 0) : c' x y = c (.inl x) (.inl y) :=
      dite_eq_right fun ⟨g, h1, h2⟩ ↦ (hS.edge g).2 (by rw [h1, h2, h])
    have hc2 (x y : V) : c' x y = c' y x := by
      by_cases h : ∃ g, org g = x ∧ org (rev g) = y
      · obtain ⟨g, rfl, rfl⟩ := h
        have h1 := hc1 (rev g)
        rw [hS.rev_rev] at h1
        rw [hc1, h1, hc (.inr (tip (rev g)))]
        ring
      · have h' : ¬∃ g, org g = y ∧ org (rev g) = x := fun ⟨g, h1, h2⟩ ↦
          h ⟨rev g, h2, by rw [hS.rev_rev, h1]⟩
        simp only [c', dite_eq_right h, dite_eq_right h']
        exact hc _ _
    obtain ⟨f, hf⟩ := hd.exists_zmod_potential c' hc2
    have hfib (x y : V) : e x y = 0 → f y + f₀ y = f x + f₀ x := by
      induction y using hd.induction_on x with
      | h0 => intro; rfl
      | h y y' hyy' hb ih =>
        intro h
        have := hadd _ _ _ hb
        have h1 := hf y y' hyy'
        rw [hc0 y y' (by omega)] at h1
        linear_combination ih (by omega) + h1 + hf₀ y y' hyy' + c (.inl y) (.inl y') * two
    let f' : V ⊕ X → ZMod 2 := Sum.elim f fun a ↦ t a + f₀ (root a) + f (root a)
    have hf'up (a : X) : f' (up a) = f' (.inr a) + c (.inr a) (up a) := by
      have h1 := ht' a
      cases h : up a with
      | inl v =>
        rw [h] at h1
        simp only [f', Sum.elim_inl, Sum.elim_inr, hS.root_inl a v h] at h1 ⊢
        linear_combination -h1 - (f₀ v + c (.inr a) (.inl v)) * two
      | inr b =>
        rw [h] at h1
        simp only [f', Sum.elim_inr, (hS.root_inr a b h).1] at h1 ⊢
        linear_combination -h1 - c (.inr a) (.inr b) * two
    refine ⟨f', fun a b hab ↦ ?_⟩
    replace hab : StarAdj d e rev up tip a b := hab
    cases hab with
    | zero x y h1 h2 => exact (hf x y h1).trans (by rw [hc0 x y h2]; rfl)
    | up a => exact hf'up a
    | down a =>
      rw [hf'up, hc (up a)]
      linear_combination -c (.inr a) (up a) * two
    | tip g =>
      have h1 := hf _ _ (hS.edge g).1
      rw [hc1] at h1
      have h2 := hfib _ _ (hS.tip g)
      have h3 := hfib _ _ (hS.tip (rev g))
      simp only [f', Sum.elim_inr, l] at h1 ⊢
      linear_combination h3 - h2 + h1 + (t (tip (rev g)) + f₀ (org (rev g))) * two

end Gersten.Brinkmann
