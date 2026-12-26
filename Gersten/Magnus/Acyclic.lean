module

public import TauCeti.Combinatorics.Graph.Serre.Path.Group
import Mathlib.Data.Set.Finite.Lemmas

/-!
# A criterion for a graph to be a forest

A graph is acyclic when the darts have a height, injective on geometric edges, such that no dart can
be replaced by a path of lower darts. This is Kruskal's algorithm.
-/

@[expose] public section

open TauCeti SerreGraph

namespace Gersten

variable {Δ : SerreGraph.{0, 0}}

/-- A path splits at the last dart with a given property. -/
lemma exists_last {R : Δ.E → Prop} {a b : Δ.V} (p : Δ.Path a b)
    (h : ∃ e ∈ Path.darts Δ p, R e) :
    ∃ e, R e ∧ ∃ (q : Δ.Path a (Δ.src e)) (r : Δ.Path (Δ.tgt e) b),
      p = (q.cons (Δ.dart e)).comp r ∧ ∀ f ∈ Path.darts Δ r, ¬R f := by
  induction p with
  | nil => simp at h
  | cons p f ih =>
    obtain ⟨f, rfl, rfl⟩ := f
    by_cases hf : R f
    · exact ⟨f, hf, p, .nil, by rw [dart_def]; rfl, by simp⟩
    · obtain ⟨e, he, q, r, rfl, hr⟩ := ih (by
        obtain ⟨e, he, he'⟩ := h
        rw [Path.darts_cons, List.mem_append, List.mem_singleton] at he
        exact ⟨e, he.resolve_right (by rintro rfl; exact hf he'), he'⟩)
      refine ⟨e, he, q, r.cons ⟨f, rfl, rfl⟩, rfl, fun g hg ↦ ?_⟩
      rw [Path.darts_cons, List.mem_append, List.mem_singleton] at hg
      rcases hg with hg | rfl
      exacts [hr g hg, hf]

lemma isAcyclic_of_height {O : Type*} [LinearOrder O] (κ : Δ.E → O)
    (hrev : ∀ e, κ (Δ.rev e) = κ e) (hκ : ∀ e f, κ e = κ f → f = e ∨ f = Δ.rev e)
    (h : ∀ e (p : Δ.Path (Δ.src e) (Δ.tgt e)), ∃ f ∈ Path.darts Δ p, κ e ≤ κ f) :
    Δ.IsAcyclic := by
  have h' (e) (p : Δ.Path (Δ.tgt e) (Δ.src e)) : ∃ f ∈ Path.darts Δ p, κ e ≤ κ f := by
    obtain ⟨f, hf, hf'⟩ := h e p.reverse
    obtain ⟨g, hg, rfl⟩ : ∃ g ∈ Path.darts Δ p, Δ.rev g = f := by simpa using hf
    exact ⟨g, hg, by rwa [hrev] at hf'⟩
  suffices ∀ (n : ℕ) {a b : Δ.V} (p : Δ.Path a b), a = b → Path.IsReduced Δ p → p.length = n →
      Path.darts Δ p = [] from (isAcyclic_iff Δ).mpr fun u p hp ↦
    Path.darts_injective Δ (by simpa using this _ p rfl hp rfl)
  intro n
  induction n using Nat.strong_induction_on with | ind n ih => ?_
  intro a b p hab hp hn
  subst hab
  by_contra hne
  obtain ⟨d, hd, hmax⟩ := Set.exists_max_image {e | e ∈ Path.darts Δ p} κ
    (List.finite_toSet _) (List.exists_mem_of_ne_nil _ hne)
  obtain ⟨e, he, q, r, rfl, hr⟩ := exists_last (R := fun f ↦ κ f = κ d) p ⟨d, hd, rfl⟩
  have hlt (f) (hf : f ∈ Path.darts Δ ((q.cons (Δ.dart e)).comp r)) (hfd : κ f ≠ κ d) :
      κ f < κ e := he ▸ lt_of_le_of_ne (hmax f hf) hfd
  by_cases hq : ∃ f ∈ Path.darts Δ q, κ f = κ d
  · obtain ⟨e', he', q', s, rfl, hs⟩ := exists_last (R := fun f ↦ κ f = κ d) q hq
    rcases hκ e' e (he'.trans he.symm) with rfl | rfl
    · obtain ⟨f, hf, hf'⟩ := h' _ s
      exact (hlt f (by simp [hf]) (hs f hf)).not_ge hf'
    · have hs' : Path.darts Δ s = [] := ih s.length (by simp [← hn]; omega) s
        (by simp) ((hp.of_comp_left.of_cons).of_comp_right) rfl
      rw [Path.isReduced_iff_isChain] at hp
      simp only [Path.darts_comp, Path.darts_cons, hs', dart_val, List.append_nil,
        List.append_assoc] at hp
      have := (List.isChain_append.mp hp).2.1
      simp at this
  · push Not at hq
    obtain ⟨f, hf, hf'⟩ := h' e (r.comp q)
    rw [Path.darts_comp, List.mem_append] at hf
    rcases hf with hf | hf
    · exact (hlt f (by simp [hf]) (hr f hf)).not_ge hf'
    · exact (hlt f (by simp [hf]) (hq f hf)).not_ge hf'

end Gersten
