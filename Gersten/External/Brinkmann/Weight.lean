module

public import Gersten.External.Brinkmann.Stratum
public import Mathlib.Algebra.Order.Monoid.Defs

/-!
# Weights on the edges of a tree

Labels on the edges of a tree extend to pairs of points: add the labels along the segment.
-/

@[expose] public section

namespace Gersten.Brinkmann

variable {V M : Type*} [AddCommMonoid M] {d : V → V → ℕ}

/-- `W` adds up along segments. -/
def IsAdditive (d : V → V → ℕ) (W : V → V → M) : Prop :=
  ∀ a x b, Btw d a x b → W a x + W x b = W a b

namespace IsTreeDist

variable (hd : IsTreeDist d)

include hd

/-- Labels on the edges have an additive extension. -/
theorem exists_isAdditive (ω : V → V → M) (hω : ∀ x y, ω x y = ω y x) :
    ∃ W : V → V → M, IsAdditive d W ∧ (∀ x, W x x = 0) ∧ (∀ x y, W x y = W y x) ∧
      ∀ x y, d x y = 1 → W x y = ω x y := by
  have h (a b : V) : ∃ p, a ≠ b → d a p = 1 ∧ Btw d a p b := by
    by_cases hab : a = b
    · exact ⟨a, fun h ↦ absurd hab h⟩
    · obtain ⟨p, hp⟩ := hd.exists_step a b hab
      exact ⟨p, fun _ ↦ hp⟩
  choose p hp using h
  let E : ℕ → V → V → M := Nat.rec (fun _ _ ↦ 0) fun _ E a b ↦ ω a (p a b) + E (p a b) b
  set W : V → V → M := fun a b ↦ E (d a b) a b with hW
  have h0 (x : V) : W x x = 0 := by simp only [hW, hd.self]; rfl
  have hstep {a b : V} (hab : a ≠ b) : W a b = ω a (p a b) + W (p a b) b := by
    obtain ⟨h1, h2⟩ := hp a b hab
    have h3 : d a b = d (p a b) b + 1 := by unfold Btw at h2; omega
    simp only [hW, h3]; rfl
  have hadd : IsAdditive d W := by
    intro a x b hx
    induction hn : d a x generalizing a with
    | zero => rw [(hd.eq_zero_iff a x).mp hn, h0, zero_add]
    | succ n ih =>
      have hax : a ≠ x := fun h ↦ by rw [h, hd.self] at hn; omega
      have hab : a ≠ b := fun h ↦ by
        have := hd.eq_zero_iff a x
        subst h
        have := hd.comm a x
        unfold Btw at hx; rw [hd.self] at hx; omega
      obtain ⟨h1, h2⟩ := hp a x hax
      obtain ⟨h3, h4⟩ := hp a b hab
      obtain ⟨h5, h6⟩ := hd.trans_left hx h2
      have h7 : p a b = p a x := hd.eq_of_dist_eq h4 h6 (h3.trans h1.symm)
      rw [hstep hax, hstep hab, h7, add_assoc, ih _ h5 (by unfold Btw at h2; omega)]
  have hedge {x y : V} (hxy : d x y = 1) : W x y = ω x y := by
    have hne : x ≠ y := fun h ↦ by rw [h, hd.self] at hxy; omega
    obtain ⟨h1, h2⟩ := hp x y hne
    have h3 : p x y = y := (hd.eq_zero_iff _ _).mp (by unfold Btw at h2; omega)
    rw [hstep hne, h3, h0, add_zero]
  refine ⟨W, hadd, h0, fun a b ↦ ?_, fun x y ↦ hedge⟩
  induction hn : d a b generalizing a with
  | zero => rw [(hd.eq_zero_iff a b).mp hn]
  | succ n ih =>
    obtain ⟨x, h1, h2⟩ := hd.exists_step a b fun h ↦ by rw [h, hd.self] at hn; omega
    rw [← hadd _ _ _ h2, ← hadd _ _ _ (hd.symm h2), ih x (by unfold Btw at h2; omega), hedge h1,
      hedge ((hd.comm x a).trans h1), hω a x, add_comm]

/-- An additive function is the largest function with the triangle inequality and given values on
the edges. -/
lemma le_of_isAdditive [PartialOrder M] [IsOrderedAddMonoid M] {W : V → V → M}
    (hW : IsAdditive d W) (h0 : ∀ x, W x x = 0) {f : V → V → M} (hf : ∀ x, f x x = 0)
    (ht : ∀ x y z, f x z ≤ f x y + f y z) (hle : ∀ x y, d x y = 1 → f x y ≤ W x y) (a b : V) :
    f a b ≤ W a b := by
  induction hn : d a b generalizing a with
  | zero => rw [(hd.eq_zero_iff a b).mp hn, hf, h0]
  | succ n ih =>
    obtain ⟨x, h1, h2⟩ := hd.exists_step a b fun h ↦ by rw [h, hd.self] at hn; omega
    rw [← hW _ _ _ h2]
    exact (ht a x b).trans (add_le_add (hle _ _ h1) (ih x (by unfold Btw at h2; omega)))

lemma eq_of_isAdditive {W W' : V → V → M} (hW : IsAdditive d W) (h0 : ∀ x, W x x = 0)
    (hW' : IsAdditive d W') (h0' : ∀ x, W' x x = 0) (h : ∀ x y, d x y = 1 → W x y = W' x y)
    (a b : V) : W a b = W' a b := by
  induction hn : d a b generalizing a with
  | zero => rw [(hd.eq_zero_iff a b).mp hn, h0, h0']
  | succ n ih =>
    obtain ⟨x, h1, h2⟩ := hd.exists_step a b fun h ↦ by rw [h, hd.self] at hn; omega
    rw [← hW _ _ _ h2, ← hW' _ _ _ h2, h _ _ h1, ih x (by unfold Btw at h2; omega)]

end IsTreeDist

/-- An invariant symmetric set of edges has an edge count. -/
lemma exists_isEdgeCount {F : Type*} [Group F] [MulAction F V] (hd : IsTreeDist d)
    (hF : IsTreeAction F d) (E : V → V → Prop) (hE : ∀ x y, E x y → E y x)
    (hs : ∀ (γ : F) x y, E x y → E (γ • x) (γ • y)) :
    ∃ e, IsEdgeCount F d e ∧ ∀ x y, d x y = 1 → (E x y → e x y = 1) ∧ (¬E x y → e x y = 0) := by
  classical
  obtain ⟨e, h1, h0, h2, h3⟩ := hd.exists_isAdditive (fun x y ↦ if E x y then 1 else 0)
    fun x y ↦ by rw [show E x y ↔ E y x from ⟨hE x y, hE y x⟩]
  refine ⟨e, ⟨h2, fun γ ↦ ?_, fun x y hxy ↦ ?_, h1⟩, fun x y hxy ↦ ?_⟩
  · refine hd.eq_of_isAdditive (W := fun x y ↦ e (γ • x) (γ • y)) (fun a x b hx ↦ h1 _ _ _ ?_)
      (fun x ↦ h0 _) h1 h0 fun x y hxy ↦ ?_
    · simpa only [Btw, hF.dist_smul] using hx
    · have : E (γ • x) (γ • y) ↔ E x y :=
        ⟨fun h ↦ by simpa using hs γ⁻¹ _ _ h, hs γ x y⟩
      simp only [h3 x y hxy, h3 _ _ ((hF.dist_smul γ x y).trans hxy), this]
  · rw [h3 x y hxy]; split_ifs <;> omega
  · rw [h3 x y hxy]; exact ⟨fun h ↦ ite_eq_left h, fun h ↦ ite_eq_right h⟩

end Gersten.Brinkmann
