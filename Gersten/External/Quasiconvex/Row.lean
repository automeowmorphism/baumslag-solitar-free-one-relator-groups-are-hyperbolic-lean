module

public import Gersten.Tree.Near
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Int.Init
import Mathlib.Order.Interval.Finset.SuccPred
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Rows

A row is a sequence of vertices of the tree of a free group that moves monotonically along a line
with bounded jumps.
-/

@[expose] public section

namespace Gersten

variable {ι : Type*} [DecidableEq ι]

/-- `x` moves monotonically along a geodesic with jumps of length at most `C`. -/
structure IsRow (C : ℕ) (x : ℤ → FreeGroup ι) : Prop where
  add {a b c : ℤ} (hab : a ≤ b) (hbc : b ≤ c) : len (x a) (x b) + len (x b) (x c) = len (x a) (x c)
  jump (a : ℤ) : len (x a) (x (a + 1)) ≤ C

namespace IsRow

variable {C R : ℕ} {x y : ℤ → FreeGroup ι} {a b a' b' : ℤ}

lemma smul (hx : IsRow C x) (h : FreeGroup ι) : IsRow C fun k ↦ h * x k :=
  ⟨fun hab hbc ↦ by simpa using hx.add hab hbc, fun a ↦ by simpa using hx.jump a⟩

/-- A row takes almost every value of the distance to its first point. -/
lemma exists_le_len (hx : IsRow C x) (hab : a ≤ b) {r : ℕ} (h : r ≤ len (x a) (x b)) :
    ∃ k, a ≤ k ∧ k ≤ b ∧ r ≤ len (x a) (x k) ∧ len (x a) (x k) ≤ r + C := by
  induction b, hab using Int.leInduction with
  | base => exact ⟨a, le_rfl, le_rfl, h, by simp⟩
  | succ b hab ih =>
    obtain h' | h' := le_or_gt r (len (x a) (x b))
    · obtain ⟨k, h₁, h₂, h₃⟩ := ih h'
      exact ⟨k, h₁, by omega, h₃⟩
    · have := hx.add hab (by omega : b ≤ b + 1)
      have := hx.jump b
      exact ⟨b + 1, by omega, le_rfl, h, by omega⟩

/-- A row passes near the vertices between two of its points. -/
lemma exists_len_le (hx : IsRow C x) {v : FreeGroup ι}
    (h : len (x a) v + len v (x b) = len (x a) (x b)) : ∃ k, len v (x k) ≤ C := by
  wlog hab : a ≤ b generalizing a b
  · exact this (a := b) (b := a) (by
      have := len_comm (x b) v
      have := len_comm v (x a)
      have := len_comm (x b) (x a)
      omega) (by omega)
  obtain ⟨n, rfl⟩ := Int.le.dest hab
  obtain ⟨i, -, hi⟩ := Flow.exists_len_le_of_coarse_path (x := fun i : ℕ ↦ x (a + i)) (R := C)
    (n := n) (v := v) (fun i _ ↦ by simpa [add_assoc] using hx.jump (a + i))
    (by simpa [Flow.mem_hull_ofVertex] using h)
  exact ⟨_, hi⟩

/-- If the ends of a segment of `x` are `R`-close to points of `y`, then the points of the segment
that are far from its ends are `C`-close to points of `y`. -/
lemma exists_near (hx : IsRow C x) (hy : IsRow C y) (ha : len (x a) (y a') ≤ R)
    (hb : len (x b) (y b') ≤ R) {k : ℤ} (hak : a ≤ k) (hkb : k ≤ b) (h₁ : R < len (x a) (x k))
    (h₂ : R < len (x k) (x b)) : ∃ k', len (x k) (y k') ≤ C := by
  refine hy.exists_len_le (a := a') (b := b') (Flow.mem_hull_ofVertex.mp ?_)
  refine Flow.mem_hull_of_near (p := (Flow.ofVertex (y a'), Flow.ofVertex (y b'))) (D := R)
    ⟨_, ?_, ha⟩ ⟨_, ?_, hb⟩ (Flow.mem_hull_ofVertex.mpr (hx.add hak hkb)) h₁
    (by rwa [len_comm])
  all_goals simp [Flow.mem_hull_ofVertex]

/-- If two rows are `R`-close at both ends of a long segment, then an almost equally long segment
consists of points that are `C`-close to the other row. -/
lemma trim (hx : IsRow C x) (hy : IsRow C y) (ha : len (x a) (y a') ≤ R)
    (hb : len (x b) (y b') ≤ R) (hl : 2 * (R + 1 + C) < len (x a) (x b)) :
    ∃ c d, c ≤ d ∧ (∀ k, c ≤ k → k ≤ d → ∃ k', len (x k) (y k') ≤ C) ∧
      len (x a) (x b) ≤ len (x c) (x d) + 2 * (R + 1 + C) := by
  wlog hab : a ≤ b generalizing a b a' b'
  · rw [len_comm] at hl ⊢
    exact this hb ha hl (by omega)
  obtain ⟨c, hac, hcb, h₁, h₂⟩ := hx.exists_le_len hab (r := R + 1) (by omega)
  have h₃ := hx.add hac hcb
  obtain ⟨d, had, hdb, h₄, h₅⟩ :=
    hx.exists_le_len hab (r := len (x a) (x b) - (R + 1 + C)) (by omega)
  have h₆ := hx.add had hdb
  have hcd : c ≤ d := by
    by_contra! h
    have := hx.add had h.le
    omega
  have h₇ := hx.add hac hcd
  refine ⟨c, d, hcd, fun k hck hkd ↦ ?_, by omega⟩
  have h₈ := hx.add hac hck
  have h₉ := hx.add hkd hdb
  exact hx.exists_near hy ha hb (hac.trans hck) (hkd.trans hdb) (by omega) (by omega)

/-- If `ρ` is bounded by `B` on segments of length at most `D + C`, then it is at most linear with
slope `B / D`. -/
lemma mul_le (hx : IsRow C x) {ρ : ℤ → ℤ → ℕ} (hρ : ∀ a b, ρ a b = ρ b a)
    (hρ' : ∀ a b c, ρ a c ≤ ρ a b + ρ b c) {D B : ℕ} (hD : 0 < D)
    (h : ∀ a b, len (x a) (x b) ≤ D + C → ρ a b ≤ B) (a b : ℤ) :
    D * ρ a b ≤ B * (len (x a) (x b) + D) := by
  wlog hab : a ≤ b generalizing a b
  · rw [hρ, len_comm]
    exact this b a (by omega)
  induction hn : len (x a) (x b) using Nat.strong_induction_on generalizing a with | _ n ih => ?_
  obtain hl | hl := le_or_gt n (D + C)
  · calc D * ρ a b ≤ D * B := Nat.mul_le_mul_left _ (h a b (by omega))
      _ ≤ _ := by rw [mul_add, mul_comm D]; omega
  · obtain ⟨k, hak, hkb, h₁, h₂⟩ := hx.exists_le_len hab (r := D) (by omega)
    have h₃ := hx.add hak hkb
    have h₄ := ih _ (by omega) k hkb rfl
    calc D * ρ a b ≤ D * (ρ a k + ρ k b) := Nat.mul_le_mul_left _ (hρ' ..)
      _ ≤ D * B + B * (len (x k) (x b) + D) := by
        rw [mul_add]
        exact Nat.add_le_add (Nat.mul_le_mul_left _ (h a k h₂)) h₄
      _ = B * (D + (len (x k) (x b) + D)) := by ring
      _ ≤ _ := Nat.mul_le_mul_left _ (by omega)

/-- A long segment of a row has many points. -/
lemma len_le_card (hx : IsRow C x) (a b : ℤ) :
    len (x a) (x b) ≤ C * ((Finset.Icc a b).image x).card ∨ b < a := by
  obtain h | hab := lt_or_ge b a
  · exact .inr h
  refine .inl ?_
  have h : Finset.range (len (x a) (x b)) ⊆ ((Finset.Icc a b).image x).biUnion
      fun v ↦ Finset.Ico (len (x a) v) (len (x a) v + C) := by
    intro r hr
    rw [Finset.mem_range] at hr
    obtain ⟨k, h₁, h₂, h₃, h₄⟩ := hx.exists_le_len hab (r := r + 1) hr
    have hak : a < k := lt_of_le_of_ne h₁ fun h ↦ by simp [← h] at h₃
    clear h₄
    induction k, h₁ using Int.leInduction with
    | base => exact absurd hak (lt_irrefl _)
    | succ k hk ih =>
      obtain h | h := le_or_gt (r + 1) (len (x a) (x k))
      · exact ih (by omega) h (lt_of_le_of_ne hk fun h' ↦ by simp [← h'] at h)
      · refine Finset.mem_biUnion.mpr ⟨x k, Finset.mem_image_of_mem _ (by simp; omega), ?_⟩
        have := hx.add hk (by omega : k ≤ k + 1)
        have := hx.jump k
        simp only [Finset.mem_Ico]
        omega
  calc _ = (Finset.range (len (x a) (x b))).card := by simp
    _ ≤ _ := (Finset.card_le_card h).trans Finset.card_biUnion_le
    _ = _ := by simp [mul_comm]

end IsRow

end Gersten
