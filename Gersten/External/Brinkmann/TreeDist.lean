module

public import Mathlib.Order.Lattice.Nat
public import Mathlib.Tactic.Linarith

/-!
# Tree metrics

The vertices of a tree with their distance, described by betweenness.
-/

@[expose] public section

namespace Gersten.Brinkmann

variable {V : Type*}

/-- `x` lies on the segment from `a` to `b`. -/
def Btw (d : V → V → ℕ) (a x b : V) : Prop := d a x + d x b = d a b

/-- `d` is the distance between the vertices of a tree. -/
structure IsTreeDist (d : V → V → ℕ) : Prop where
  eq_zero_iff x y : d x y = 0 ↔ x = y
  comm x y : d x y = d y x
  triangle x y z : d x z ≤ d x y + d y z
  exists_median a b c : ∃ m, Btw d a m b ∧ Btw d b m c ∧ Btw d a m c
  btw_or a b c x : Btw d a x b → Btw d a x c ∨ Btw d c x b
  exists_step a b : a ≠ b → ∃ x, d a x = 1 ∧ Btw d a x b

namespace IsTreeDist

variable {d : V → V → ℕ} (hd : IsTreeDist d) {a b c e m m' p q x y z : V}

include hd

lemma self (x : V) : d x x = 0 := (hd.eq_zero_iff x x).mpr rfl

lemma left (a b : V) : Btw d a a b := by simp [Btw, hd.self]

lemma right (a b : V) : Btw d a b b := by simp [Btw, hd.self]

lemma symm (h : Btw d a x b) : Btw d b x a := by
  have := hd.comm a x; have := hd.comm x b; have := hd.comm a b
  unfold Btw at *; omega

/-- `a, x, y, b` in this order. -/
lemma trans_right (h : Btw d a x b) (h' : Btw d x y b) : Btw d a x y ∧ Btw d a y b := by
  have := hd.triangle a x y; have := hd.triangle a y b
  unfold Btw at *; omega

lemma trans_left (h : Btw d a y b) (h' : Btw d a x y) : Btw d x y b ∧ Btw d a x b := by
  have := hd.triangle x y b; have := hd.triangle a x b
  unfold Btw at *; omega

lemma btw_of_le (hx : Btw d a x b) (hy : Btw d a y b) (h : d a x ≤ d a y) : Btw d a x y := by
  rcases hd.btw_or a b y x hx with h' | h'
  · exact h'
  · have := hd.comm x y; have := hd.triangle a x y; have := hd.comm y b
    unfold Btw at *; omega

lemma eq_of_dist_eq (hx : Btw d a x b) (hy : Btw d a y b) (h : d a x = d a y) : x = y := by
  have := hd.btw_of_le hx hy h.le
  exact (hd.eq_zero_iff _ _).mp (by unfold Btw at this; omega)

/-- A path that does not turn back at `b` and at `c` is a segment. -/
lemma concat (h : Btw d a b c) (h' : Btw d b c e) (hbc : b ≠ c) : Btw d a c e ∧ Btw d a b e := by
  have h0 : d b c ≠ 0 := fun h ↦ hbc ((hd.eq_zero_iff _ _).mp h)
  rcases hd.btw_or b e a c h' with h1 | h1
  · have := hd.comm a c; have := hd.comm a b
    unfold Btw at *; omega
  · exact ⟨h1, (hd.trans_left h1 h).2⟩

lemma median_unique (h1 : Btw d a m b) (h2 : Btw d b m c) (h3 : Btw d a m c)
    (h1' : Btw d a m' b) (h2' : Btw d b m' c) (h3' : Btw d a m' c) : m = m' := by
  refine hd.eq_of_dist_eq h1 h1' ?_
  have := hd.comm b m; have := hd.comm b m'
  unfold Btw at *; omega

/-- A segment contains a point at any smaller distance from its start. -/
lemma exists_dist_eq (n : ℕ) (hn : n ≤ d a b) : ∃ x, Btw d a x b ∧ d a x = n := by
  induction n with
  | zero => exact ⟨a, hd.left a b, hd.self a⟩
  | succ n ih =>
    obtain ⟨x, hx, hn'⟩ := ih (by omega)
    obtain ⟨y, hy, hxy⟩ := hd.exists_step x b fun h ↦ by subst h; omega
    have := hd.trans_right hx hxy
    refine ⟨y, this.2, ?_⟩
    have := this.1
    unfold Btw at this; omega

/-- A point of a segment far from its ends lies on any segment that passes near the ends. -/
lemma btw_of_near {C : ℕ} (hx : Btw d x z y) (ha : Btw d p a q) (hb : Btw d p b q)
    (hax : d x a ≤ C) (hby : d y b ≤ C) (h1 : C < d x z) (h2 : C < d z y) : Btw d p z q := by
  rcases hd.btw_or x y a z hx with h | h
  · unfold Btw at h; omega
  rcases hd.btw_or a y b z h with h | h
  · rcases le_total (d p a) (d p b) with hab | hab
    · exact (hd.trans_right (a := p) ha ((hd.trans_left hb (hd.btw_of_le ha hb hab)).1 |> fun h' ↦
        (hd.trans_left h' h).2)).2
    · have h' := hd.symm h
      exact (hd.trans_right (a := p) hb ((hd.trans_left ha (hd.btw_of_le hb ha hab)).1 |> fun h'' ↦
        (hd.trans_left h'' h').2)).2
  · have := hd.comm b z; have := hd.comm b y; have := hd.comm z y
    unfold Btw at h; omega

/-- The order of two points of the segment from `p` to `q`, seen from a third point. -/
lemma btw_of_btw_btw (h1 : Btw d p y a) (h2 : Btw d a x q) (h3 : Btw d p y q)
    (h4 : Btw d p x q) : Btw d p y x := by
  rcases hd.btw_or p a x y h1 with h | h
  · exact h
  · have h5 := (hd.trans_left h2 (hd.symm h)).1
    have := hd.comm x y
    unfold Btw at *; omega

/-- A map of trees covers the segment between two images by the images of steps. -/
lemma exists_step_of_btw {W : Type*} {e : W → W → ℕ} (he : IsTreeDist e) (h : V → W) {z : W}
    (hab : a ≠ b) (hz : Btw e (h a) z (h b)) :
    ∃ u v, d u v = 1 ∧ Btw d a u b ∧ Btw d u v b ∧ Btw e (h u) z (h v) := by
  induction hn : d a b using Nat.strong_induction_on generalizing a with
  | _ n ih =>
  obtain ⟨x, h1, hx⟩ := hd.exists_step a b hab
  rcases he.btw_or _ _ (h x) z hz with h' | h'
  · exact ⟨a, x, h1, hd.left a b, hx, h'⟩
  by_cases hxb : x = b
  · subst hxb
    exact ⟨a, x, h1, hd.left _ _, hx, hz⟩
  obtain ⟨u, v, huv, hu, hv, hz'⟩ := ih (d x b) (by unfold Btw at hx; omega) hxb h' rfl
  exact ⟨u, v, huv, (hd.trans_right hx hu).2, hv, hz'⟩

/-- A step-bounded map is Lipschitz. -/
lemma le_mul_of_step {W : Type*} {e : W → W → ℕ} (h0 : ∀ x, e x x = 0)
    (ht : ∀ x y z, e x z ≤ e x y + e y z) (h : V → W) {K : ℕ}
    (hK : ∀ u v, d u v = 1 → e (h u) (h v) ≤ K) (a b : V) : e (h a) (h b) ≤ K * d a b := by
  induction hn : d a b generalizing a with
  | zero => rw [(hd.eq_zero_iff a b).mp hn, h0]; simp
  | succ n ih =>
    obtain ⟨x, h1, hx⟩ := hd.exists_step a b fun h ↦ by simp [h, hd.self] at hn
    have := ih x (by unfold Btw at hx; omega)
    have := hK a x h1
    have := ht (h a) (h x) (h b)
    rw [mul_add, mul_one]; omega

/-- Bounded cancellation: a Lipschitz map with a Lipschitz coarse inverse maps segments near
segments. -/
lemma exists_btw_near {h g : V → V} {K κ : ℕ} (hh : ∀ x y, d (h x) (h y) ≤ K * d x y)
    (hg : ∀ x y, d (g x) (g y) ≤ K * d x y) (hgh : ∀ x, d x (g (h x)) ≤ κ)
    (hb : Btw d a b c) :
    ∃ z, Btw d (h a) z (h c) ∧ d (h b) z ≤ K * (K * (2 * K) + 2 * κ) + K := by
  obtain ⟨z, h1, h2, h3⟩ := hd.exists_median (h a) (h b) (h c)
  refine ⟨z, h3, ?_⟩
  by_cases hab : a = b
  · subst hab
    have h4 := hd.self (h a)
    have : d (h a) z = 0 := by unfold Btw at h1; omega
    omega
  by_cases hbc : b = c
  · subst hbc
    have h4 := hd.self (h b)
    have : d (h b) z = 0 := by unfold Btw at h2; omega
    omega
  obtain ⟨u, v, huv, hu, hv, huz⟩ := hd.exists_step_of_btw hd h hab h1
  obtain ⟨u', v', huv', hu', hv', huz'⟩ := hd.exists_step_of_btw hd h hbc h2
  have h5 := hh u v; have h6 := hh u' v'
  rw [huv, mul_one] at h5
  rw [huv', mul_one] at h6
  have h7 : d (h u) (h u') ≤ 2 * K := by
    have := hd.triangle (h u) z (h u'); have := hd.comm (h u') z
    unfold Btw at huz huz'; omega
  have h8 : d u u' ≤ K * (2 * K) + 2 * κ := by
    have := hd.triangle u (g (h u)) u'; have := hd.triangle (g (h u)) (g (h u')) u'
    have := hd.comm u' (g (h u')); have := hgh u; have := hgh u'
    have := (hg (h u) (h u')).trans (Nat.mul_le_mul_left K h7)
    omega
  have h9 : d b u ≤ d u u' := by
    have h10 := (hd.trans_left hb hu).1
    have h11 := (hd.trans_left h10 (hd.left u b))
    have h12 := (hd.trans_right h10 hu').1
    have := hd.comm b u
    unfold Btw at h12; omega
  have h13 := (hh b u).trans (Nat.mul_le_mul_left K (h9.trans h8))
  have := hd.triangle (h b) (h u) z
  unfold Btw at huz; omega

end IsTreeDist

end Gersten.Brinkmann
