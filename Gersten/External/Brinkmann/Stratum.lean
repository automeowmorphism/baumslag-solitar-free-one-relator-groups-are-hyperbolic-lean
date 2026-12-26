module

public import Gersten.External.Brinkmann.Growth
import Mathlib.Tactic.Ring

/-!
# The top stratum

A second length `e` counts some of the edges of a tree, the edges of the top stratum. A *fiber* is
a set of points at `e`-distance `0`. The map `h` sends fibers into fibers.
-/

@[expose] public section

namespace Gersten.Brinkmann

variable {F V : Type*} [Group F] [MulAction F V] {d e : V → V → ℕ} {α : MulAut F} {h : V → V}

/-- `e` counts the edges in an invariant set of edges of a tree. -/
structure IsEdgeCount (F : Type*) {V : Type*} [Group F] [MulAction F V] (d e : V → V → ℕ) :
    Prop where
  comm x y : e x y = e y x
  smul (γ : F) x y : e (γ • x) (γ • y) = e x y
  le_one x y : d x y = 1 → e x y ≤ 1
  add a x b : Btw d a x b → e a x + e x b = e a b

namespace IsEdgeCount

variable (he : IsEdgeCount F d e) (hd : IsTreeDist d) {a b c x y : V}

include he hd

lemma self (x : V) : e x x = 0 := by
  have := he.add x x x (hd.left x x); omega

lemma triangle (a b c : V) : e a c ≤ e a b + e b c := by
  obtain ⟨m, h1, h2, h3⟩ := hd.exists_median a b c
  have := he.add _ _ _ h1; have := he.add _ _ _ h2; have := he.add _ _ _ h3
  have := he.comm b m
  omega

lemma le_dist (a b : V) : e a b ≤ d a b := by
  simpa using hd.le_mul_of_step (he.self hd) (he.triangle hd) id (K := 1) (he.le_one) a b

omit hd in
lemma mono (h1 : Btw d a x b) (h2 : Btw d x y b) : e x y ≤ e a b := by
  have := he.add _ _ _ h1; have := he.add _ _ _ h2; omega

lemma map_eq_zero (h1 : ∀ x y, d x y = 1 → e x y = 0 → e (h x) (h y) = 0) (a b : V)
    (hab : e a b = 0) : e (h a) (h b) = 0 := by
  induction hn : d a b generalizing a with
  | zero => rw [(hd.eq_zero_iff a b).mp hn, he.self hd]
  | succ n ih =>
    obtain ⟨x, hax, hx⟩ := hd.exists_step a b fun h ↦ by subst h; rw [hd.self] at hn; omega
    have h2 := he.add _ _ _ hx
    have h3 := ih x (by omega) (by unfold Btw at hx; omega)
    have h4 := h1 a x hax (by omega)
    have := he.triangle hd (h a) (h x) (h b)
    omega

/-- A long segment with few top edges contains a long segment without top edges. -/
lemma exists_fiber_part (W n : ℕ) (hab : e a b ≤ n) (hlen : (n + 1) * (W + 1) ≤ d a b) :
    ∃ x y, Btw d a x b ∧ Btw d x y b ∧ e x y = 0 ∧ W ≤ d x y := by
  induction n generalizing a with
  | zero => exact ⟨a, b, hd.left _ _, hd.right _ _, by omega, by omega⟩
  | succ n ih =>
    have h0 : (n + 1 + 1) * (W + 1) = (n + 1) * (W + 1) + W + 1 := by ring
    obtain ⟨z, hz, hz'⟩ := hd.exists_dist_eq (a := a) (b := b) W (by omega)
    by_cases h1 : e a z = 0
    · exact ⟨a, z, hd.left _ _, hz, h1, hz'.ge⟩
    · have h2 := he.add _ _ _ hz
      obtain ⟨x, y, hx, hy, h3⟩ := ih (a := z) (by omega) (by unfold Btw at hz; omega)
      exact ⟨x, y, (hd.trans_right hz hx).2, hy, h3⟩

end IsEdgeCount

/-- Points of a segment at distance `C + 1` from its ends. -/
lemma IsTreeDist.exists_inner (hd : IsTreeDist d) {C : ℕ} {a b : V} (hab : 2 * C + 2 ≤ d a b) :
    ∃ x y, Inner d C a b x y ∧ d a x = C + 1 ∧ d y b = C + 1 := by
  obtain ⟨x, hx, hx'⟩ := hd.exists_dist_eq (a := a) (b := b) (C + 1) (by omega)
  obtain ⟨y, hy, hy'⟩ := hd.exists_dist_eq (a := x) (b := b) (d x b - (C + 1)) (by omega)
  have h1 : d y b = C + 1 := by unfold Btw at hx hy; omega
  exact ⟨x, y, ⟨hx, hy, by omega, by omega⟩, hx', h1⟩

/-- Long segments in a fiber grow by the factor `6` under `φ` or under `ψ`. -/
def FiberGrows (d e : V → V → ℕ) (φ ψ : V → V) (W : ℕ) : Prop :=
  ∀ x y, e x y = 0 → W ≤ d x y → 6 * d x y ≤ max (d (φ x) (φ y)) (d (ψ x) (ψ y))

/-- A long segment in a fiber that grows under `φ`. -/
def FiberPiece (d e : V → V → ℕ) (φ : V → V) (W : ℕ) (t : ℕ) (x y : V) : Prop :=
  e x y = 0 ∧ W * 2 ^ t ≤ d x y ∧ 6 * d x y ≤ d (φ x) (φ y)

/-- The image of a fiber under `φ` is close to a fiber. -/
def NearFiber (d e : V → V → ℕ) (φ : V → V) (D : ℕ) : Prop :=
  ∀ x y, e x y = 0 → ∃ p q, e p q = 0 ∧ d (φ x) p ≤ D ∧ d (φ y) q ≤ D

lemma grows_fiberPiece (he : IsEdgeCount F d e) (hd : IsTreeDist d) {φ ψ : V → V} {C D W K κ : ℕ}
    (hφ : NearFiber d e φ D) (hDC : D ≤ C) (hψ : ∀ x y, d (ψ x) (ψ y) ≤ K * d x y)
    (hψφ : ∀ x, d x (ψ (φ x)) ≤ κ) (hW : FiberGrows d e φ ψ W)
    (hWC : 2 * C + 2 + 2 * κ + 2 * (K * (C + 1)) + 1 ≤ W) :
    Grows d φ C (FiberPiece d e φ W) where
  exists_inner t x y h := by
    obtain ⟨h1, h2, h3⟩ := h
    have ht : W ≤ W * 2 ^ t := Nat.le_mul_of_pos_right _ (by positivity)
    obtain ⟨x', y', hin, hx, hy⟩ := hd.exists_inner (C := C) (a := φ x) (b := φ y) (by omega)
    obtain ⟨hb1, hb2, -⟩ := id hin
    have h4 : d x' y' + (2 * C + 2) = d (φ x) (φ y) := by unfold Btw at hb1 hb2; omega
    have h5 : e x' y' = 0 := by
      obtain ⟨p, q, hpq, hp, hq⟩ := hφ x y h1
      have h6 := he.add _ _ _ (hd.btw_of_near hb1 (hd.left p q) (hd.right p q) hp hq (by omega)
        (by unfold Btw at hb2; omega))
      have h7 := he.add _ _ _ (hd.btw_of_near (hd.trans_right hb1 hb2).2 (hd.left p q)
        (hd.right p q) hp hq (by have := hd.trans_right hb1 hb2; unfold Btw at this; omega)
        (by omega))
      have := he.triangle hd x' p y'
      have := he.comm p x'
      omega
    refine ⟨x', y', hin, h5, ?_, ?_⟩
    · rw [pow_succ, ← mul_assoc]; omega
    · refine (le_max_iff.mp (hW x' y' h5 (by omega))).resolve_right fun h6 ↦ ?_
      -- The image under `ψ` is close to the segment from `x` to `y`.
      have h7 := hψ x' (φ x)
      have h8 := hψ (φ y) y'
      rw [hd.comm x', hx] at h7
      rw [hd.comm (φ y), hy] at h8
      have := hd.triangle (ψ x') (ψ (φ x)) (ψ y')
      have := hd.triangle (ψ (φ x)) x (ψ y')
      have := hd.triangle x y (ψ y')
      have := hd.triangle y (ψ (φ y)) (ψ y')
      have := hψφ x; have := hψφ y
      have := hd.comm (ψ (φ x)) x
      omega
  pow_le t x y h := (Nat.le_mul_of_pos_left _ (by omega)).trans h.2.1

/-- The images of the edges of the segment from `a` to `b` under `h`, `h²`, … do not cancel top
edges. -/
def TopGood (d e : V → V → ℕ) (h : V → V) (a b : V) : Prop :=
  ∀ n x y, Btw d a x b → Btw d x y b →
    e (h^[n] a) (h^[n] x) + e (h^[n] x) (h^[n] y) + e (h^[n] y) (h^[n] b) = e (h^[n] a) (h^[n] b)

section TopGood

variable (he : IsEdgeCount F d e) (hd : IsTreeDist d)

include he hd

lemma isGood_topGood : IsGood d (TopGood d e h) where
  of_le a b hab n x y hx hy := by
    have h1 : a = x ∨ x = b := by
      rw [← hd.eq_zero_iff, ← hd.eq_zero_iff x b]; unfold Btw at hx; omega
    have h2 : x = y ∨ y = b := by
      rw [← hd.eq_zero_iff, ← hd.eq_zero_iff y b]; unfold Btw at hx hy; omega
    rcases h1 with rfl | rfl <;> rcases h2 with rfl | rfl <;> simp [he.self hd]
  sub a b x y hab hx hy n x' y' hx' hy' := by
    obtain ⟨h1, h2⟩ := hd.trans_left hy hx'
    obtain ⟨h3, h4⟩ := hd.trans_left hy (hd.trans_right hx' hy').2
    have h5 := hab n x y hx hy
    have h6 := hab n x' y (hd.trans_right hx h2).2 h1
    have h7 := hab n y' y (hd.trans_right hx h4).2 h3
    have h8 := hab n x' y' (hd.trans_right hx h2).2 (hd.trans_left h1 hy').2
    have h9 := hab n x x' hx h2
    have h10 := hab n x' b (hd.trans_right hx h2).2 (hd.right _ _)
    have h11 := hab n y' b (hd.trans_right hx h4).2 (hd.right _ _)
    have := he.self hd (h^[n] b)
    have := he.triangle hd (h^[n] a) (h^[n] x) (h^[n] x')
    have := he.triangle hd (h^[n] x) (h^[n] x') (h^[n] y)
    have := he.triangle hd (h^[n] x') (h^[n] y') (h^[n] y)
    omega

/-- Good segments go to good segments if edges do. -/
lemma TopGood.map (hh : ∀ u v, d u v = 1 → TopGood d e h (h u) (h v)) {a b : V}
    (hab : TopGood d e h a b) : TopGood d e h (h a) (h b) := by
  -- A point of the image segment does not cancel.
  have key (a b : V) (hab : TopGood d e h a b) (n : ℕ) (z : V) (hz : Btw d (h a) z (h b)) :
      e (h^[n] (h a)) (h^[n] z) + e (h^[n] z) (h^[n] (h b)) = e (h^[n] (h a)) (h^[n] (h b)) := by
    by_cases hne : a = b
    · subst hne
      have : z = h a := ((hd.eq_zero_iff _ _).mp (by
        unfold Btw at hz; rw [hd.self] at hz; rw [hd.comm]; omega))
      subst this
      simp [he.self hd]
    obtain ⟨u, v, huv, hu, hv, hz'⟩ := hd.exists_step_of_btw hd h hne hz
    have h1 := hab (n + 1) u v hu hv
    have h2 := hh u v huv n z (h v) hz' (hd.right _ _)
    simp only [Function.iterate_succ_apply] at h1
    have := he.self hd (h^[n] (h v))
    have := he.triangle hd (h^[n] (h a)) (h^[n] (h u)) (h^[n] z)
    have := he.triangle hd (h^[n] z) (h^[n] (h v)) (h^[n] (h b))
    have := he.triangle hd (h^[n] (h a)) (h^[n] z) (h^[n] (h b))
    omega
  intro n x y hx hy
  by_cases hne : a = b
  · subst hne
    have h1 : h a = x := (hd.eq_zero_iff _ _).mp (by unfold Btw at hx; rw [hd.self] at hx; omega)
    subst h1
    have h1 : h a = y := (hd.eq_zero_iff _ _).mp (by unfold Btw at hy; rw [hd.self] at hy; omega)
    simp [← h1, he.self hd]
  obtain ⟨u, v, huv, hu, hv, hz⟩ := hd.exists_step_of_btw hd h hne hx
  have h1 := hab (n + 1) u v hu hv
  simp only [Function.iterate_succ_apply] at h1
  have := he.triangle hd (h^[n] (h a)) (h^[n] (h u)) (h^[n] x)
  have := he.triangle hd (h^[n] (h a)) (h^[n] x) (h^[n] (h b))
  have := he.triangle hd (h^[n] x) (h^[n] y) (h^[n] (h b))
  rcases hd.btw_or x (h b) (h v) y hy with h2 | h2
  · have h3 := hh u v huv n x y hz h2
    have := he.triangle hd (h^[n] y) (h^[n] (h v)) (h^[n] (h b))
    omega
  · have h3 := key v b ((isGood_topGood he hd).sub _ _ _ _ hab (hd.trans_right hu hv).2
      (hd.right _ _)) n y h2
    have h4 := hh u v huv n x (h v) hz (hd.right _ _)
    have := he.self hd (h^[n] (h v))
    have := he.triangle hd (h^[n] x) (h^[n] (h v)) (h^[n] y)
    omega

/-- Images of good segments get many top edges. -/
lemma TopGood.mul_le {n B : ℕ} (hB : ∀ u v, d u v = 1 → e u v ≠ 0 → B ≤ e (h^[n] u) (h^[n] v))
    {a b : V} (hab : TopGood d e h a b) : B * e a b ≤ e (h^[n] a) (h^[n] b) := by
  induction hn : d a b generalizing a with
  | zero => rw [(hd.eq_zero_iff a b).mp hn, he.self hd]; simp
  | succ k ih =>
    obtain ⟨x, hax, hx⟩ := hd.exists_step a b fun h ↦ by subst h; rw [hd.self] at hn; omega
    have h1 := ih ((isGood_topGood he hd).sub _ _ _ _ hab hx (hd.right _ _))
      (by unfold Btw at hx; omega)
    have h2 := hab n x b hx (hd.right _ _)
    rw [he.self hd] at h2
    have h3 : B * e a x ≤ e (h^[n] a) (h^[n] x) := by
      rcases Nat.eq_zero_or_pos (e a x) with h | h
      · simp [h]
      · rw [show e a x = 1 from le_antisymm (he.le_one _ _ hax) h, mul_one]
        exact hB a x hax h.ne'
    rw [← he.add _ _ _ hx, mul_add]
    omega

end TopGood

/-- A long good segment with many top edges. -/
def TopPiece (d e : V → V → ℕ) (h : V → V) (W t : ℕ) (x y : V) : Prop :=
  TopGood d e h x y ∧ W * 2 ^ t ≤ e x y

lemma grows_topPiece (he : IsEdgeCount F d e) (hd : IsTreeDist d) {m C W : ℕ}
    (hh : ∀ u v, d u v = 1 → TopGood d e h (h u) (h v))
    (h4 : ∀ u v, d u v = 1 → e u v ≠ 0 → 4 ≤ e (h^[m] u) (h^[m] v)) (hW : C + 1 ≤ W) :
    Grows d h^[m] C (TopPiece d e h W) where
  exists_inner t x y hxy := by
    obtain ⟨h1, h2⟩ := hxy
    have ht : W ≤ W * 2 ^ t := Nat.le_mul_of_pos_right _ (by positivity)
    have h3 := TopGood.mul_le he hd h4 h1
    have h5 := he.le_dist hd (h^[m] x) (h^[m] y)
    obtain ⟨x', y', hin, hx, hy⟩ := hd.exists_inner (C := C) (a := h^[m] x) (b := h^[m] y)
      (by omega)
    have h6 (m : ℕ) : TopGood d e h (h^[m] x) (h^[m] y) := by
      induction m with
      | zero => exact h1
      | succ m ih =>
        rw [Function.iterate_succ_apply', Function.iterate_succ_apply']
        exact TopGood.map he hd hh ih
    refine ⟨x', y', hin, (isGood_topGood he hd).sub _ _ _ _ (h6 m) hin.1 hin.2.1, ?_⟩
    have := he.add _ _ _ hin.1
    have := he.add _ _ _ hin.2.1
    have := he.le_dist hd (h^[m] x) x'
    have := he.le_dist hd y' (h^[m] y)
    rw [pow_succ, ← mul_assoc]
    omega
  pow_le t x y hxy := (Nat.le_mul_of_pos_left _ (by omega)).trans
    (hxy.2.trans (he.le_dist hd x y))

/-- A tree with a map `h` and a stratum of edges on which `h` is an isometry or a train track. -/
structure IsTopStratum (α : MulAut F) (d e : V → V → ℕ) (h : V → V) : Prop where
  dist : IsTreeDist d
  action : IsTreeAction F d
  count : IsEdgeCount F d e
  smul (γ : F) x : h (γ • x) = α γ • h x
  map_eq_zero x y : d x y = 1 → e x y = 0 → e (h x) (h y) = 0
  moves v : ∃ γ : F, e v (γ • v) ≠ 0
  step : (∀ x y, e (h x) (h y) = e x y) ∨
    (∀ u v, d u v = 1 → TopGood d e h (h u) (h v)) ∧
      ∀ u v, d u v = 1 → e u v ≠ 0 → ∀ B, ∃ N, ∀ n, N ≤ n → B ≤ e (h^[n] u) (h^[n] v)

lemma exists_dist_le (hF : IsTreeAction F d) {β : MulAut F} {φ ψ : V → V}
    (hφ : ∀ (γ : F) x, φ (γ • x) = β γ • φ x) (hψ : ∀ (γ : F) x, ψ (γ • x) = β⁻¹ γ • ψ x) :
    ∃ κ, ∀ x, d x (ψ (φ x)) ≤ κ := by
  obtain ⟨S, hS, hS'⟩ := hF.exists_finite
  obtain ⟨κ, hκ⟩ := (hS.image fun x ↦ d x (ψ (φ x))).bddAbove
  refine ⟨κ, fun x ↦ ?_⟩
  obtain ⟨γ, hγ⟩ := hS' x
  have := hκ ⟨_, hγ, rfl⟩
  simpa only [hφ, hψ, MulAut.inv_apply_self, hF.dist_smul] using this

lemma Cancels.mono {φ : V → V} {C C' : ℕ} (h : Cancels d φ C) (hC : C ≤ C') : Cancels d φ C' :=
  fun a b c hb ↦ (h a b c hb).imp fun _ hz ↦ ⟨hz.1, hz.2.trans hC⟩

lemma IsTopStratum.exists_growth (hT : IsTopStratum α d e h) (hα : IsAtoroidal α) {h' : V → V}
    (hh' : ∀ (γ : F) x, h' (γ • x) = α⁻¹ γ • h' x)
    (hfib : ∃ M, 1 ≤ M ∧ ∀ q, 3 ≤ q → ∃ W D, FiberGrows d e h^[M * q] h'^[M * q] W ∧
      NearFiber d e h'^[M * q] D) (o : V) (A : ℕ) :
    ∃ M, 1 ≤ M ∧ ∃ D₀, ∀ w : F, D₀ ≤ d o (w • o) →
      A * d o (w • o) ≤ max (d o ((α ^ M) w • o)) (d o ((α ^ M)⁻¹ w • o)) := by
  have hd := hT.dist
  have hF := hT.action
  have he := hT.count
  obtain ⟨M, hM, hfib⟩ := hfib
  -- A power of `h` that multiplies the top edges.
  obtain ⟨N, hN⟩ : ∃ N, (∀ x y, e (h x) (h y) = e x y) ∨
      (∀ u v, d u v = 1 → TopGood d e h (h u) (h v)) ∧
        ∀ n, N ≤ n → ∀ u v, d u v = 1 → e u v ≠ 0 → 4 ≤ e (h^[n] u) (h^[n] v) := by
    rcases hT.step with h1 | ⟨h1, h2⟩
    · exact ⟨0, .inl h1⟩
    obtain ⟨T, hTf, hT'⟩ := exists_finite_triples hd hF 1
    have h3 (p : V × V × V) : ∃ N, d p.1 p.2.1 = 1 → e p.1 p.2.1 ≠ 0 → ∀ n, N ≤ n →
        4 ≤ e (h^[n] p.1) (h^[n] p.2.1) := by
      by_cases h : d p.1 p.2.1 = 1 ∧ e p.1 p.2.1 ≠ 0
      · obtain ⟨N, hN⟩ := h2 _ _ h.1 h.2 4
        exact ⟨N, fun _ _ ↦ hN⟩
      · exact ⟨0, fun h4 h5 ↦ absurd ⟨h4, h5⟩ h⟩
    choose N hN using h3
    obtain ⟨B, hB⟩ := (hTf.image N).bddAbove
    refine ⟨B, .inr ⟨h1, fun n hn u v huv huv' ↦ ?_⟩⟩
    obtain ⟨γ, hγ⟩ := hT' u v v huv.le (by simp [hd.self])
    have := hN _ (by simpa only [hF.dist_smul] using huv) (by simpa only [he.smul] using huv') n
      ((hB ⟨_, hγ, rfl⟩).trans hn)
    simpa only [iterate_smul hT.smul, he.smul] using this
  set q := N + 3 with hq
  set m := M * q with hm
  have hNm : N ≤ m := (by omega : N ≤ q).trans (Nat.le_mul_of_pos_left _ hM)
  obtain ⟨W₀, D, hW₀, hD⟩ := hfib q (by omega)
  have h1 := iterate_smul hT.smul m
  have h2 (γ : F) x : h'^[m] (γ • x) = (α ^ m)⁻¹ γ • h'^[m] x := by
    rw [iterate_smul hh', inv_pow]
  obtain ⟨C₁, hC₁⟩ := exists_cancels hd hF h1 h2
  obtain ⟨C₂, hC₂⟩ := exists_cancels hd hF h2 (by simpa using h1)
  obtain ⟨κ₁, hκ₁⟩ := exists_dist_le hF h1 h2
  obtain ⟨κ₂, hκ₂⟩ := exists_dist_le hF h2 (by simpa using h1)
  obtain ⟨K₁, hK₁⟩ := exists_lipschitz hd hF h1
  obtain ⟨K₂, hK₂⟩ := exists_lipschitz hd hF h2
  set C := C₁ + C₂ + D with hC
  set W := W₀ + (2 * C + 2 + 2 * κ₁ + 2 * (K₂ * (C + 1)) + 1) +
    (2 * C + 2 + 2 * κ₂ + 2 * (K₁ * (C + 1)) + 1) with hW
  have hW' : FiberGrows d e h^[m] h'^[m] W := fun x y h3 h4 ↦ hW₀ x y h3 (by omega)
  have hfibφ : NearFiber d e h^[m] 0 := fun x y hxy ↦ by
    refine ⟨h^[m] x, h^[m] y, ?_, (hd.self _).le, (hd.self _).le⟩
    generalize m = m
    induction m with
    | zero => exact hxy
    | succ m ih =>
      rw [Function.iterate_succ_apply', Function.iterate_succ_apply']
      exact he.map_eq_zero hd hT.map_eq_zero _ _ ih
  have hP := grows_fiberPiece he hd hfibφ (Nat.zero_le C) hK₂ hκ₁ hW' (by omega)
  have hQ := grows_fiberPiece he hd hD (by omega : D ≤ C) hK₁ hκ₂
    (fun x y h3 h4 ↦ max_comm (d (h^[m] x) (h^[m] y)) _ ▸ hW' x y h3 h4) (by omega)
  have hC₁' := hC₁.mono (by omega : C₁ ≤ C)
  have hC₂' := hC₂.mono (by omega : C₂ ≤ C)
  -- A long segment with few top edges contains a strong piece.
  have hpiece (B : ℕ) (x y : V) (hB : e x y ≤ B) (hxy : (B + 1) * (W + 1) ≤ d x y) :
      ∃ x' y', Btw d x x' y ∧ Btw d x' y' y ∧
        (FiberPiece d e h^[m] W 0 x' y' ∨ FiberPiece d e h'^[m] W 0 x' y') := by
    obtain ⟨x', y', hx, hy, h3, h4⟩ := he.exists_fiber_part hd W B hB hxy
    refine ⟨x', y', hx, hy, (le_max_iff.mp (hW' x' y' h3 h4)).imp ?_ ?_⟩ <;>
      exact fun h5 ↦ ⟨h3, by simpa using h4, h5⟩
  have hm1 : 1 ≤ m := Nat.mul_pos hM (by omega)
  rcases hN with hN | ⟨hN, hN'⟩
  · exact Brinkmann.exists_growth (Good := fun a b ↦ e a b ≤ 1) hd hF
      ⟨fun a b hab ↦ (he.le_dist hd a b).trans hab, fun a b x y h3 hx hy ↦ (he.mono hx hy).trans h3⟩
      hα hT.smul hh' (fun a b hab ↦ (hN a b).trans_le hab) hm1 hC₁' hC₂' hP hQ
      (Nat.mul_pos (by omega) (by omega) : 1 ≤ (1 + 1) * (W + 1)) (hpiece 1) o A
  · refine Brinkmann.exists_growth (Good := TopGood d e h) hd hF (isGood_topGood he hd) hα hT.smul
      hh' (fun a b hab ↦ TopGood.map he hd hN hab) hm1 hC₁' hC₂'
      (hP.or (grows_topPiece (W := W) he hd hN (hN' m hNm) (by omega))) hQ
      (Nat.mul_pos (by omega) (by omega) : 1 ≤ (W + 1) * (W + 1)) (fun x y hxy hL ↦ ?_) o A
    by_cases h3 : e x y ≤ W
    · obtain ⟨x', y', hx, hy, h4⟩ := hpiece W x y h3 hL
      exact ⟨x', y', hx, hy, h4.imp_left .inl⟩
    · exact ⟨x, y, hd.left _ _, hd.right _ _, .inl (.inr ⟨hxy, by simp; omega⟩)⟩

end Gersten.Brinkmann
