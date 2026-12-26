module

public import Mathlib.Algebra.BigOperators.Intervals
public import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Finset.Max
import Mathlib.Tactic.Linarith

/-!
# A linear isoperimetric inequality

Let `Θ` be an antisymmetric function of two points of a hyperbolic space. If its integral over short
closed paths is bounded, then its integral over any closed path is at most linear in the length.
-/

@[expose] public section

open Finset

namespace Gersten

/-- `d` is a hyperbolic distance with integer values, in which points can be joined by geodesics. -/
structure IsHypDist {X : Type*} (d : X → X → ℕ) (δ : ℕ) : Prop where
  eq_zero : ∀ x y, d x y = 0 ↔ x = y
  comm : ∀ x y, d x y = d y x
  triangle : ∀ x y z, d x z ≤ d x y + d y z
  exists_between : ∀ x y, ∀ k ≤ d x y, ∃ z, d x z = k ∧ d z y = d x y - k
  four_point : ∀ x y z w, d x y + d z w ≤ max (d x z + d y w) (d x w + d y z) + 2 * δ

variable {X : Type*} {d : X → X → ℕ} {R : ℕ} {Θ : X → X → ℤ}

/-- There is a path from `x` to `y` with `n` jumps of size at most `R` and integral `I`. -/
def Path (d : X → X → ℕ) (R : ℕ) (Θ : X → X → ℤ) (x y : X) (n : ℕ) (I : ℤ) : Prop :=
  ∃ p : ℕ → X, p 0 = x ∧ p n = y ∧ (∀ i < n, d (p i) (p (i + 1)) ≤ R) ∧
    ∑ i ∈ range n, Θ (p i) (p (i + 1)) = I

lemma Path.nil (x : X) : Path d R Θ x x 0 0 := ⟨fun _ ↦ x, rfl, rfl, by simp, by simp⟩

lemma Path.single {x y : X} (h : d x y ≤ R) : Path d R Θ x y 1 (Θ x y) :=
  ⟨fun i ↦ if i = 0 then x else y, by simp, by simp, by simpa using h, by simp⟩

lemma Path.trans {x y z : X} {m n : ℕ} {I J : ℤ} (h₁ : Path d R Θ x y m I)
    (h₂ : Path d R Θ y z n J) : Path d R Θ x z (m + n) (I + J) := by
  obtain ⟨p, rfl, hp, hpR, rfl⟩ := h₁
  obtain ⟨q, hq, rfl, hqR, rfl⟩ := h₂
  let r (i : ℕ) : X := if i ≤ m then p i else q (i - m)
  have h₁ {i} (h : i ≤ m) : r i = p i := ite_eq_left h
  have h₂ (i) : r (m + i) = q i := by
    obtain rfl | h := Nat.eq_zero_or_pos i
    · rw [add_zero, h₁ le_rfl, hp, hq]
    · simp [r, h.ne']
  refine ⟨r, h₁ (Nat.zero_le _), h₂ n, fun i hi ↦ ?_, ?_⟩
  · obtain h | h := lt_or_ge i m
    · rw [h₁ h.le, h₁ h]
      exact hpR i h
    · obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le h
      rw [h₂, add_assoc, h₂]
      exact hqR j (by omega)
  · rw [sum_range_add]
    congr 1
    · refine sum_congr rfl fun i hi ↦ ?_
      rw [h₁ (mem_range.mp hi).le, h₁ (mem_range.mp hi)]
    · exact sum_congr rfl fun i _ ↦ by rw [h₂, add_assoc, h₂]

lemma Path.symm (hd : ∀ x y, d x y = d y x) (hΘ : ∀ x y, Θ y x = -Θ x y) {x y : X} {n : ℕ}
    {I : ℤ} (h : Path d R Θ x y n I) : Path d R Θ y x n (-I) := by
  obtain ⟨p, rfl, rfl, hpR, rfl⟩ := h
  refine ⟨fun i ↦ p (n - i), by simp, by simp, fun i hi ↦ ?_, ?_⟩
  · dsimp only
    rw [hd, show n - i = n - (i + 1) + 1 by omega]
    exact hpR _ (by omega)
  · rw [← sum_range_reflect, ← sum_neg_distrib]
    refine sum_congr rfl fun i hi ↦ ?_
    have := mem_range.mp hi
    dsimp only
    rw [← hΘ, show n - 1 - i + 1 = n - i by omega, show n - (n - i) = i by omega,
      show n - (n - 1 - i) = i + 1 by omega]

lemma Path.of_segment {p : ℕ → X} {u v : ℕ} (huv : u ≤ v)
    (h : ∀ i, u ≤ i → i < v → d (p i) (p (i + 1)) ≤ R) :
    Path d R Θ (p u) (p v) (v - u) (∑ i ∈ Ico u v, Θ (p i) (p (i + 1))) :=
  ⟨fun i ↦ p (u + i), rfl, by simp [huv], fun i _ ↦ h _ (by omega) (by omega),
    by simp [sum_Ico_eq_sum_range, add_assoc]⟩

/-- Points at distance at most `q * R` are joined by a path with `q` jumps. -/
lemma IsHypDist.exists_path {δ : ℕ} (hd : IsHypDist d δ) (Θ : X → X → ℤ) (q : ℕ) {x y : X}
    (h : d x y ≤ q * R) : ∃ I, Path d R Θ x y q I := by
  induction q generalizing x with
  | zero =>
    obtain rfl := (hd.eq_zero x y).mp (by omega)
    exact ⟨0, .nil x⟩
  | succ q ih =>
    obtain ⟨z, h₁, h₂⟩ := hd.exists_between x y (min R (d x y)) (min_le_right _ _)
    rw [Nat.succ_mul] at h
    obtain ⟨I, hI⟩ := ih (x := z) (by omega)
    exact ⟨_, by simpa [add_comm] using (Path.single (by omega)).trans hI⟩

/-- The isoperimetric inequality: closed paths with at most seven jumps control all closed paths.
The farthest point from the start of a long closed path has a shortcut. -/
theorem IsHypDist.integral_le {δ : ℕ} (hd : IsHypDist d δ) (hR : 2 * δ ≤ R)
    (hΘ : ∀ x y, Θ y x = -Θ x y) {D : ℕ}
    (hD : ∀ x n I, n ≤ 7 → Path d R Θ x x n I → I ≤ D) {x : X} {n : ℕ} {I : ℤ}
    (h : Path d R Θ x x n I) : I ≤ D * n := by
  induction n using Nat.strong_induction_on generalizing I with | _ n ih => ?_
  obtain hn | hn := le_or_gt n 7
  · obtain rfl | h0 := Nat.eq_zero_or_pos n
    · obtain ⟨p, -, -, -, rfl⟩ := h
      simp
    · have : (1 : ℤ) ≤ n := by exact_mod_cast h0
      nlinarith [hD x n I hn h]
  obtain ⟨p, hp0, hpn, hpR, rfl⟩ := h
  suffices ∃ u v k J, u ≤ v ∧ v ≤ n ∧ k < v - u ∧ v - u + k ≤ 7 ∧ Path d R Θ (p u) (p v) k J by
    obtain ⟨u, v, k, J, huv, hvn, hk, hk', hJ⟩ := this
    have hA := Path.of_segment (Θ := Θ) (Nat.zero_le u) fun i _ hi ↦ hpR i (by omega)
    have hB := Path.of_segment (Θ := Θ) huv fun i _ hi ↦ hpR i (by omega)
    have hC := Path.of_segment (Θ := Θ) hvn fun i _ hi ↦ hpR i (by omega)
    have h₁ := hD _ _ _ hk' (hB.trans (hJ.symm hd.comm hΘ))
    have h₂ := (hA.trans hJ).trans hC
    rw [hp0, hpn] at h₂
    have h₃ := ih _ (by omega) h₂
    have h₄ : (D : ℤ) * ((u - 0 + k + (n - v) : ℕ) + 1) ≤ D * n :=
      mul_le_mul_of_nonneg_left (by exact_mod_cast (by omega)) (by positivity)
    rw [range_eq_Ico, ← sum_Ico_consecutive _ (Nat.zero_le u) (huv.trans hvn),
      ← sum_Ico_consecutive _ huv hvn]
    linarith
  obtain ⟨i, hi, hmax⟩ := exists_max_image (range (n + 1)) (fun i ↦ d (p 0) (p i)) (by simp)
  simp only [mem_range] at hi hmax
  have hstep (j) (hj : j + 2 ≤ n) : d (p j) (p (j + 2)) ≤ 2 * R := by
    have := hd.triangle (p j) (p (j + 1)) (p (j + 2))
    have := hpR j (by omega)
    have : d (p (j + 1)) (p (j + 2)) ≤ R := hpR (j + 1) (by omega)
    omega
  by_cases hi' : 2 ≤ i ∧ i + 2 ≤ n
  · obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le' hi'.1
    have h₁ := hstep j (by omega)
    have h₂ := hstep (j + 2) (by omega)
    have h₃ := hd.four_point (p 0) (p (j + 2)) (p j) (p (j + 2 + 2))
    have h₄ := hmax j (by omega)
    have h₅ := hmax (j + 2 + 2) (by omega)
    rw [hd.comm (p (j + 2)) (p j)] at h₃
    obtain ⟨J, hJ⟩ := hd.exists_path (R := R) Θ 3 (x := p j) (y := p (j + 2 + 2)) (by omega)
    exact ⟨_, _, 3, J, by omega, by omega, by omega, by omega, hJ⟩
  · have h₁ : d (p 0) (p i) ≤ R := by
      obtain h | h | h | h : i = 0 ∨ i = 1 ∨ i + 1 = n ∨ i = n := by omega
      · rw [h, (hd.eq_zero _ _).mpr rfl]
        omega
      · rw [h]
        exact hpR 0 (by omega)
      · rw [hp0, ← hpn, hd.comm, ← h]
        exact hpR i (by omega)
      · rw [hp0, h, hpn, (hd.eq_zero _ _).mpr rfl]
        omega
    have h₂ := hmax 2 (by omega)
    exact ⟨0, 2, 1, _, by omega, by omega, by omega, by omega, .single (h₂.trans h₁)⟩

end Gersten
