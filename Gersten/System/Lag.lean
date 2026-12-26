module

public import Gersten.Tree.Near
import Mathlib.Tactic.Group

/-!
# Two embeddings that fix an end

Let `θ` and `θ'` be embeddings of a free group that map an end `η` to the same end `ξ`, and that
agree only at `1`. Both images of the ray to `η` follow the ray to `ξ`. This file proves `ray:lag`:
one image runs ahead of the other by an amount that tends to infinity.
-/

public section

open Filter Topology

namespace Gersten.Flow

variable {ι κ : Type*} [DecidableEq ι] [Finite κ] [DecidableEq κ] {ξ : Flow ι} {η : Flow κ}
  {θ θ' : FreeGroup κ →* FreeGroup ι} {i i' : ℕ → ℕ} {D : ℕ}

lemma IsEnd.len_ray_ray (hξ : ξ.IsEnd) (v : FreeGroup ι) (a b : ℕ) :
    len (ray ξ v a) (ray ξ v b) = (a - b) + (b - a) := by
  have key {a b : ℕ} (h : a ≤ b) : len (ray ξ v a) (ray ξ v b) = b - a := by
    obtain ⟨c, rfl⟩ := Nat.exists_eq_add_of_le h
    rw [ray_add, hξ.len_ray]
    omega
  rcases le_total a b with h | h
  · rw [key h]
    omega
  · rw [len_comm, key h]
    omega

/-- The image of the ray to `η` and the ray to `ξ` are close to each other. -/
lemma exists_index [Finite ι] (hθ : Function.Injective θ) (h : η.map θ hθ = ξ) :
    ∃ (D : ℕ) (i : ℕ → ℕ), (∀ n, len (θ (ray η 1 n)) (ray ξ 1 (i n)) ≤ D) ∧
      ∀ m, ∃ n, len (θ (ray η 1 n)) (ray ξ 1 m) ≤ D := by
  obtain ⟨D, hD⟩ := exists_hull_map_near hθ
  have h1 := hD (ofVertex 1) η
  rw [map_ofVertex, map_one, h] at h1
  choose w hw hwD using fun n ↦ h1.1 _ (ray_mem_hull η 1 n)
  refine ⟨D, fun n ↦ len 1 (w n), fun n ↦ ?_, fun m ↦ ?_⟩
  · rw [ray_len_of_mem_hull (hw n)]
    exact hwD n
  · obtain ⟨v, hv, hvD⟩ := h1.2 _ (ray_mem_hull ξ 1 m)
    exact ⟨len 1 v, by rwa [ray_len_of_mem_hull hv]⟩

/-- `ray:lag` -/
theorem lag [Finite ι] (hξ : ξ.IsEnd) (hη : η.IsEnd) (hne : ∀ x ≠ 1, θ x ≠ θ' x)
    (hi : ∀ n, len (θ (ray η 1 n)) (ray ξ 1 (i n)) ≤ D)
    (hi' : ∀ n, len (θ' (ray η 1 n)) (ray ξ 1 (i' n)) ≤ D) :
    (∀ B, ∀ᶠ n in atTop, i n + B ≤ i' n) ∨ ∀ B, ∀ᶠ n in atTop, i' n + B ≤ i n := by
  -- The difference is not bounded along a subsequence, because `θ` and `θ'` would agree somewhere.
  have hfin (B : ℕ) : {n | i n ≤ i' n + B ∧ i' n ≤ i n + B}.Finite := by
    by_contra hinf
    have hm : Set.MapsTo (fun n ↦ (θ (ray η 1 n))⁻¹ * θ' (ray η 1 n))
        {n | i n ≤ i' n + B ∧ i' n ≤ i n + B} {x | len 1 x ≤ D + B + D} := by
      rintro n ⟨h1, h2⟩
      rw [Set.mem_ofPred_eq, ← len_mul_left (θ (ray η 1 n)), mul_one, mul_inv_cancel_left]
      have h3 := len_triangle (θ (ray η 1 n)) (ray ξ 1 (i n)) (θ' (ray η 1 n))
      have h4 := len_triangle (ray ξ 1 (i n)) (ray ξ 1 (i' n)) (θ' (ray η 1 n))
      rw [hξ.len_ray_ray, len_comm (ray ξ 1 (i' n))] at h4
      have := hi n
      have := hi' n
      omega
    obtain ⟨n, -, m, -, hnm, h⟩ :=
      Set.Infinite.exists_ne_map_eq_of_mapsTo hinf hm (finite_setOf_len_le _ _)
    refine hne (ray η 1 n * (ray η 1 m)⁻¹)
      (fun h ↦ hnm (hη.ray_injective 1 (mul_inv_eq_one.mp h))) ?_
    rw [inv_mul_eq_iff_eq_mul] at h
    rw [map_mul, map_mul, h, map_inv, map_inv]
    group
  have hev (B : ℕ) : ∀ᶠ n in atTop, i n + B < i' n ∨ i' n + B < i n := by
    filter_upwards [Nat.cofinite_eq_atTop ▸ (hfin B).eventually_cofinite_notMem] with n hn
    have hn : ¬(i n ≤ i' n + B ∧ i' n ≤ i n + B) := hn
    omega
  -- The difference changes by a bounded amount at each step.
  obtain ⟨C, hC⟩ : ∃ C, ∀ n, i (n + 1) ≤ i n + C ∧ i n ≤ i (n + 1) + C ∧
      i' (n + 1) ≤ i' n + C ∧ i' n ≤ i' (n + 1) + C := by
    have key {θ : FreeGroup κ →* FreeGroup ι} {i : ℕ → ℕ}
        (hi : ∀ n, len (θ (ray η 1 n)) (ray ξ 1 (i n)) ≤ D) :
        ∃ C, ∀ n, i (n + 1) ≤ i n + C ∧ i n ≤ i (n + 1) + C := by
      obtain ⟨R, hR⟩ := exists_len_map_le θ
      refine ⟨D + R + D, fun n ↦ ?_⟩
      have h1 := (hR (ray η 1 n) (ray η 1 (n + 1))).trans (Nat.mul_le_mul_left R
        (len_ray_succ_le η 1 n))
      have h2 := len_triangle (ray ξ 1 (i n)) (θ (ray η 1 n)) (ray ξ 1 (i (n + 1)))
      have h3 := len_triangle (θ (ray η 1 n)) (θ (ray η 1 (n + 1))) (ray ξ 1 (i (n + 1)))
      rw [hξ.len_ray_ray, len_comm (ray ξ 1 (i n))] at h2
      have := hi n
      have := hi (n + 1)
      omega
    obtain ⟨C, hC⟩ := key hi
    obtain ⟨C', hC'⟩ := key hi'
    refine ⟨C + C', fun n ↦ ?_⟩
    have := hC n
    have := hC' n
    omega
  -- So its sign does not change once it is large.
  have key {j j' : ℕ → ℕ} {n₀ : ℕ} (hj : ∀ n, j (n + 1) ≤ j n + C)
      (hj' : ∀ n, j' n ≤ j' (n + 1) + C)
      (hev : ∀ B, ∀ᶠ n in atTop, j n + B < j' n ∨ j' n + B < j n)
      (hn₀ : ∀ n ≥ n₀, j n + 2 * C < j' n ∨ j' n + 2 * C < j n) (h0 : j n₀ + 2 * C < j' n₀)
      (B : ℕ) : ∀ᶠ n in atTop, j n + B ≤ j' n := by
    have hpos n (hn : n₀ ≤ n) : j n + 2 * C < j' n := by
      induction n, hn using Nat.le_induction with
      | base => exact h0
      | succ n hn ih =>
        have := hj n
        have := hj' n
        have := hn₀ (n + 1) (by omega)
        omega
    filter_upwards [hev B, eventually_ge_atTop n₀] with n h1 h2
    have := hpos n h2
    omega
  obtain ⟨n₀, hn₀⟩ := eventually_atTop.mp (hev (2 * C))
  exact (hn₀ n₀ le_rfl).imp
    (key (fun n ↦ (hC n).1) (fun n ↦ (hC n).2.2.2) hev hn₀)
    (key (fun n ↦ (hC n).2.2.1) (fun n ↦ (hC n).2.1) (fun B ↦ (hev B).mono fun _ ↦ Or.symm)
      fun n hn ↦ (hn₀ n hn).symm)

end Gersten.Flow
