module

public import Gersten.External.Flaring.Path
public import Gersten.External.Quasiconvex.Row
public import Mathlib.Algebra.Group.Subgroup.ZPowers.Basic
public import Mathlib.Data.Set.Finite.Basic
import Mathlib.Algebra.Group.Pointwise.Set.Finite
import Mathlib.Tactic.Group

/-!
# Ladders

A ladder consists of rows in the cosets `e j * F`, `j ≥ 0`, of the edge group `F`. Consecutive rows
are close, and rows contract: a segment of bounded length becomes shorter than a constant after
boundedly many rows. So the points of a row are close in the ambient group, compared with their
distance in `F`.
-/

@[expose] public section

namespace Gersten

variable {ι G : Type*} [DecidableEq ι] [Group G]

/-- The point at place `k` of row `j`. -/
def pt (f : FreeGroup ι →* G) (e : ℕ → G) (x : ℕ → ℤ → FreeGroup ι) (j : ℕ) (k : ℤ) : G :=
  e j * f (x j k)

/-- A two-sided ladder with rows in the cosets `e j * F`. Its vertical steps are in `S`, its
horizontal steps have length at most `C₂`, and segments of length `r` have length at most `C₁`
after `n r` rows. -/
structure IsLadder (f : FreeGroup ι →* G) (S : Set G) (C₁ C₂ : ℕ) (n : ℕ → ℕ) (e : ℕ → G)
    (x : ℕ → ℤ → FreeGroup ι) : Prop where
  row j : IsRow C₂ (x j)
  top j N : ∃ k, 0 ≤ k ∧ N ≤ len (x j 0) (x j k)
  bot j N : ∃ k, k ≤ 0 ∧ N ≤ len (x j 0) (x j k)
  step j k : (pt f e x j k)⁻¹ * pt f e x (j + 1) k ∈ S
  contract r i j a b : len (x j a) (x j b) ≤ r → n r ≤ i → len (x (j + i) a) (x (j + i) b) ≤ C₁

/-- The powers of `c` move every point by at least their exponent, up to the factor `κ`. -/
def IsUndistorted (d : G → G → ℕ) (κ : ℕ) (c : G) : Prop :=
  ∀ y, ∀ g ∈ Subgroup.zpowers c, ∃ n : ℤ, g = c ^ n ∧ n.natAbs ≤ κ * d y (g * y)

section Undistorted

variable {d : G → G → ℕ} {κ κ' : ℕ} {c : G}

omit [DecidableEq ι] in
lemma IsUndistorted.mono (hc : IsUndistorted d κ c) (h : κ ≤ κ') : IsUndistorted d κ' c :=
  fun y g hg ↦ (hc y g hg).imp fun _ hn ↦ ⟨hn.1, hn.2.trans (Nat.mul_le_mul_right _ h)⟩

lemma IsUndistorted.conj (hd : ∀ g x y, d (g * x) (g * y) = d x y) (hc : IsUndistorted d κ c)
    (u : G) : IsUndistorted d κ (u * c * u⁻¹) := by
  rintro y _ ⟨m, rfl⟩
  obtain ⟨n, h₁, h₂⟩ := hc (u⁻¹ * y) (c ^ m) ⟨m, rfl⟩
  refine ⟨n, by simp [conj_zpow, h₁], ?_⟩
  rw [← hd u, mul_inv_cancel_left] at h₂
  simp only [conj_zpow]
  simpa [mul_assoc] using h₂

/-- A set of small diameter that is covered by few orbits of undistorted cyclic groups is small. -/
lemma card_le_of_undistorted [DecidableEq G] {α : Type*} [DecidableEq α] {V : Finset G}
    {τ : G → α} {Q : Finset α} (hτ : ∀ y ∈ V, τ y ∈ Q) {D : ℕ} (hD : ∀ y ∈ V, ∀ y' ∈ V, d y y' ≤ D)
    (h : ∀ y ∈ V, ∃ c, IsUndistorted d κ c ∧
      ∀ y' ∈ V, τ y' = τ y → y' * y⁻¹ ∈ Subgroup.zpowers c) :
    V.card ≤ (2 * (κ * D) + 1) * Q.card := by
  refine Finset.card_le_mul_card_image_of_maps_to hτ _ fun a _ ↦ ?_
  obtain h0 | ⟨y, hy⟩ := {y ∈ V | τ y = a}.eq_empty_or_nonempty
  · simp [h0]
  obtain ⟨hyV, rfl⟩ := Finset.mem_filter.mp hy
  obtain ⟨c, hc, h⟩ := h y hyV
  have key (y') (hy' : y' ∈ ({z ∈ V | τ z = τ y} : Finset G)) :
      ∃ n : ℤ, y' = c ^ n * y ∧ n.natAbs ≤ κ * D := by
    obtain ⟨hy', hyy'⟩ := Finset.mem_filter.mp hy'
    obtain ⟨n, h₁, h₂⟩ := hc y _ (h y' hy' hyy')
    refine ⟨n, by simp [← h₁], h₂.trans (Nat.mul_le_mul_left _ ?_)⟩
    simpa using hD y hyV y' hy'
  choose! n hn hn' using key
  calc _ ≤ (Finset.Icc (-(κ * D : ℕ) : ℤ) (κ * D : ℕ)).card := by
        refine Finset.card_le_card_of_injOn n (fun z hz ↦ ?_) fun z hz w hw hzw ↦ ?_
        · have := hn' z hz
          simp only [Finset.coe_Icc, Set.mem_Icc]
          omega
        · rw [hn z hz, hn w hw, hzw]
    _ = _ := by
      rw [Int.card_Icc]
      omega

/-- The arithmetic behind the use of sublinearity. -/
lemma le_of_sublinear {C R K D l : ℕ} (h : l ≤ C * ((2 * (κ * D) + 1) * R))
    (h' : (4 * κ * C * R + 1) * D ≤ l + K) : l ≤ 2 * C * R + K := by
  nlinarith

end Undistorted

namespace IsLadder

variable {f : FreeGroup ι →* G} {S : Set G} {C₁ C₂ δ : ℕ} {n : ℕ → ℕ} {e : ℕ → G}
  {x : ℕ → ℤ → FreeGroup ι} {d : G → G → ℕ}

/-- Points of a column at bounded distance differ by finitely many elements. -/
lemma exists_finite (hL : IsLadder f S C₁ C₂ n e x) (hS : S.Finite) (m : ℕ) :
    ∃ P : Set G, P.Finite ∧ ∀ i ≤ m, ∀ j k, (pt f e x j k)⁻¹ * pt f e x (j + i) k ∈ P := by
  classical
  induction m with
  | zero => exact ⟨{1}, Set.finite_singleton _, fun i hi j k ↦ by simp [Nat.le_zero.mp hi]⟩
  | succ m ih =>
    obtain ⟨P, hP, h⟩ := ih
    refine ⟨P ∪ Set.image2 (· * ·) P S, hP.union (hP.image2 _ hS), fun i hi j k ↦ ?_⟩
    obtain hi | rfl := Nat.le_succ_iff.mp hi
    · exact .inl (h i hi j k)
    · refine .inr ⟨_, h m le_rfl j k, _, hL.step (j + m) k, ?_⟩
      simp [mul_assoc, add_assoc]

/-- The points of a row are close in `G`, compared with their distance in the row. -/
lemma exists_sublinear [Finite ι] (hL : IsLadder f S C₁ C₂ n e x) (hS : S.Finite)
    (hd : IsHypDist d δ) (hd' : ∀ g x y, d (g * x) (g * y) = d x y) (s : ℕ) :
    ∃ K, ∀ j a b, s * d (pt f e x j a) (pt f e x j b) ≤ len (x j a) (x j b) + K := by
  obtain ⟨B, hB⟩ := ((finite_setOf_len_le (ι := ι) 1 C₁).image fun y ↦ d 1 (f y)).bddAbove
  have hB (j a b) (h : len (x j a) (x j b) ≤ C₁) : d (pt f e x j a) (pt f e x j b) ≤ B + 1 := by
    refine le_trans ?_ ((hB ⟨(x j a)⁻¹ * x j b, ?_, rfl⟩).trans
      (Nat.le_succ B))
    · rw [← hd' (pt f e x j a)⁻¹, inv_mul_cancel]
      simp [pt, mul_assoc]
    · rwa [← len_mul_left (x j a)⁻¹, inv_mul_cancel] at h
  obtain ⟨m, hm⟩ : ∃ m, m = n ((s + 1) * (B + 1) + C₂) := ⟨_, rfl⟩
  obtain ⟨P, hP, hP'⟩ := hL.exists_finite hS m
  obtain ⟨A, hA⟩ := (hP.image fun y ↦ d 1 y).bddAbove
  have hA (j k) : d (pt f e x j k) (pt f e x (j + m) k) ≤ A := by
    refine le_trans (le_of_eq ?_) (hA ⟨_, hP' m le_rfl j k, rfl⟩)
    dsimp only
    rw [← hd' (pt f e x j k)⁻¹, inv_mul_cancel]
  refine ⟨(s + 1) * (B + 1) + s * (2 * A), fun j a b ↦ ?_⟩
  have h₁ := (hL.row j).mul_le (ρ := fun a b ↦ d (pt f e x (j + m) a) (pt f e x (j + m) b))
    (fun _ _ ↦ hd.comm _ _) (fun _ _ _ ↦ hd.triangle _ _ _) (D := (s + 1) * (B + 1)) (B := B + 1)
    (by positivity) (fun a b h ↦ hB _ _ _ (hL.contract _ _ _ _ _ h hm.ge)) a b
  rw [mul_comm (s + 1), mul_assoc] at h₁
  have h₂ := Nat.le_of_mul_le_mul_left h₁ (Nat.succ_pos B)
  have h₃ := hd.triangle (pt f e x j a) (pt f e x (j + m) a) (pt f e x j b)
  have h₄ := hd.triangle (pt f e x (j + m) a) (pt f e x (j + m) b) (pt f e x j b)
  rw [hd.comm (pt f e x (j + m) b)] at h₄
  have h₅ := hA j a
  have h₆ := hA j b
  calc s * d (pt f e x j a) (pt f e x j b)
      ≤ s * (d (pt f e x (j + m) a) (pt f e x (j + m) b) + 2 * A) :=
        Nat.mul_le_mul_left _ (by omega)
    _ ≤ _ := by
      simp only [add_mul, mul_add, one_mul, mul_one] at h₂ ⊢
      linarith

/-- After boundedly many rows, segments are four times shorter, up to a constant. -/
lemma exists_four_mul_le (hL : IsLadder f S C₁ C₂ n e x) :
    ∃ m, 0 < m ∧ ∀ j a b, 4 * len (x (j + m) a) (x (j + m) b) ≤
      len (x j a) (x j b) + 4 * (C₁ + 1) := by
  refine ⟨n (4 * (C₁ + 1) + C₂) + 1, Nat.succ_pos _, fun j a b ↦ ?_⟩
  have := (hL.row j).mul_le (ρ := fun a b ↦ len (x (j + (n (4 * (C₁ + 1) + C₂) + 1)) a)
    (x (j + (n (4 * (C₁ + 1) + C₂) + 1)) b)) (fun _ _ ↦ len_comm _ _)
    (fun _ _ _ ↦ len_triangle _ _ _)
    (D := 4 * (C₁ + 1)) (B := C₁ + 1) (by positivity)
    (fun a b h ↦ (hL.contract _ _ _ _ _ h (Nat.le_succ _)).trans (Nat.le_succ _)) a b
  rw [mul_comm 4, mul_assoc] at this
  simpa [mul_comm] using Nat.le_of_mul_le_mul_left this (Nat.succ_pos C₁)

end IsLadder

end Gersten
