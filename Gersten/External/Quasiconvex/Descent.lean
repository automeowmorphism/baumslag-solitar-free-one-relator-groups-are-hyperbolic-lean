module

public import Gersten.External.Quasiconvex.Strip

/-!
# Descents

A descent joins the subtree of `M` to a vertex outside it. In each vertex group on the way it passes
through a point of the previous edge that is nearest to the next edge. We compare the descents to
two points of one vertex.
-/

@[expose] public section

open HNNExtension

namespace Gersten

variable {H : Type*} [Group H] {A B : Subgroup H} {φ : A ≃* B} {P : Subgroup H} {ι : Type*}
  {e : FreeGroup ι ≃* A} {d : H → H → ℕ} {n : ℕ} {a a' : ℕ → HNNExtension H A B φ}
  {ε ε' : ℕ → Bool} {y y' : ℕ → H}

/-- No point of `Q` is closer to `y` than `1`. -/
def IsNear (d : H → H → ℕ) (Q : Subgroup H) (y : H) : Prop := ∀ q ∈ Q, d 1 y ≤ d q y

lemma exists_isNear (hd : ∀ g x y, d (g * x) (g * y) = d x y) (Q : Subgroup H) (y : H) :
    ∃ q ∈ Q, IsNear d Q (q⁻¹ * y) := by
  obtain ⟨q, hq, h⟩ := (measure fun q ↦ d q y).wf.has_min Q ⟨1, one_mem _⟩
  refine ⟨q, hq, fun q' hq' ↦ ?_⟩
  rw [← hd q, ← hd q q', mul_inv_cancel_left, mul_one]
  exact not_lt.mp (h _ (mul_mem hq hq'))

variable (P d) in
/-- A path from the subtree of `M` to `a n` through nearest points. -/
structure IsDescent (n : ℕ) (a : ℕ → HNNExtension H A B φ) (ε : ℕ → Bool) (y : ℕ → H) : Prop where
  zero : a 0 * (of (y 0))⁻¹ ∈ withT φ P
  succ : ∀ j < n, a (j + 1) = a j * stableLetter φ (ε j) * of (y (j + 1))
  level : ∀ j ≤ n, level φ P (a j) = j
  near_zero : IsNear d P (y 0)
  near_succ : ∀ j < n, IsNear d (edgeGroup A B (ε j)) (y (j + 1))

lemma exists_isDescent (hd : ∀ g x y, d (g * x) (g * y) = d x y) (e : FreeGroup ι ≃* A)
    (g : HNNExtension H A B φ) (hg : level φ P g = n) :
    ∃ a ε y, IsDescent P d n a ε y ∧ a n = g := by
  induction n generalizing g with
  | zero =>
    obtain ⟨m, hm, h, rfl⟩ := level_eq_zero_iff.mp hg
    obtain ⟨p, hp, h₁⟩ := exists_isNear hd P h
    refine ⟨fun _ ↦ m * of h, fun _ ↦ true, fun _ ↦ p⁻¹ * h, ⟨?_, by simp, ?_, h₁, by simp⟩, rfl⟩
    · simpa [mul_assoc] using mul_mem hm (of_mem_withT hp)
    · intro j hj
      rw [hg, Nat.le_zero.mp hj]
  | succ n ih =>
    obtain ⟨h, ε₁, h₁⟩ := exists_level_eq hg
    obtain ⟨b, hb, h₂⟩ := exists_isNear hd (edgeGroup A B (!ε₁)) h⁻¹
    rw [← range_edge (φ := φ) (e := e)] at hb
    obtain ⟨w, rfl⟩ := hb
    obtain ⟨a, ε, y, ha, han⟩ := ih (g * of h * stableLetter φ ε₁ * of (edge φ e (!!ε₁) w))
      (by rwa [level_mul_of])
    refine ⟨fun j ↦ if j ≤ n then a j else g, fun j ↦ if j < n then ε j else !ε₁,
      fun j ↦ if j ≤ n then y j else (edge φ e (!ε₁) w)⁻¹ * h⁻¹, ⟨?_, fun j hj ↦ ?_, fun j hj ↦ ?_,
        ?_, fun j hj ↦ ?_⟩, by simp⟩
    · simpa using ha.zero
    · obtain hj | rfl := Nat.lt_succ_iff_lt_or_eq.mp hj
      · simpa [hj, hj.le, Nat.succ_le_of_lt hj] using ha.succ j hj
      · simp only [le_refl, lt_irrefl, ite_true, ite_false, Nat.not_succ_le_self, han]
        rw [mul_assoc _ (of _) (stableLetter φ _), edge_mul_stableLetter, stableLetter_not]
        simp [mul_assoc]
    · obtain hj | rfl := Nat.le_succ_iff.mp hj
      · simpa [hj] using ha.level j hj
      · simpa using hg
    · simpa using ha.near_zero
    · obtain hj | rfl := Nat.lt_succ_iff_lt_or_eq.mp hj
      · simpa [hj, Nat.succ_le_of_lt hj] using ha.near_succ j hj
      · simpa using h₂

/-- The descents to two points of one vertex pass through the same edges. -/
theorem IsDescent.exists_eq (hφ : ∀ a : A, (a : H) ∈ P ↔ (φ a : H) ∈ P)
    (ha : IsDescent P d n a ε y) (ha' : IsDescent P d n a' ε' y') (e : FreeGroup ι ≃* A) {h : H}
    (h₀ : a' n = a n * of h) :
    ∃ (k : ℕ → H) (c : ℕ → FreeGroup ι), k n = h ∧ (∀ j ≤ n, a' j = a j * of (k j)) ∧
      y 0 * k 0 * (y' 0)⁻¹ ∈ P ∧ ∀ j < n, ε' j = ε j ∧ k j = edge φ e (!ε j) (c j) ∧
        y (j + 1) * k (j + 1) = edge φ e (ε j) (c j) * y' (j + 1) := by
  -- one step
  have key {j : ℕ} (hj : j < n) {k : H} (hk : a' (j + 1) = a (j + 1) * of k) :
      ε' j = ε j ∧ ∃ c, y (j + 1) * k = edge φ e (ε j) c * y' (j + 1) ∧
        a' j = a j * of (edge φ e (!ε j) c) := by
    have h₁ : a' j * stableLetter φ (ε' j) * of (y' (j + 1)) =
        a j * stableLetter φ (ε j) * of (y (j + 1) * k) := by
      rw [← ha'.succ j hj, hk, ha.succ j hj, map_mul, mul_assoc]
    obtain ⟨h₂, h₃⟩ := eq_and_mem_of_level (P := P) (by
      rw [map_mul, ← mul_assoc, ← ha.succ j hj, level_mul_of, ha.level _ hj])
        (ha.level j hj.le) (ha'.level j hj.le) h₁
    rw [← range_edge (φ := φ) (e := e)] at h₃
    obtain ⟨c, hc⟩ := h₃
    refine ⟨h₂.symm, c, by rw [hc, inv_mul_cancel_right], ?_⟩
    rw [← h₂, ← eq_mul_inv_iff_mul_eq] at h₁
    rw [← mul_left_inj (stableLetter φ (ε j)), h₁, mul_assoc (a j) (of _),
      edge_mul_stableLetter, hc]
    simp [mul_assoc]
  have h₁ (i) (hi : i ≤ n) : ∃ k, a' (n - i) = a (n - i) * of k := by
    induction i with
    | zero => exact ⟨h, h₀⟩
    | succ i ih =>
      obtain ⟨k, hk⟩ := ih (by omega)
      rw [show n - i = n - (i + 1) + 1 by omega] at hk
      obtain ⟨-, c, -, hc⟩ := key (by omega) hk
      exact ⟨_, hc⟩
  have h₂ (j) : ∃ k, j ≤ n → a' j = a j * of k := by
    by_cases hj : j ≤ n
    · obtain ⟨k, hk⟩ := h₁ (n - j) (by omega)
      rw [Nat.sub_sub_self hj] at hk
      exact ⟨k, fun _ ↦ hk⟩
    · exact ⟨1, fun h ↦ absurd h hj⟩
  choose k hk using h₂
  have h₃ (j) : ∃ c, j < n → ε' j = ε j ∧ k j = edge φ e (!ε j) c ∧
        y (j + 1) * k (j + 1) = edge φ e (ε j) c * y' (j + 1) := by
    by_cases hj : j < n
    · obtain ⟨h₁, c, h₂, h₃⟩ := key hj (hk (j + 1) hj)
      rw [hk j hj.le, mul_right_inj] at h₃
      exact ⟨c, fun _ ↦ ⟨h₁, of_injective _ h₃, h₂⟩⟩
    · exact ⟨1, fun h ↦ absurd h hj⟩
  choose c hc using h₃
  refine ⟨k, c, ?_, hk, ?_, hc⟩
  · have := hk n le_rfl
    rw [h₀, mul_right_inj] at this
    exact (of_injective _ this).symm
  · refine mem_of_of_mem_withT hφ ?_
    have := mul_mem (inv_mem ha.zero) ha'.zero
    rw [hk 0 (Nat.zero_le _)] at this
    simpa [mul_assoc] using this

end Gersten
