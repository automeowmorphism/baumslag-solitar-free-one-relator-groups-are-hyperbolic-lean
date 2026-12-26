module

public import Gersten.Annulus.Basic
import Mathlib.Algebra.Order.Archimedean.Real.Basic
import Mathlib.Tactic.Group
import Mathlib.Tactic.Linarith

/-!
# Long annuli

If annuli of some length grow by a factor `l > 1` in one direction, then longer annuli grow by a
factor `3`. We also glue two sequences of rows that start at the same row to an annulus.
-/

public section

namespace Gersten

variable {H : Type*} [Group H] {A B : Subgroup H} {φ : A ≃* B} {ι : Type*} [DecidableEq ι]
  {e : FreeGroup ι ≃* A}

omit [DecidableEq ι] in
private lemma IsAnnulus.shift {m m' : ℕ} {ε : ℤ → Bool} {a : ℤ → H} {c : ℤ → FreeGroup ι}
    (h : IsAnnulus φ e m ε a c) (k : ℤ) (h₁ : -m ≤ k - m') (h₂ : k + m' ≤ m) :
    IsAnnulus φ e m' (fun s ↦ ε (k + s)) (fun s ↦ a (k + s)) (fun s ↦ c (k + s)) := by
  refine ⟨fun s hs ↦ h.ne_one _ ?_, fun s hs ↦ ?_, fun s hs ↦ ?_⟩ <;>
    simp only [Set.mem_Icc, Set.mem_Ico] at hs ⊢
  · omega
  · rw [← add_assoc]
    exact h.row _ ⟨by omega, by omega⟩
  · rw [← add_assoc]
    exact h.essential _ ⟨by omega, by omega⟩

/-- Annuli of length `2 * k * m + 1` grow by a factor `l ^ k`. -/
private lemma IsAnnulus.pow_mul_le {l : ℝ} (hl : 1 < l) {m h : ℕ} {Q : Finset H}
    (hfl : ∀ ε a c, IsAnnulus φ e m ε a c → (∀ s ∈ Set.Ico (-m : ℤ) m, a s ∈ Q) →
      h ≤ (c 0).norm → l * (c 0).norm ≤ max ((c (-m)).norm : ℝ) (c m).norm) {k : ℕ} (hk : 1 ≤ k)
    {ε a c} (hc : IsAnnulus φ e (k * m) ε a c) (ha : ∀ s ∈ Set.Ico (-(k * m : ℕ) : ℤ) (k * m : ℕ),
      a s ∈ Q) (h₀ : h ≤ (c 0).norm) :
    l ^ k * (c 0).norm ≤ max ((c (-(k * m : ℕ))).norm : ℝ) (c (k * m : ℕ)).norm := by
  have key (j : ℤ) (hj : |j| ≤ k - 1) (hj' : h ≤ (c (j * m)).norm) :
      l * (c (j * m)).norm ≤ max ((c ((j - 1) * m)).norm : ℝ) (c ((j + 1) * m)).norm := by
    have h₁ := abs_le.mp hj
    have h₂ : -((k * m : ℕ) : ℤ) ≤ j * m - m := by
      push_cast
      nlinarith [Int.natCast_nonneg m]
    have h₃ : j * m + m ≤ (k * m : ℕ) := by
      push_cast
      nlinarith [Int.natCast_nonneg m]
    have := hfl _ _ _ (hc.shift (j * m) h₂ h₃) (fun s hs ↦ ha _ (by
      simp only [Set.mem_Ico] at hs ⊢; omega)) (by simpa using hj')
    simp only [add_zero] at this
    convert this using 4 <;> ring_nf
  -- once an annulus grows in the direction `u`, it continues to grow
  have hdir (u : ℤ) (hu : |u| = 1) (hu₁ : l * (c 0).norm ≤ ((c (u * m)).norm : ℝ)) :
      l ^ k * (c 0).norm ≤ ((c (u * k * m)).norm : ℝ) := by
    have h₀' : (h : ℝ) ≤ (c 0).norm := by exact_mod_cast h₀
    suffices ∀ j : ℕ, 1 ≤ j → j ≤ k → l * (c (u * (j - 1) * m)).norm ≤ ((c (u * j * m)).norm : ℝ) ∧
        l ^ j * (c 0).norm ≤ ((c (u * j * m)).norm : ℝ) from (this k hk le_rfl).2
    intro j hj
    induction j, hj using Nat.le_induction with
    | base => exact fun _ ↦ by simpa using hu₁
    | succ j hj ih =>
      intro hjk
      obtain ⟨h₁, h₂⟩ := ih (by omega)
      have h₃ : (h : ℝ) ≤ (c (u * j * m)).norm := by
        have : (1 : ℝ) ≤ l ^ j := one_le_pow₀ hl.le
        nlinarith [Nat.cast_nonneg (α := ℝ) (c 0).norm]
      have h₄ := key (u * j) (by rw [abs_mul, hu]; simp; omega) (by exact_mod_cast h₃)
      have h₅ : max ((c ((u * j - 1) * m)).norm : ℝ) (c ((u * j + 1) * m)).norm =
          max ((c (u * (j - 1) * m)).norm : ℝ) (c (u * (j + 1 : ℕ) * m)).norm := by
        obtain rfl | rfl := (abs_eq (by norm_num)).mp hu
        · push_cast; ring_nf
        · rw [max_comm]; push_cast; ring_nf
      rw [h₅] at h₄
      have h₆ : l * (c (u * j * m)).norm ≤ ((c (u * (j + 1 : ℕ) * m)).norm : ℝ) := by
        obtain h₆ | h₆ := le_max_iff.mp h₄
        · have h₇ : ((c (u * j * m)).norm : ℝ) = 0 := by
            have := Nat.cast_nonneg (α := ℝ) (c (u * j * m)).norm
            by_contra h
            have : 0 < ((c (u * j * m)).norm : ℝ) := lt_of_le_of_ne this (Ne.symm h)
            nlinarith
          rw [h₇, mul_zero]
          exact Nat.cast_nonneg _
        · exact h₆
      refine ⟨by push_cast at h₆ ⊢; simpa using h₆, le_trans ?_ h₆⟩
      rw [pow_succ', mul_assoc]
      exact mul_le_mul_of_nonneg_left h₂ (by linarith)
  have h₁ := key 0 (by simpa using hk) (by simpa using h₀)
  simp only [zero_mul, zero_sub, zero_add] at h₁
  obtain h₁ | h₁ := le_max_iff.mp h₁
  · refine le_max_of_le_left ?_
    simpa using hdir (-1) (by simp) h₁
  · refine le_max_of_le_right ?_
    simpa using hdir 1 (by simp) h₁

/-- The flaring hypothesis with the factor `3`. -/
lemma exists_three_mul_le (hfl : ∃ l : ℝ, 1 < l ∧ ∃ m : ℕ, 1 ≤ m ∧ ∀ Q : Finset H, ∃ h : ℕ,
      ∀ ε a c, IsAnnulus φ e m ε a c → (∀ s ∈ Set.Ico (-m : ℤ) m, a s ∈ Q) → h ≤ len 1 (c 0) →
        l * len 1 (c 0) ≤ max (len 1 (c (-m)) : ℝ) (len 1 (c m))) :
    ∃ m : ℕ, 1 ≤ m ∧ ∀ Q : Finset H, ∃ h : ℕ, ∀ ε a c, IsAnnulus φ e m ε a c →
      (∀ s ∈ Set.Ico (-m : ℤ) m, a s ∈ Q) → h ≤ (c 0).norm →
        3 * (c 0).norm ≤ (c (-m)).norm + (c m).norm := by
  obtain ⟨l, hl, m, hm, hfl⟩ := hfl
  simp only [len, inv_one, one_mul] at hfl
  obtain ⟨k, hk⟩ := pow_unbounded_of_one_lt 3 hl
  have hk₁ : 1 ≤ k := by
    by_contra! h
    obtain rfl : k = 0 := by omega
    norm_num at hk
  refine ⟨k * m, Nat.mul_pos hk₁ hm, fun Q ↦ ?_⟩
  obtain ⟨h, hfl⟩ := hfl Q
  refine ⟨h, fun ε a c hc ha h₀ ↦ ?_⟩
  have h₁ := hc.pow_mul_le hl hfl hk₁ ha h₀
  have h₂ : (3 : ℝ) * (c 0).norm ≤ l ^ k * (c 0).norm :=
    mul_le_mul_of_nonneg_right hk.le (Nat.cast_nonneg _)
  have h₃ := h₂.trans (h₁.trans (max_le_add_of_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)))
  exact_mod_cast h₃

variable (φ e) in
/-- A sequence of rows `W 0, …, W m`. The bridge `a s` joins row `s` to row `s + 1`, and `η s` is
the sign of the edge that starts at row `s`. -/
structure IsHalfAnnulus (m : ℕ) (η : ℕ → Bool) (a : ℕ → H) (W : ℕ → FreeGroup ι) : Prop where
  row : ∀ s < m, edge φ e (!η s) (W s) = a s * edge φ e (η (s + 1)) (W (s + 1)) * (a s)⁻¹
  essential : ∀ s < m, η (s + 1) ≠ η s → a s ∉ (edge φ e (!η s)).range

omit [DecidableEq ι] in
private lemma IsHalfAnnulus.ne_one {m : ℕ} {η : ℕ → Bool} {a : ℕ → H} {W : ℕ → FreeGroup ι}
    (h : IsHalfAnnulus φ e m η a W) (h₀ : W 0 ≠ 1) {s : ℕ} (hs : s ≤ m) : W s ≠ 1 := by
  induction s with
  | zero => exact h₀
  | succ s ih =>
    intro h₁
    have h₂ := h.row s hs
    rw [h₁, map_one, mul_one, mul_inv_cancel, map_eq_one_iff _ (edge_injective φ e _)] at h₂
    exact ih (by omega) h₂

omit [DecidableEq ι] in
/-- Two half annuli that start at the two sides of one row form an annulus. -/
lemma IsHalfAnnulus.glue {m : ℕ} {η η' : ℕ → Bool} {a a' : ℕ → H} {W W' : ℕ → FreeGroup ι}
    (h : IsHalfAnnulus φ e m η a W) (h' : IsHalfAnnulus φ e m η' a' W') (hη : η' 0 = !η 0)
    (hW : W' 0 = (W 0)⁻¹) (h₀ : W 0 ≠ 1) :
    IsAnnulus φ e m (fun n ↦ if 0 ≤ n then !η n.toNat else η' (-n).toNat)
      (fun n ↦ if 0 ≤ n then a n.toNat else (a' (-n - 1).toNat)⁻¹)
      (fun n ↦ if 0 ≤ n then W n.toNat else (W' (-n).toNat)⁻¹) := by
  have hcase (n : ℤ) : (∃ s : ℕ, n = s) ∨ ∃ s : ℕ, n = -(s + 1 : ℕ) := by
    obtain hn | hn := le_or_gt 0 n
    · exact .inl ⟨n.toNat, by omega⟩
    · exact .inr ⟨(-n - 1).toNat, by omega⟩
  have hneg (s : ℕ) : ¬(0 : ℤ) ≤ -(s + 1 : ℕ) := by omega
  have e₁ (s : ℕ) : (-(-(s + 1 : ℕ) : ℤ)).toNat = s + 1 := by omega
  have e₂ (s : ℕ) : (-(-(s + 1 : ℕ) : ℤ) - 1).toNat = s := by omega
  have e₃ (s : ℕ) : ((s : ℤ) + 1).toNat = s + 1 := by omega
  -- the row before `-s` on the lower side
  have hη' (s : ℕ) : (if (0 : ℤ) ≤ -(s + 1 : ℕ) + 1 then !η (-(s + 1 : ℕ) + 1 : ℤ).toNat else
      η' (-(-(s + 1 : ℕ) + 1 : ℤ)).toNat) = η' s := by
    cases s with
    | zero => simp [hη]
    | succ s =>
      rw [ite_eq_right (by omega)]
      congr
  have hW' (s : ℕ) : (if (0 : ℤ) ≤ -(s + 1 : ℕ) + 1 then W (-(s + 1 : ℕ) + 1 : ℤ).toNat else
      (W' (-(-(s + 1 : ℕ) + 1 : ℤ)).toNat)⁻¹) = (W' s)⁻¹ := by
    cases s with
    | zero => simp [hW]
    | succ s =>
      rw [ite_eq_right (by omega)]
      congr
  refine ⟨fun n hn ↦ ?_, fun n hn ↦ ?_, fun n hn ↦ ?_⟩ <;>
    simp only [Set.mem_Icc, Set.mem_Ico] at hn <;>
    obtain ⟨s, rfl⟩ | ⟨s, rfl⟩ := hcase n
  · rw [ite_eq_left (by omega)]
    exact h.ne_one h₀ (by omega)
  · rw [ite_eq_right (hneg s), e₁, inv_ne_one]
    exact h'.ne_one (by rwa [hW, inv_ne_one]) (by omega)
  · rw [ite_eq_left (by omega), ite_eq_left (by omega), ite_eq_left (by omega),
      ite_eq_left (by omega), ite_eq_left (by omega), e₃, Int.toNat_natCast, Bool.not_not]
    exact h.row s (by omega)
  · rw [hη', hW', ite_eq_right (hneg s), ite_eq_right (hneg s), ite_eq_right (hneg s), e₁, e₂]
    have := h'.row s (by omega)
    rw [map_inv, map_inv, this]
    group
  · rw [ite_eq_left (by omega), ite_eq_left (by omega), ite_eq_left (by omega), e₃,
      Int.toNat_natCast]
    exact fun h₁ ↦ h.essential s (by omega) fun h₂ ↦ h₁ (by rw [h₂])
  · rw [hη', ite_eq_right (hneg s), ite_eq_right (hneg s), e₁, e₂]
    intro h₁ h₂
    refine h'.essential s (by omega) h₁ ?_
    rw [Bool.eq_not_of_ne h₁] at h₂
    exact inv_mem_iff.mp h₂

end Gersten
