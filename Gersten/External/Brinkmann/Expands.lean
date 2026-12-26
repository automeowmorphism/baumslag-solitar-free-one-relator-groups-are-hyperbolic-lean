module

public import Gersten.External.Brinkmann.Stratum
import Mathlib.Tactic.Ring

/-!
# Two-sided exponential growth

If a power of `α` or its inverse always doubles the length of a long element, then the powers of
`α` or their inverses grow exponentially.
-/

@[expose] public section

namespace Gersten.Brinkmann

variable {F : Type*} [Group F] {α β : MulAut F} {ℓ ℓ' : F → ℕ}

/-- Long elements grow exponentially under the powers of `α` or the inverse powers. -/
def Expands (α : MulAut F) (ℓ : F → ℕ) : Prop :=
  ∃ M, 1 ≤ M ∧ ∃ D, ∀ q w, D ≤ ℓ w →
    2 ^ q * ℓ w ≤ max (ℓ ((α ^ (M * q)) w)) (ℓ ((α ^ (M * q))⁻¹ w))

/-- If the first step doubles the length, then every step does. -/
lemma pow_mul_le {D : ℕ} (hβ : ∀ w, D + 1 ≤ ℓ w → 2 * ℓ w ≤ max (ℓ (β w)) (ℓ (β⁻¹ w))) {w : F}
    (hw : D + 1 ≤ ℓ w) (h : 2 * ℓ w ≤ ℓ (β w)) (q : ℕ) : 2 ^ q * ℓ w ≤ ℓ ((β ^ q) w) := by
  have key : 2 ^ q * ℓ w ≤ ℓ ((β ^ q) w) ∧ 2 * ℓ ((β ^ q) w) ≤ ℓ ((β ^ (q + 1)) w) := by
    induction q with
    | zero => simpa using h
    | succ q ih =>
      obtain ⟨h1, h2⟩ := ih
      have h0 : ℓ w ≤ 2 ^ q * ℓ w := Nat.le_mul_of_pos_left _ (by positivity)
      have h3 := hβ ((β ^ (q + 1)) w) (by omega)
      have h4 : β⁻¹ ((β ^ (q + 1)) w) = (β ^ q) w := by
        rw [pow_succ', MulAut.mul_apply, MulAut.inv_apply_self]
      rw [h4, ← MulAut.mul_apply, ← pow_succ'] at h3
      refine ⟨by rw [pow_succ]; linarith, ?_⟩
      omega
  exact key.1

theorem expands_of_two_mul_le {M D : ℕ} (hM : 1 ≤ M)
    (h : ∀ w, D ≤ ℓ w → 2 * ℓ w ≤ max (ℓ ((α ^ M) w)) (ℓ ((α ^ M)⁻¹ w))) : Expands α ℓ := by
  refine ⟨M, hM, D + 1, fun q w hw ↦ ?_⟩
  rw [pow_mul, ← inv_pow]
  rcases le_max_iff.mp (h w (by omega)) with h1 | h1
  · exact le_max_of_le_left (pow_mul_le (fun w hw ↦ h w (by omega)) hw h1 q)
  · refine le_max_of_le_right (pow_mul_le (β := (α ^ M)⁻¹) (fun w hw ↦ ?_) hw h1 q)
    rw [inv_inv, max_comm]
    exact h w (by omega)

/-- With trivial periodic classes, short elements get long as well. -/
theorem Expands.exists_two_mul_le (h : Expands α ℓ) (hα : IsAtoroidal α)
    (hfin : ∀ n, {w | ℓ w ≤ n}.Finite) (h1 : ℓ 1 = 0) :
    ∃ m, 1 ≤ m ∧ ∀ w, 2 * ℓ w ≤ max (ℓ ((α ^ m) w)) (ℓ ((α ^ m)⁻¹ w)) := by
  obtain ⟨M, hM, D, hD⟩ := h
  -- The images of a short element are distinct.
  have key (w : F) (hw : w ≠ 1) : ∃ N, ∀ m, N ≤ m → 2 * D ≤ ℓ ((α ^ m) w) := by
    have hinj : Function.Injective fun m : ℕ ↦ (α ^ m) w := by
      intro m m' hmm'
      wlog hlt : m < m' generalizing m m'
      · rcases (not_lt.mp hlt).lt_or_eq with h | h
        · exact (this hmm'.symm h).symm
        · exact h.symm
      refine absurd ?_ (hα (m' - m) (by omega) ((α ^ m) w) (by simpa using hw) 1)
      rw [← MulAut.mul_apply, ← pow_add, Nat.sub_add_cancel hlt.le]
      simpa using hmm'.symm
    obtain ⟨N, hN⟩ := ((hfin (2 * D)).preimage hinj.injOn).bddAbove
    exact ⟨N + 1, fun m hm ↦ by
      by_contra! h
      have := hN (Set.mem_preimage.mpr (show ℓ ((α ^ m) w) ≤ 2 * D from h.le))
      omega⟩
  choose! N hN using key
  obtain ⟨B, hB⟩ := ((hfin D).image N).bddAbove
  refine ⟨M * (B + 1), Nat.mul_pos hM (by omega), fun w ↦ ?_⟩
  by_cases hw : w = 1
  · subst hw; simp [h1]
  rcases le_total D (ℓ w) with h | h
  · refine le_trans (Nat.mul_le_mul_right _ ?_) (hD (B + 1) w h)
    calc 2 = 2 ^ 1 := rfl
      _ ≤ _ := Nat.pow_le_pow_right (by omega) (by omega)
  · refine le_max_of_le_left (le_trans (by omega) (hN w hw _ ((hB ⟨w, h, rfl⟩).trans ?_)))
    calc B ≤ 1 * (B + 1) := by omega
      _ ≤ _ := Nat.mul_le_mul_right _ hM

end Gersten.Brinkmann
