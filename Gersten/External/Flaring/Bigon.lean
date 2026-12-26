module

public import Gersten.External.Flaring.Tight
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Bigons

Two sides whose endpoints are close, in opposite order, stay close along a monotone map.
-/

public section

namespace Gersten

variable {X : Type*} {d : X → X → ℕ} {δ M κ ρ c : ℕ} {D : Type} {len : D → ℕ} {y : D → ℕ → X}

lemma IsSides.dist_le (hd : IsHypDist d δ) (hy : IsSides d M κ len y) {e : D} {i j : ℕ}
    (hij : i ≤ j) (hj : j ≤ len e) : d (y e i) (y e j) ≤ M * (j - i) := by
  induction j, hij using Nat.le_induction with
  | base => rw [(hd.eq_zero _ _).mpr rfl]; omega
  | succ j hij ih =>
    have := hd.triangle (y e i) (y e j) (y e (j + 1))
    have := hy.step e j hj
    have := ih (by omega)
    rw [show j + 1 - i = j - i + 1 by omega, mul_add]
    omega

/-- Two sides whose ends are close in opposite order are close along an antitone map. -/
lemma TightBound.exists_antitone (hT : TightBound d M κ ρ c) (hd : IsHypDist d δ)
    (hy : IsSides d M κ len y) {e e' : D} (hne : e ≠ e') {a b a' b' : ℕ} (hab : a ≤ b)
    (hb : b ≤ len e) (hab' : a' ≤ b') (hb' : b' ≤ len e') (h₁ : d (y e a) (y e' b') ≤ ρ)
    (h₂ : d (y e b) (y e' a') ≤ ρ) :
    ∃ g : ℕ → ℕ, (∀ i j, a ≤ i → i ≤ j → j ≤ b → g j ≤ g i) ∧ ∀ i, a ≤ i → i ≤ b →
      a' ≤ g i ∧ g i ≤ b' ∧ d (y e i) (y e' (g i)) ≤ ρ + M * (2 * c) := by
  classical
  induction hn : b - a + (b' - a') using Nat.strong_induction_on generalizing a b a' b' with
  | _ n ih => ?_
  by_cases h : ∃ i j, a ≤ i ∧ i ≤ b ∧ a' ≤ j ∧ j ≤ b' ∧ d (y e i) (y e' j) ≤ ρ ∧
      (a < i ∧ i < b ∨ a' < j ∧ j < b')
  · obtain ⟨i, j, hai, hib, haj, hjb, hij, h⟩ := h
    obtain ⟨g, hg, hg'⟩ := ih _ (by omega) hai (by omega) hjb hb' h₁ hij rfl
    obtain ⟨k, hk, hk'⟩ := ih _ (by omega) hib hb haj (by omega) hij h₂ rfl
    refine ⟨fun x ↦ if x ≤ i then g x else k x, fun x z hx hxz hz ↦ ?_, fun x hx hxb ↦ ?_⟩
    · dsimp only
      split_ifs with h₃ h₄ h₄
      · exact hg x z hx hxz h₃
      · omega
      · exact (hk' z (by omega) hz).2.1.trans (hg' x hx h₄).1
      · exact hk x z (by omega) hxz hz
    · dsimp only
      split_ifs with h₃
      · have := hg' x hx h₃
        exact ⟨by omega, this.2⟩
      · have := hk' x (by omega) hxb
        exact ⟨this.1, by omega, this.2.2⟩
  · push Not at h
    have := hT D len y hy [e, e'] (fun x ↦ if x = e then a else a')
      (fun x ↦ if x = e then b else b') (by simp [hab, hb, hab', hb', hne.symm])
      (by simpa [IsCyc, Corner, hne.symm, hd.comm (y e' b')] using ⟨h₂, h₁⟩) (by
        simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]
        refine ⟨⟨fun h ↦ absurd rfl h, fun _ i j h₃ h₄ h₅ h₆ ↦ ?_⟩,
          fun _ i j h₃ h₄ h₅ h₆ ↦ ?_, fun h ↦ absurd rfl h⟩
        · simp only [ite_true, hne.symm, ite_false] at h₃ h₄ h₅ h₆
          by_contra! h'
          have := (h i j h₃.le h₄.le h₅ h₆ h').1 h₃
          omega
        · simp only [ite_true, hne.symm, ite_false] at h₃ h₄ h₅ h₆
          by_contra! h'
          rw [hd.comm] at h'
          have := (h j i h₅ h₆ h₃.le h₄.le h').2 h₃
          omega)
    simp only [List.map_cons, ite_true, hne.symm, ite_false, List.map_nil, List.sum_cons,
      List.sum_nil, List.length_cons, List.length_nil] at this
    refine ⟨fun _ ↦ a', fun _ _ _ _ _ ↦ le_rfl, fun i hi hib ↦ ⟨le_rfl, hab', ?_⟩⟩
    have h₃ := hd.triangle (y e i) (y e b) (y e' a')
    have h₄ := hy.dist_le hd hib hb
    have h₅ : M * (b - i) ≤ M * (2 * c) := Nat.mul_le_mul_left _ (by omega)
    dsimp only
    omega

end Gersten
