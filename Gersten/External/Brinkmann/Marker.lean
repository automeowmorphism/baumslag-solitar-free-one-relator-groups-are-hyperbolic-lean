module

public import Gersten.External.Brinkmann.Turn
import Mathlib.Algebra.Order.Archimedean.Real.Basic
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.GroupTheory.GroupAction.Defs
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Markers

We choose a point `p g` on every edge of positive weight such that `h` sends markers to markers.
-/

@[expose] public section

namespace Gersten.Brinkmann

variable {F V A : Type*} [Group F] [MulAction F V] [MulAction F A] {α : MulAut F} {d : V → V → ℕ}
  {W : V → V → ℝ} {h : V → V} {L : ℝ}

lemma exists_fixed (s : A → A) {K : A → ℝ} {C : ℝ} (h0 : ∀ g, 0 ≤ K g) (hC : ∀ g, K g ≤ C)
    (hL : 1 < L) : ∃ p : A → ℝ, (∀ g, 0 ≤ p g) ∧ (∃ B, ∀ g, p g ≤ B) ∧
      (∀ g, L * p g = K g + p (s g)) ∧
      ∀ φ : A → A, (∀ i g, K (s^[i] (φ g)) = K (s^[i] g)) → ∀ g, p (φ g) = p g := by
  have hL0 : 0 < L := by linarith
  have hr : Summable fun i : ℕ ↦ C * (1 / L) ^ (i + 1) := by
    refine Summable.mul_left _ ((summable_nat_add_iff 1).mpr
      (summable_geometric_of_lt_one (by positivity) ((div_lt_one hL0).mpr hL)))
  have hle (i : ℕ) (g : A) : K (s^[i] g) / L ^ (i + 1) ≤ C * (1 / L) ^ (i + 1) := by
    rw [one_div, inv_pow, ← div_eq_mul_inv]
    exact div_le_div_of_nonneg_right (hC _) (by positivity)
  have h1 (i : ℕ) (g : A) : 0 ≤ K (s^[i] g) / L ^ (i + 1) := div_nonneg (h0 _) (by positivity)
  have hsum (g : A) : Summable fun i : ℕ ↦ K (s^[i] g) / L ^ (i + 1) :=
    Summable.of_nonneg_of_le (h1 · g) (hle · g) hr
  refine ⟨fun g ↦ ∑' i : ℕ, K (s^[i] g) / L ^ (i + 1), fun g ↦ tsum_nonneg (h1 · g),
    ⟨_, fun g ↦ (hsum g).tsum_le_tsum (hle · g) hr⟩, fun g ↦ ?_, fun φ hφ g ↦ by simp only [hφ]⟩
  beta_reduce
  rw [(hsum g).tsum_eq_zero_add, mul_add, ← tsum_mul_left]
  congr 1
  · simp only [Function.iterate_zero, id, zero_add, pow_one]
    field_simp
  · refine tsum_congr fun i ↦ ?_
    rw [Function.iterate_succ_apply, pow_succ L (i + 1)]
    field_simp

/-- A bounded function with `L * q = q ∘ s` vanishes. -/
lemma eq_zero_of_mul_eq (s : A → A) {q : A → ℝ} {B : ℝ} (hB : ∀ g, |q g| ≤ B) (hL : 1 < L)
    (h : ∀ g, L * q g = q (s g)) (g : A) : q g = 0 := by
  have h1 (i : ℕ) (g : A) : L ^ i * |q g| ≤ B := by
    induction i generalizing g with
    | zero => simpa using hB g
    | succ i ih =>
      have h2 := ih (s g)
      rwa [← h, abs_mul, abs_of_pos (by linarith : 0 < L), ← mul_assoc, ← pow_succ] at h2
  by_contra h2
  obtain ⟨i, hi⟩ := pow_unbounded_of_one_lt (B / |q g|) hL
  rw [div_lt_iff₀ (abs_pos.mpr h2)] at hi
  exact hi.not_ge (h1 i g)

namespace IsDirs

variable {org : A → V} {rev D : A → A} (hS : IsDirs α d W h org rev D) (hT : IsTight α d W h L)

include hS

/-- The weight of the edge of a direction. -/
def len (W : V → V → ℝ) (org : A → V) (rev : A → A) (g : A) : ℝ := W (org g) (org (rev g))

lemma free (hT : IsTight α d W h L) (γ : F) (g : A) (h1 : γ • g = g) : γ = 1 :=
  hT.action.free γ (org g) (by rw [← hS.org_smul, h1])

/-- An orientation of the edges in which `g₀` is positive. -/
lemma exists_orientation (hinv : ∀ (γ : F) g, γ • g ≠ rev g) (g₀ : A) :
    ∃ σ : A → Prop, (∀ (γ : F) g, σ (γ • g) ↔ σ g) ∧ (∀ g, σ (rev g) ↔ ¬σ g) ∧ σ g₀ := by
  classical
  let s : Setoid A :=
    { r g g' := ∃ γ : F, γ • g = g' ∨ γ • g = rev g'
      iseqv :=
        { refl g := ⟨1, .inl (one_smul _ _)⟩
          symm {g g'} := fun ⟨γ, h⟩ ↦ ⟨γ⁻¹, by
            rcases h with h | h
            · exact .inl (by rw [← h, inv_smul_smul])
            · exact .inr (by rw [← hS.rev_rev g', ← h, ← hS.rev_smul, inv_smul_smul])⟩
          trans {g g' g''} := fun ⟨γ, h⟩ ⟨δ, h'⟩ ↦ ⟨δ * γ, by
            rcases h with h | h <;> rcases h' with h' | h' <;>
              simp [mul_smul, h, h', ← hS.rev_smul, hS.rev_rev]⟩ } }
  let b (g : A) : A := if Quotient.mk s g = Quotient.mk s g₀ then g₀ else (Quotient.mk s g).out
  have hb (g : A) : ∃ γ : F, γ • b g = g ∨ γ • b g = rev g := by
    by_cases h : Quotient.mk s g = Quotient.mk s g₀
    · simp only [b, h, ite_true]
      exact Quotient.exact h.symm
    · simp only [b, h, ite_false]
      exact Quotient.mk_out g
  have hb1 {g g' : A} (γ : F) (h : γ • g = g' ∨ γ • g = rev g') : b g' = b g := by
    have h1 : s g g' := ⟨γ, h⟩
    simp only [b, Quotient.sound h1]
  refine ⟨fun g ↦ ∃ γ : F, γ • b g = g, fun γ g ↦ ?_, fun g ↦ ?_, 1, by simp [b]⟩
  · beta_reduce
    rw [hb1 γ (.inl rfl)]
    exact ⟨fun ⟨δ, h⟩ ↦ ⟨γ⁻¹ * δ, by rw [mul_smul, h, inv_smul_smul]⟩,
      fun ⟨δ, h⟩ ↦ ⟨γ * δ, by rw [mul_smul, h]⟩⟩
  · beta_reduce
    rw [hb1 (g := g) (g' := rev g) 1 (.inr (by rw [one_smul, hS.rev_rev]))]
    refine ⟨fun ⟨δ, h⟩ ⟨γ, h'⟩ ↦ hinv (δ * γ⁻¹) g ?_, fun h ↦ ?_⟩
    · rw [mul_smul, inv_smul_eq_iff.mpr h'.symm, h]
    · obtain ⟨γ, h1 | h1⟩ := hb g
      · exact absurd ⟨γ, h1⟩ h
      · exact ⟨γ, h1⟩

include hT

lemma D_smul (γ : F) (g : A) : D (γ • g) = α γ • D g := by
  have h1 := hS.first (γ • g)
  obtain ⟨h2, h3, h4⟩ := hS.first g
  refine hS.eq_of_first hT ⟨h1.2.1, h1.2.2⟩ h1.1 ⟨?_, ?_⟩ ?_ <;>
    simpa only [hS.org_smul, hS.rev_smul, hT.smul, hT.inv, Btw, hT.action.dist_smul]

lemma len_smul (γ : F) (g : A) : len W org rev (γ • g) = len W org rev g := by
  simp only [len, hS.rev_smul, hS.org_smul, hT.inv]

lemma len_rev (g : A) : len W org rev (rev g) = len W org rev g := by
  simp only [len, hS.rev_rev, hT.symm (org (rev g))]

omit hT in
lemma first' (g : A) : OnSeg d org rev (D g) (h (org g)) (h (org (rev g))) := (hS.first g).2

/-- The last direction on the image of `g`. -/
lemma last (g : A) : OnSeg d org rev (rev (D (rev g))) (h (org g)) (h (org (rev g))) := by
  have h1 := hS.onSeg_rev hT.dist (hS.first' (rev g))
  rwa [hS.rev_rev] at h1

lemma len_D_le (g : A) : len W org rev (D g) ≤ L * len W org rev g := by
  have h1 := le_of_onSeg hT (hS.first' g)
  rw [hT.tight _ _ (hS.edge g).1] at h1
  have := hT.nonneg (h (org g)) (org (D g))
  have := hT.nonneg (org (rev (D g))) (h (org (rev g)))
  unfold len; linarith

/-- The image of `g` is one edge, or the first and the last edges are different. -/
lemma D_eq_or (g : A) : D g = rev (D (rev g)) ∨
    len W org rev (D g) + len W org rev (D (rev g)) ≤ L * len W org rev g := by
  refine (hS.eq_or_onSeg hT (hS.first' g) (hS.first g).1 (hS.last hT g)).imp_right fun h1 ↦ ?_
  have h2 := le_of_onSeg hT h1
  have h3 := le_of_onSeg hT (hS.first' g)
  rw [hT.tight _ _ (hS.edge g).1] at h3
  have h4 := hS.len_rev hT (D (rev g))
  have := hT.nonneg (h (org g)) (org (D g))
  have := hT.nonneg (org (rev (D g))) (org (rev (D (rev g))))
  have := hT.nonneg (org (rev (rev (D (rev g))))) (h (org (rev g)))
  unfold len at *; linarith

/-- The image of some iterate has two positive edges. -/
lemma exists_len_ne (hL : 1 < L) (t : A) (k : ℕ) :
    ∃ n, k ≤ n ∧ len W org rev (D (D^[n] t)) ≠ L * len W org rev (D^[n] t) := by
  by_contra! hno
  have h1 (j : ℕ) : len W org rev (D^[k + j] t) = L ^ j * len W org rev (D^[k] t) := by
    induction j with
    | zero => simp
    | succ j ih =>
      rw [← add_assoc, Function.iterate_succ_apply', hno _ (Nat.le_add_right k j), ih]; ring
  obtain ⟨C, hC⟩ := hT.bounded
  have h2 : 0 < len W org rev (D^[k] t) := hS.pos hT _
  obtain ⟨j, hj⟩ := pow_unbounded_of_one_lt (C / len W org rev (D^[k] t)) hL
  rw [div_lt_iff₀ h2, ← h1] at hj
  exact hj.not_ge (hC _ _ (hS.edge _).1)

omit hS hT in
/-- Every edge gets a marker `p`. The marker of `g` goes to the marker of `s g`. -/
structure IsMarker (α : MulAut F) (W : V → V → ℝ) (L : ℝ) (org : A → V) (rev D : A → A)
    (σ : A → Prop) (s : A → A) (p : A → ℝ) : Prop where
  or_rev g : σ g ∨ σ (rev g)
  s_smul (γ : F) g : s (γ • g) = α γ • s g
  s_rev g : s (rev g) = rev (s g)
  s_neg g : ¬σ g → s g = D g
  s_pos g : σ g → s g = rev (D (rev g))
  nonneg g : 0 ≤ p g
  p_smul (γ : F) g : p (γ • g) = p g
  add_rev g : p g + p (rev g) = len W org rev g
  mul_neg g : ¬σ g → L * p g = p (D g)
  mul_pos g : σ g → L * p g = L * len W org rev g - len W org rev (s g) + p (s g)

theorem exists_isMarker (hinv : ∀ (γ : F) g, γ • g ≠ rev g) (hL : 1 < L) (t : A) (k : ℕ) :
    ∃ n σ s p, k ≤ n ∧ IsMarker α W L org rev D σ s p ∧ 0 < p (D^[n] t) := by
  classical
  obtain ⟨n, hn, hne⟩ := hS.exists_len_ne hT hL t k
  set g₀ := D^[n] t
  obtain ⟨σ, hσ, hσ', hσ₀⟩ := hS.exists_orientation hinv g₀
  let s (g : A) : A := if σ g then rev (D (rev g)) else D g
  have hs1 (g : A) (h : σ g) : s g = rev (D (rev g)) := ite_eq_left h
  have hs0 (g : A) (h : ¬σ g) : s g = D g := ite_eq_right h
  have hs (γ : F) (g : A) : s (γ • g) = α γ • s g := by
    by_cases h : σ g
    · rw [hs1 g h, hs1 _ ((hσ γ g).mpr h), hS.rev_smul, hS.D_smul hT, hS.rev_smul]
    · rw [hs0 g h, hs0 _ fun h' ↦ h ((hσ γ g).mp h'), hS.D_smul hT]
  have hsrev (g : A) : s (rev g) = rev (s g) := by
    by_cases h : σ g
    · rw [hs1 g h, hs0 _ fun h' ↦ (hσ' g).mp h' h, hS.rev_rev]
    · rw [hs0 g h, hs1 _ ((hσ' g).mpr h), hS.rev_rev]
  let c := len W org rev
  let K (g : A) : ℝ := if σ g then L * c g - c (s g) else 0
  have hK1 (g : A) (h : σ g) : K g = L * c g - c (s g) := ite_eq_left h
  have hK0 (g : A) (h : ¬σ g) : K g = 0 := ite_eq_right h
  have hcs (g : A) : c (s g) ≤ L * c g := by
    by_cases h : σ g
    · rw [hs1 g h]
      exact (hS.len_rev hT _).trans_le ((hS.len_D_le hT _).trans_eq (by rw [hS.len_rev hT]))
    · rw [hs0 g h]; exact hS.len_D_le hT g
  have hc (g : A) : 0 < c g := hS.pos hT g
  obtain ⟨C, hC⟩ := hT.bounded
  have hcC (g : A) : c g ≤ C := hC _ _ (hS.edge g).1
  have hKC (g : A) : K g ≤ L * C := by
    by_cases h : σ g
    · rw [hK1 g h]
      have := hc (s g); have := mul_le_mul_of_nonneg_left (hcC g) (by linarith : 0 ≤ L)
      linarith
    · rw [hK0 g h]
      exact mul_nonneg (by linarith) ((hc g).le.trans (hcC g))
  obtain ⟨p, hp0, ⟨B, hB⟩, hp, hpφ⟩ := exists_fixed s (K := K) (C := L * C) (fun g ↦ by
    by_cases h : σ g
    · rw [hK1 g h]; linarith [hcs g]
    · rw [hK0 g h]) hKC hL
  have hKs (γ : F) (g : A) : K (γ • g) = K g := by
    by_cases h : σ g
    · rw [hK1 g h, hK1 _ ((hσ γ g).mpr h), hs]
      simp only [c, hS.len_smul hT]
    · rw [hK0 g h, hK0 _ fun h' ↦ h ((hσ γ g).mp h')]
  have hps (γ : F) (g : A) : p (γ • g) = p g := by
    refine hpφ (γ • ·) (fun i g ↦ ?_) g
    have h1 : ∃ δ : F, s^[i] (γ • g) = δ • s^[i] g := by
      induction i with
      | zero => exact ⟨γ, rfl⟩
      | succ i ih =>
        obtain ⟨δ, hδ⟩ := ih
        exact ⟨α δ, by rw [Function.iterate_succ_apply', hδ, hs, Function.iterate_succ_apply']⟩
    obtain ⟨δ, hδ⟩ := h1
    rw [hδ, hKs]
  have hadd (g : A) : p g + p (rev g) = c g := by
    have h1 := eq_zero_of_mul_eq s (q := fun g ↦ p g + p (rev g) - c g) (B := 2 * B + C)
      (fun g ↦ by
        have := hp0 g; have := hp0 (rev g); have := hB g; have := hB (rev g); have := hc g
        have := hcC g
        rw [abs_le]; constructor <;> linarith) hL (fun g ↦ by
        have h2 := hp g; have h3 := hp (rev g)
        have h4 : K g + K (rev g) = L * c g - c (s g) := by
          by_cases h : σ g
          · rw [hK1 g h, hK0 _ fun h' ↦ (hσ' g).mp h' h, add_zero]
          · rw [hK0 g h, hK1 _ ((hσ' g).mpr h), hsrev]
            simp only [c, hS.len_rev hT, zero_add]
        rw [hsrev] at h3
        linarith) g
    linarith
  refine ⟨n, σ, s, p, hn, ⟨fun g ↦ ?_, hs, hsrev, hs0, hs1, hp0, hps, hadd, fun g h ↦ ?_,
    fun g h ↦ ?_⟩, ?_⟩
  · rw [hσ']; exact em _
  · rw [hp, hK0 g h, hs0 g h, zero_add]
  · rw [hp, hK1 g h]
  · have h1 := hp g₀
    have h2 : 0 < K g₀ := by
      rw [hK1 g₀ hσ₀, sub_pos]
      refine (hcs g₀).lt_of_ne fun h3 ↦ ?_
      have h4 : c (s g₀) = c (D (rev g₀)) := by rw [hs1 g₀ hσ₀]; exact hS.len_rev hT _
      rcases hS.D_eq_or hT g₀ with h5 | h5
      · exact hne (by rw [h5, ← hs1 g₀ hσ₀]; exact h3)
      · have := hc (D g₀)
        simp only [c] at *
        linarith
    have h3 := hp0 (s g₀)
    exact pos_of_mul_pos_right (a := L) (by linarith) (by linarith)

end IsDirs

end Gersten.Brinkmann
