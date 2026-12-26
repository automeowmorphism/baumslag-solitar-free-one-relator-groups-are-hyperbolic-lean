module

public import Gersten.External.Flaring.Faces
import Mathlib.GroupTheory.OrderOfElement
import Mathlib.Tactic.Linarith

/-!
# Integrals over loops

The integral of a Lipschitz cochain over a loop is at most linear in the length of the loop and the
total length of the corridors. The faces are closed paths in cosets of the vertex group, and
the corridors consist of squares of bounded size.
-/

@[expose] public section

open HNNExtension Finset

namespace Gersten

variable {H : Type*} [Group H] {A B : Subgroup H} {φ : A ≃* B} {ι : Type*} [DecidableEq ι]
  {e : FreeGroup ι ≃* A} {D : Type} {S : Set H} {s : Equiv.Perm D}
  {γ : D → HNNExtension H A B φ} {σ : D → Option Bool} {μ : D → D} {c : D → FreeGroup ι}
  {d : H → H → ℕ} {δ M κ R : ℕ} {f r : HNNExtension H A B φ → ℤ}

/-- `f` changes by at most `1` along the stable letter and by at most `d 1 h` along `h`. -/
structure IsLip (d : H → H → ℕ) (f : HNNExtension H A B φ → ℤ) : Prop where
  of_le : ∀ g h, |f (g * of h) - f g| ≤ d 1 h
  stableLetter_le : ∀ g ε, |f (g * stableLetter φ ε) - f g| ≤ 1

/-- The integral over a square of bounded size is bounded. -/
private lemma square_le {X : Type*} {f r : X → ℤ} {K : ℕ} {a b a' b' : X} (h₁ : |f b - f a| ≤ K)
    (h₂ : |f a' - f a| ≤ K) (h₃ : |f b' - f b| ≤ K) (h₁' : |r b - r a| ≤ K)
    (h₂' : |r a' - r a| ≤ K) (h₃' : |r b' - r b| ≤ K) :
    cochain f r a a' - cochain f r b b' ≤
      cochain f r a b - cochain f r a' b' + (8 * K ^ 2 : ℕ) := by
  rw [abs_le] at h₁ h₂ h₃ h₁' h₂' h₃'
  have e₁ : cochain f r a a' - cochain f r b b' - (cochain f r a b - cochain f r a' b') =
      (r a' - r b) * (f b' - f a) + (r b' - r a) * (f b - f a') := by
    simp only [cochain]
    ring
  have k₁ : (r a' - r b) * (f b' - f a) ≤ (2 * K) * (2 * K) := by
    refine (le_abs_self _).trans ?_
    rw [abs_mul]
    exact mul_le_mul (abs_le.mpr ⟨by linarith, by linarith⟩) (abs_le.mpr ⟨by linarith, by linarith⟩)
      (abs_nonneg _) (by positivity)
  have k₂ : (r b' - r a) * (f b - f a') ≤ (2 * K) * (2 * K) := by
    refine (le_abs_self _).trans ?_
    rw [abs_mul]
    exact mul_le_mul (abs_le.mpr ⟨by linarith, by linarith⟩) (abs_le.mpr ⟨by linarith, by linarith⟩)
      (abs_nonneg _) (by positivity)
  push_cast
  linarith

/-- The integral along the side of a corridor. -/
def sideIntegral (e : FreeGroup ι ≃* A) (γ : D → HNNExtension H A B φ) (σ : D → Option Bool)
    (c : D → FreeGroup ι) (f r : HNNExtension H A B φ → ℤ) (x : D) : ℤ :=
  ∑ i ∈ range (c x).norm, cochain f r (side e γ σ c x i) (side e γ σ c x (i + 1))

lemma IsEdgeDist.abs_side_sub_le (hd : IsEdgeDist φ e d δ M κ) (hf : IsLip d f) (x : D) {i : ℕ}
    (hi : i < (c x).norm) : |f (side e γ σ c x (i + 1)) - f (side e γ σ c x i)| ≤ M := by
  have h₁ := (hd.isSides (σ := σ) (c := c) fun _ ↦ 1).step x i hi
  have h₂ := hf.of_le (side e γ σ c x i)
    ((sideMap φ e σ x (pre (c x) i))⁻¹ * sideMap φ e σ x (pre (c x) (i + 1)))
  rw [side', side', one_mul, one_mul, ← hd.mul_left (sideMap φ e σ x (pre (c x) i))⁻¹,
    inv_mul_cancel] at h₁
  rw [side, mul_assoc, ← map_mul, mul_inv_cancel_left] at h₂
  exact h₂.trans (by exact_mod_cast h₁)

/-- Two matched crossings differ from the sides of the corridor by boundedly many squares. -/
private lemma IsPairing.corridor_le (hμ : IsPairing e s γ σ μ c) (h : IsLoop S s γ σ)
    (hd : IsEdgeDist φ e d δ M κ) (hf : IsLip d f) (hr : IsLip d r) (x : D) :
    cochain f r (γ x) (γ (s x)) + cochain f r (γ (μ x)) (γ (s (μ x))) ≤
      (sideIntegral e γ σ c f r x + cochain f r (side e γ σ c x (c x).norm) (γ (s (μ x)))) +
      (sideIntegral e γ σ c f r (μ x) +
        cochain f r (side e γ σ c (μ x) (c (μ x)).norm) (γ (s (μ (μ x))))) +
      (8 * (M + 2) ^ 2 : ℕ) * (c x).norm := by
  have h₀ (x) : side e γ σ c x 0 = γ x := by simp [side]
  match hx : σ x with
  | none =>
    obtain ⟨h₁, h₂⟩ := hμ.of_none x hx
    simp [h₁, h₂, sideIntegral, h₀]
  | some ε =>
    have hend {x ε} (hx : σ x = some ε) : side e γ σ c x (c x).norm = γ (s (μ x)) := by
      rw [(hμ.of_some x ε hx).2, side, pre_norm, sideMap_of_some hx]
    have hself (p) : cochain f r p p = 0 := by simp [cochain]
    have hn : (c (μ x)).norm = (c x).norm := by rw [hμ.apply_mu h, FreeGroup.norm_inv_eq]
    have hflip (i) := hμ.side_mu h hx i
    rw [hend hx, hend (hμ.of_some x ε hx).1, hself, hself, add_zero, add_zero]
    have h₁ : sideIntegral e γ σ c f r (μ x) = -∑ i ∈ range (c x).norm,
        cochain f r (side e γ σ c x i * stableLetter φ ε)
          (side e γ σ c x (i + 1) * stableLetter φ ε) := by
      rw [sideIntegral, hn, ← sum_range_reflect, ← sum_neg_distrib]
      refine sum_congr rfl fun i hi ↦ ?_
      have hi := mem_range.mp hi
      rw [← hflip, ← hflip, ← cochain_symm,
        show (c x).norm - 1 - i = (c x).norm - (i + 1) by omega,
        show (c x).norm - (i + 1) + 1 = (c x).norm - i by omega]
    have h₂ : cochain f r (γ x) (γ (s x)) + cochain f r (γ (μ x)) (γ (s (μ x))) =
        ∑ i ∈ range (c x).norm,
          (cochain f r (side e γ σ c x i) (side e γ σ c x i * stableLetter φ ε) -
            cochain f r (side e γ σ c x (i + 1)) (side e γ σ c x (i + 1) * stableLetter φ ε)) := by
      rw [sum_range_sub' (fun i ↦ cochain f r (side e γ σ c x i)
        (side e γ σ c x i * stableLetter φ ε)), h₀, ← h.of_some x ε hx, ← hflip,
        Nat.sub_self, h₀, hend hx, cochain_symm f r (γ (μ x))]
      ring
    rw [h₁, h₂, sideIntegral, ← sub_eq_add_neg, ← sum_sub_distrib,
      show ((8 * (M + 2) ^ 2 : ℕ) : ℤ) * (c x).norm =
          ∑ _ ∈ range (c x).norm, ((8 * (M + 2) ^ 2 : ℕ) : ℤ) by
        rw [sum_const, card_range, nsmul_eq_mul, mul_comm], ← sum_add_distrib]
    refine sum_le_sum fun i hi ↦ ?_
    have hi := mem_range.mp hi
    have h₃ {f : HNNExtension H A B φ → ℤ} (hf : IsLip d f) (g) :
        |f (g * stableLetter φ ε) - f g| ≤ (M + 2 : ℕ) :=
      (hf.stableLetter_le g ε).trans (by push_cast; omega)
    have h₄ {f : HNNExtension H A B φ → ℤ} (hf : IsLip d f) :
        |f (side e γ σ c x (i + 1)) - f (side e γ σ c x i)| ≤ (M + 2 : ℕ) :=
      (hd.abs_side_sub_le hf x hi).trans (by push_cast; omega)
    exact square_le (h₄ hf) (h₃ hf _) (h₃ hf _) (h₄ hr) (h₃ hr _) (h₃ hr _)

/-- The integral over the faces. -/
private lemma IsPairing.faces_le [Fintype D] (hμ : IsPairing e s γ σ μ c) (h : IsLoop S s γ σ)
    (hd : IsEdgeDist φ e d δ M κ) (hS : ∀ h ∈ S, d 1 h ≤ 1) (hf : IsLip d f) (hr : IsLip d r)
    (hR : 2 * δ ≤ R) (hR₁ : 1 ≤ R) (hRM : M ≤ R) :
    ∑ x, (sideIntegral e γ σ c f r x + cochain f r (side e γ σ c x (c x).norm) (γ (s (μ x)))) ≤
      (98 * R ^ 2 : ℕ) * ((∑ x, (c x).norm + Fintype.card D : ℕ) : ℤ) := by
  let W (x : D) : ℤ :=
    sideIntegral e γ σ c f r x + cochain f r (side e γ σ c x (c x).norm) (γ (s (μ x)))
  let π : Equiv.Perm D := (Function.Involutive.toPerm μ hμ.invol).trans s
  have hπ (x) : π x = s (μ x) := rfl
  have h₀ (x) : side e γ σ c x 0 = γ x := by simp [side]
  -- the path along the face of `x`
  have hpath (x : D) (n : ℕ) : ∃ a, γ ((π ^ n) x) = γ x * of a ∧
      Path d R (fun a b ↦ cochain f r (γ x * of a) (γ x * of b)) 1 a
        (∑ j ∈ range n, ((c ((π ^ j) x)).norm + 1)) (∑ j ∈ range n, W ((π ^ j) x)) := by
    induction n with
    | zero => exact ⟨1, by simp, by simpa using Path.nil _⟩
    | succ n ih =>
      obtain ⟨a, ha, hp⟩ := ih
      rw [sum_range_succ, sum_range_succ, pow_succ', Equiv.Perm.mul_apply, hπ]
      generalize (π ^ n) x = y at *
      obtain ⟨b, hb, hb'⟩ := hμ.face_step h hd hS y
      let p (i : ℕ) : H := a * sideMap φ e σ y (pre (c y) i)
      have hpi (i) : side e γ σ c y i = γ x * of (p i) := by
        rw [side, ha, map_mul, mul_assoc]
      have hp₀ : p 0 = a := by simp [p]
      have h₁ : Path d R (fun a b ↦ cochain f r (γ x * of a) (γ x * of b)) (p 0) (p (c y).norm)
          ((c y).norm - 0) _ := Path.of_segment (Nat.zero_le _) fun i _ hi ↦ by
        refine le_trans ?_ hRM
        have := (hd.isSides (σ := σ) (c := c) fun _ ↦ a).step y i hi
        exact this
      have h₂ : Path d R (fun a b ↦ cochain f r (γ x * of a) (γ x * of b)) (p (c y).norm)
          (p (c y).norm * b) 1 _ := Path.single (by
        rw [hd.dist_mul]; exact hb.trans hR₁)
      rw [h₀, hpi, mul_assoc, ← map_mul] at hb'
      refine ⟨_, hb', ?_⟩
      rw [hp₀] at h₁
      convert hp.trans (h₁.trans h₂) using 2
      simp only [W, sideIntegral, hpi, hb', range_eq_Ico]
  -- every face is closed
  have hface (x : D) : ∑ j ∈ range (orderOf π), W ((π ^ j) x) ≤
      (98 * R ^ 2 : ℕ) * ((∑ j ∈ range (orderOf π), ((c ((π ^ j) x)).norm + 1) : ℕ) : ℤ) := by
    obtain ⟨a, ha, hp⟩ := hpath x (orderOf π)
    rw [pow_orderOf_eq_one, Equiv.Perm.one_apply, left_eq_mul, ← map_one of] at ha
    obtain rfl := of_injective φ ha
    have hlip {f : HNNExtension H A B φ → ℤ} (hf : IsLip d f) (a b : H) :
        |f (γ x * of a) - f (γ x * of b)| ≤ d a b := by
      have := hf.of_le (γ x * of a) (a⁻¹ * b)
      rwa [mul_assoc, ← map_mul, mul_inv_cancel_left, abs_sub_comm, ← hd.mul_left a, mul_one,
        mul_inv_cancel_left] at this
    refine hd.hyp.integral_le hR (fun _ _ ↦ cochain_symm f r _ _) (fun y n I hn hI ↦ ?_) hp
    have := hd.hyp.cochain_le (κ := 1) (f := fun a ↦ f (γ x * of a)) (r := fun a ↦ r (γ x * of a))
      (fun a b ↦ by simpa using hlip hf a b) (hlip hr) hn hI
    simpa using this
  have hsum := sum_le_sum fun x (_ : x ∈ univ) ↦ hface x
  have hinv {N : Type} [AddCommMonoid N] (g : D → N) :
      ∑ x, ∑ j ∈ range (orderOf π), g ((π ^ j) x) = orderOf π • ∑ x, g x := by
    rw [sum_comm]
    simp only [Equiv.sum_comp, sum_const, card_range]
  have h₁ : ∑ x, ((c x).norm + 1) = ∑ x, (c x).norm + Fintype.card D := by simp [sum_add_distrib]
  rw [← mul_sum, ← Nat.cast_sum, hinv W, hinv fun x ↦ (c x).norm + 1, h₁, smul_eq_mul,
    nsmul_eq_mul] at hsum
  refine le_of_mul_le_mul_left (a := (orderOf π : ℤ)) (hsum.trans_eq ?_)
    (by exact_mod_cast orderOf_pos π)
  push_cast
  ring

/-- The integral over a loop is linear in its length, if the corridors are short. -/
theorem IsPairing.integral_le [Fintype D] (hμ : IsPairing e s γ σ μ c) (h : IsLoop S s γ σ)
    (hd : IsEdgeDist φ e d δ M κ) (hS : ∀ h ∈ S, d 1 h ≤ 1) (hf : IsLip d f) (hr : IsLip d r)
    {C : ℕ} (hC : ∑ x, (c x).norm ≤ C * Fintype.card D) :
    ∑ x, cochain f r (γ x) (γ (s x)) ≤
      ((98 * (2 * δ + M + 1) ^ 2 * (C + 1) + 8 * (M + 2) ^ 2 * C) * Fintype.card D : ℕ) := by
  have h₁ := hμ.faces_le h hd hS hf hr (R := 2 * δ + M + 1) (by omega) (by omega) (by omega)
  have h₂ := sum_le_sum fun x (_ : x ∈ univ) ↦ hμ.corridor_le h hd hf hr x
  have h₃ (g : D → ℤ) : ∑ x, g (μ x) = ∑ x, g x :=
    Equiv.sum_comp (Function.Involutive.toPerm μ hμ.invol) g
  simp only [sum_add_distrib (f := fun x ↦ cochain f r (γ x) (γ (s x)))] at h₂
  rw [sum_add_distrib, sum_add_distrib, h₃ fun x ↦ cochain f r (γ x) (γ (s x)),
    h₃ fun x ↦ sideIntegral e γ σ c f r x + cochain f r (side e γ σ c x (c x).norm) (γ (s (μ x))),
    ← mul_sum] at h₂
  have hC' : (∑ x, ((c x).norm : ℤ)) ≤ C * Fintype.card D := by exact_mod_cast hC
  have h₄ := mul_le_mul_of_nonneg_left hC' (by positivity : (0 : ℤ) ≤ (8 * (M + 2) ^ 2 : ℕ))
  have h₅ := mul_le_mul_of_nonneg_left hC'
    (by positivity : (0 : ℤ) ≤ (98 * (2 * δ + M + 1) ^ 2 : ℕ))
  have h₆ : (0 : ℤ) ≤ (8 * (M + 2) ^ 2 : ℕ) * (C * Fintype.card D) := by positivity
  push_cast at h₁ h₂ h₄ h₅ h₆ ⊢
  linarith

end Gersten
