module

public import Gersten.External.Quasiconvex.Ladder
import Mathlib.Algebra.Group.Pointwise.Set.Finite

/-!
# Pulling back close segments

Suppose that `g` takes the edges `e (i + s) * F`, `s ≤ J`, to `e (i' + s) * F`. A long segment of
row `i + J` that `g` takes near row `i' + J` lies above a segment of row `i` that `g` takes near row
`i'`.
The length of this segment grows exponentially in `J`, since rows contract.
-/

@[expose] public section

namespace Gersten

variable {ι G : Type*} [DecidableEq ι] [Group G]

/-- The element `g` takes both ends of a segment of row `i` of length at least `l` to points that
are `C`-close to row `i'`. -/
def Follows (f : FreeGroup ι →* G) (e : ℕ → G) (x : ℕ → ℤ → FreeGroup ι) (C : ℕ) (g : G)
    (i i' l : ℕ) : Prop :=
  ∃ a b a' b', (∃ y, len 1 y ≤ C ∧ g * pt f e x i a * f y = pt f e x i' a') ∧
    (∃ y, len 1 y ≤ C ∧ g * pt f e x i b * f y = pt f e x i' b') ∧ l ≤ len (x i a) (x i b)

variable {f : FreeGroup ι →* G} {S : Set G} {C₁ C₂ : ℕ} {n : ℕ → ℕ} {e : ℕ → G}
  {x : ℕ → ℤ → FreeGroup ι}

/-- Points of two rows are close if they are close in the tree of the edge group. -/
lemma exists_len_iff (hf : Function.Injective f) {g : G} {i i' : ℕ} {h : FreeGroup ι}
    (hg : g * e i = e i' * f h) {C : ℕ} {a a' : ℤ} :
    (∃ y, len 1 y ≤ C ∧ g * pt f e x i a * f y = pt f e x i' a') ↔
      len (h * x i a) (x i' a') ≤ C := by
  have key (y) : g * pt f e x i a * f y = pt f e x i' a' ↔ y = (h * x i a)⁻¹ * x i' a' := by
    rw [pt, ← mul_assoc, hg, pt, mul_assoc, mul_assoc, mul_right_inj, ← map_mul, ← map_mul,
      hf.eq_iff, eq_inv_mul_iff_mul_eq, mul_assoc]
  simp only [key, exists_eq_right]
  rw [← len_mul_left (h * x i a), mul_one, mul_inv_cancel_left]

variable [Finite ι]

private lemma IsLadder.exists_follows (hL : IsLadder f S C₁ C₂ n e x) (hS : S.Finite)
    (hf : Function.Injective f) : ∃ m, 0 < m ∧ ∃ r, 0 < r ∧ ∀ g i i' l,
      ((g * e i : G) : G ⧸ f.range) = e i' → r ≤ l → Follows f e x C₂ g (i + m) (i' + m) l →
        Follows f e x C₂ g i i' (2 * l) := by
  obtain ⟨m, hm, hm'⟩ := hL.exists_four_mul_le
  obtain ⟨P, hP, hP'⟩ := hL.exists_finite hS m
  obtain ⟨R, hR⟩ : ∃ R, ∀ σ ∈ P, ∀ σ' ∈ P, ∀ y z, len 1 y ≤ C₂ → f z = σ * f y * σ'⁻¹ →
      len 1 z ≤ R := by
    have h : (f ⁻¹' Set.image2 (fun σ w ↦ σ * w) P
        (Set.image2 (fun y σ' ↦ f y * σ'⁻¹) {y | len 1 y ≤ C₂} P)).Finite :=
      (hP.image2 _ ((finite_setOf_len_le 1 C₂).image2 _ hP)).preimage hf.injOn
    obtain ⟨R, hR⟩ := (h.image fun z ↦ len 1 z).bddAbove
    exact ⟨R, fun σ hσ σ' hσ' y z hy hz ↦
      hR ⟨z, ⟨σ, hσ, _, ⟨y, hy, σ', hσ', rfl⟩, by simp [hz, mul_assoc]⟩, rfl⟩⟩
  refine ⟨m, hm, 2 * (C₁ + 1) + (R + 1 + C₂) + 1, by omega, fun g i i' l hg hl ↦ ?_⟩
  rintro ⟨a, b, a', b', ha, hb, hab⟩
  obtain ⟨h, hg⟩ : ∃ h, g * e i = e i' * f h := by
    obtain ⟨h, hh⟩ := QuotientGroup.eq.mp hg.symm
    exact ⟨h, by simp [hh]⟩
  have key {a a' : ℤ} (ha : ∃ y, len 1 y ≤ C₂ ∧
      g * pt f e x (i + m) a * f y = pt f e x (i' + m) a') : len (h * x i a) (x i' a') ≤ R := by
    obtain ⟨y, hy, hy'⟩ := ha
    refine (exists_len_iff hf hg).mp ⟨(h * x i a)⁻¹ * x i' a', ?_, ?_⟩
    · refine hR _ (hP' m le_rfl i a) _ (hP' m le_rfl i' a') y _ hy ?_
      rw [← hy', map_mul, map_inv, map_mul]
      simp only [mul_inv_rev, inv_inv, ← mul_assoc, pt] at hy' ⊢
      rw [eq_mul_inv_iff_mul_eq.mpr hg] at hy' ⊢
      simp [mul_assoc]
    · rw [pt, ← mul_assoc g, hg, pt]
      simp [mul_assoc]
  have h₁ := hm' i a b
  obtain ⟨c, d, hcd, h₂, h₃⟩ := ((hL.row i).smul h).trim (hL.row i') (key ha) (key hb)
    (by simp only [len_mul_left]; omega)
  simp only [len_mul_left] at h₃
  obtain ⟨c', hc'⟩ := h₂ c le_rfl hcd
  obtain ⟨d', hd'⟩ := h₂ d hcd le_rfl
  exact ⟨c, d, c', d', (exists_len_iff hf hg).mpr hc', (exists_len_iff hf hg).mpr hd', by omega⟩

/-- Pulling back close segments over many rows. -/
lemma IsLadder.exists_pull (hL : IsLadder f S C₁ C₂ n e x) (hS : S.Finite)
    (hf : Function.Injective f) : ∃ m r, 0 < r ∧ ∀ T g i i',
      (∀ s ≤ m * T, ((g * e (i + s) : G) : G ⧸ f.range) = e (i' + s)) →
        Follows f e x C₂ g (i + m * T) (i' + m * T) r → Follows f e x C₂ g i i' (2 ^ T) := by
  obtain ⟨m, -, r, hr, h⟩ := hL.exists_follows hS hf
  refine ⟨m, r, hr, fun T g i i' hg hF ↦ ?_⟩
  suffices ∀ T l, r ≤ l → (∀ s ≤ m * T, ((g * e (i + s) : G) : G ⧸ f.range) = e (i' + s)) →
      Follows f e x C₂ g (i + m * T) (i' + m * T) l → Follows f e x C₂ g i i' (2 ^ T * l) by
    obtain ⟨a, b, a', b', h₁, h₂, h₃⟩ := this T r le_rfl hg hF
    exact ⟨a, b, a', b', h₁, h₂, le_trans (Nat.le_mul_of_pos_right _ hr) h₃⟩
  clear hg hF T
  intro T
  induction T with
  | zero => simp
  | succ T ih =>
    intro l hl hg hF
    rw [pow_succ, mul_assoc]
    rw [Nat.mul_succ] at hg hF
    exact ih (2 * l) (by omega) (fun s hs ↦ hg s (by omega))
      (h g _ _ l (hg _ (by omega)) hl (by simpa only [add_assoc] using hF))

end Gersten
