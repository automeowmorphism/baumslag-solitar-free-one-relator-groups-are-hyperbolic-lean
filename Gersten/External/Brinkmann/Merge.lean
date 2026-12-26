module

public import Gersten.External.Brinkmann.Rep

/-!
# Merging two types

Suppose that only two edges leave a fiber with trivial stabilizer. We push the fiber along one of
them, and this edge becomes a zero edge.
-/

@[expose] public section

namespace Gersten.Brinkmann

variable {F V ι : Type*} [Group F] [MulAction F V] {d : V → V → ℕ} {n : ι → V → V → ℕ}
  {N : ι → ι → ℕ} {α : MulAut F} {h : V → V}

/-- No edge of a positive type lies between `x` and `y`. -/
def SameFiber (n : ι → V → V → ℕ) (x y : V) : Prop := ∀ i, n i x y = 0

namespace IsRep

variable (hR : IsRep α d n N h) {x y z : V}

include hR

lemma sameFiber_refl (x : V) : SameFiber n x x := fun i ↦ (hR.count i).self hR.dist x

lemma sameFiber_symm (hxy : SameFiber n x y) : SameFiber n y x := fun i ↦
  ((hR.count i).comm y x).trans (hxy i)

lemma sameFiber_trans (hxy : SameFiber n x y) (hyz : SameFiber n y z) :
    SameFiber n x z := fun i ↦ by
  have := (hR.count i).triangle hR.dist x y z; have := hxy i; have := hyz i; omega

lemma sameFiber_smul (γ : F) : SameFiber n (γ • x) (γ • y) ↔ SameFiber n x y :=
  forall_congr' fun i ↦ by rw [(hR.count i).smul]

lemma sameFiber_map (hxy : SameFiber n x y) : SameFiber n (h x) (h y) := by
  have hd := hR.dist
  induction hm : d x y generalizing x with
  | zero => rw [(hd.eq_zero_iff x y).mp hm]; exact hR.sameFiber_refl _
  | succ m ih =>
    obtain ⟨z, h1, h2⟩ := hd.exists_step x y fun h ↦ by rw [h, hd.self] at hm; omega
    have h3 (i : ι) := (hR.count i).add _ _ _ h2
    exact hR.sameFiber_trans (hR.zero x z h1 fun i ↦ by have := h3 i; have := hxy i; omega)
      (ih (fun i ↦ by have := h3 i; have := hxy i; omega) (by unfold Btw at h2; omega))

theorem exists_merge {y₀ y₁ y₂ a b : V} {e₁ e₂ : ι} (h1 : d y₁ a = 1) (h1' : n e₁ y₁ a ≠ 0)
    (h2 : d y₂ b = 1) (h2' : n e₂ y₂ b ≠ 0) (hy₁ : SameFiber n y₀ y₁) (hy₂ : SameFiber n y₀ y₂)
    (hne : e₁ ≠ e₂) (htriv : ∀ γ : F, SameFiber n y₀ (γ • y₀) → γ = 1)
    (hall : ∀ i y z, SameFiber n y₀ y → d y z = 1 → n i y z ≠ 0 →
      (y = y₁ ∧ z = a) ∨ (y = y₂ ∧ z = b))
    (hinv : ∀ (γ : F) x y, d x y = 1 → γ • x = y → γ • y ≠ x) (hess : IsEssential F n e₁) :
    ∃ (N' : ({e₂}ᶜ : Set ι) → ({e₂}ᶜ : Set ι) → ℕ) (h' : V → V),
      IsRep α d (fun i : ({e₂}ᶜ : Set ι) ↦ n i) N' h' ∧
        ∀ i j, N' i j ≤ N i j + N i e₂ ∧ ((j : ι) ≠ e₁ → N' i j ≤ N i j) := by
  classical
  have hd := hR.dist
  have hF := hR.action
  have ha (γ : F) : ¬SameFiber n y₀ (γ • a) := fun h ↦ by
    have h3 : d (γ • a) (γ • y₁) = 1 := by rw [hF.dist_smul, hd.comm, h1]
    have h4 : n e₁ (γ • a) (γ • y₁) ≠ 0 := by rwa [(hR.count e₁).smul, (hR.count e₁).comm]
    rcases hall e₁ _ _ h h3 h4 with ⟨h5, h6⟩ | ⟨h5, h6⟩
    · exact hinv γ y₁ a h1 h6 h5
    · exact hne (hR.disjoint _ _ _ _ h2 (h5 ▸ h6 ▸ h4) h2')
  have hb (γ : F) : ¬SameFiber n y₀ (γ • b) := fun h ↦ by
    have h3 : d (γ • b) (γ • y₂) = 1 := by rw [hF.dist_smul, hd.comm, h2]
    have h4 : n e₂ (γ • b) (γ • y₂) ≠ 0 := by rwa [(hR.count e₂).smul, (hR.count e₂).comm]
    rcases hall e₂ _ _ h h3 h4 with ⟨h5, h6⟩ | ⟨h5, h6⟩
    · exact hne (hR.disjoint _ _ _ _ h1 h1' (h5 ▸ h6 ▸ h4))
    · exact hinv γ y₂ b h2 h6 h5
  -- Push the fiber of `y₀` to `b`.
  let s (x : V) : V := if h : ∃ γ : F, SameFiber n y₀ (γ • x) then h.choose⁻¹ • b else x
  have hs1 (x : V) (γ : F) (hx : SameFiber n y₀ (γ • x)) : s x = γ⁻¹ • b := by
    have h : ∃ γ : F, SameFiber n y₀ (γ • x) := ⟨γ, hx⟩
    have h3 := h.choose_spec
    simp only [s, dite_eq_left h]
    set δ := h.choose
    have h4 : δ * γ⁻¹ = 1 := htriv _ (hR.sameFiber_trans h3 (hR.sameFiber_symm (by
      have := (hR.sameFiber_smul (δ * γ⁻¹)).mpr hx
      rwa [smul_smul, inv_mul_cancel_right] at this)))
    rw [mul_inv_eq_one.mp h4]
  have hs2 (x : V) (hx : ∀ γ : F, ¬SameFiber n y₀ (γ • x)) : s x = x :=
    dite_eq_right fun ⟨γ, hγ⟩ ↦ hx γ hγ
  have hs3 (δ : F) (x : V) : s (δ • x) = δ • s x := by
    by_cases h : ∃ γ : F, SameFiber n y₀ (γ • x)
    · obtain ⟨γ, hγ⟩ := h
      rw [hs1 x γ hγ, hs1 (δ • x) (γ * δ⁻¹) (by rwa [smul_smul, inv_mul_cancel_right]),
        smul_smul, mul_inv_rev, inv_inv]
    · push Not at h
      rw [hs2 x h, hs2 _ fun γ hγ ↦ h (γ * δ) (by rwa [mul_smul])]
  have hs4 (i : ι) (hi : i ≠ e₂) (x : V) : n i x (s x) = 0 := by
    by_cases h : ∃ γ : F, SameFiber n y₀ (γ • x)
    · obtain ⟨γ, hγ⟩ := h
      rw [hs1 x γ hγ, ← (hR.count i).smul γ, smul_inv_smul]
      have h3 : n i y₂ b = 0 := by
        by_contra h3; exact hi (hR.disjoint _ _ _ _ h2 h3 h2')
      have := hR.sameFiber_trans (hR.sameFiber_symm hγ) hy₂ i
      have := (hR.count i).triangle hd (γ • x) y₂ b
      omega
    · push Not at h
      rw [hs2 x h, (hR.count i).self hd]
  have hs5 (i : ι) (hi : i ≠ e₂) (x y : V) : n i (s x) (s y) = n i x y := by
    have := hs4 i hi x; have := hs4 i hi y
    have := (hR.count i).triangle hd (s x) x (s y); have := (hR.count i).triangle hd x y (s y)
    have := (hR.count i).triangle hd x (s x) y; have := (hR.count i).triangle hd (s x) (s y) y
    have := (hR.count i).comm x (s x); have := (hR.count i).comm y (s y)
    omega
  have hsb : s b = b := hs2 b hb
  have hsa : s a = a := hs2 a ha
  have hsy₁ : s y₁ = b := by simpa using hs1 y₁ 1 (by simpa using hy₁)
  have hsy₂ : s y₂ = b := by simpa using hs1 y₂ 1 (by simpa using hy₂)
  -- An edge of another type does not meet the fiber of `y₀`.
  have hoff (j : ι) (x y : V) (hxy : d x y = 1) (hj : n j x y ≠ 0) (h3 : j ≠ e₁) (h4 : j ≠ e₂) :
      s x = x := hs2 x fun γ hγ ↦ by
    have h5 : d (γ • x) (γ • y) = 1 := (hF.dist_smul γ x y).trans hxy
    have h6 : n j (γ • x) (γ • y) ≠ 0 := by rwa [(hR.count j).smul]
    rcases hall j _ _ hγ h5 h6 with ⟨h7, h8⟩ | ⟨h7, h8⟩
    · exact h3 (hR.disjoint _ _ _ _ h1 (h7 ▸ h8 ▸ h6) h1')
    · exact h4 (hR.disjoint _ _ _ _ h2 (h7 ▸ h8 ▸ h6) h2')
  have hoff' (j : ι) (x y : V) (hxy : d x y = 1) (hj : n j x y ≠ 0) (h3 : j ≠ e₁) (h4 : j ≠ e₂) :
      s x = x ∧ s y = y := ⟨hoff j x y hxy hj h3 h4, hoff j y x (hd.comm x y ▸ hxy)
    ((hR.count j).comm x y ▸ hj) h3 h4⟩
  choose u w huw huw' using hR.exists_edge
  have hmat (i j : ι) (hi : i ≠ e₂) (hj : j ≠ e₂) (x y : V) (hxy : d x y = 1)
      (hj' : n j x y ≠ 0) : n i (h (s x)) (h (s y)) = n i (h (s (u j))) (h (s (w j))) := by
    obtain ⟨γ, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩⟩ := hR.orbit j (u j) (w j) x y (huw j) hxy (huw' j) hj'
    · simp only [hs3, hR.smul, (hR.count i).smul]
    · simp only [hs3, hR.smul, (hR.count i).smul]
      exact (hR.count i).comm _ _
  refine ⟨fun i j ↦ n i (h (s (u j))) (h (s (w j))), fun x ↦ s (h (s x)),
    ⟨hd, hF, fun i ↦ hR.count i, fun x y i j h1 h2 h3 ↦
      Subtype.ext (hR.disjoint x y i j h1 h2 h3), fun i ↦ hR.orbit i, fun i ↦ hR.exists_edge i,
      fun γ x ↦ by simp only [hs3, hR.smul], fun x y hxy h0 i ↦ ?_, fun i j x y hxy hj ↦ ?_,
      fun x ↦ ?_⟩, fun i j ↦ ?_⟩
  · rw [hs5 i i.2]
    by_cases he : n e₂ x y = 0
    · have h3 : SameFiber n x y := fun j ↦ by
        by_cases hj : j = e₂
        · rw [hj, he]
        · exact h0 ⟨j, hj⟩
      by_cases h : ∃ γ : F, SameFiber n y₀ (γ • x)
      · obtain ⟨γ, hγ⟩ := h
        rw [hs1 x γ hγ, hs1 y γ (hR.sameFiber_trans hγ ((hR.sameFiber_smul γ).mpr h3))]
        exact (hR.count i).self hd _
      · push Not at h
        rw [hs2 x h, hs2 y fun γ hγ ↦ h γ (hR.sameFiber_trans hγ
          (hR.sameFiber_symm ((hR.sameFiber_smul γ).mpr h3)))]
        exact hR.zero x y hxy h3 i
    · obtain ⟨γ, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩⟩ := hR.orbit e₂ y₂ b x y h2 hxy h2' he <;>
        rw [hs3, hs3, hsy₂, hsb, (hR.count i).self hd]
  · rw [hs5 i i.2]
    exact hmat i j i.2 j.2 x y hxy hj
  · obtain ⟨γ, hγ⟩ := hess x
    exact ⟨γ, ⟨e₁, hne⟩, hγ⟩
  · beta_reduce
    by_cases hj : (j : ι) = e₁
    · refine ⟨?_, fun h ↦ absurd hj h⟩
      rw [← hmat i j i.2 j.2 y₁ a h1 (hj ▸ h1'), hsy₁, hsa]
      have := hR.sameFiber_map (hR.sameFiber_trans (hR.sameFiber_symm hy₂) hy₁) i
      have := (hR.count i).triangle hd (h b) (h y₂) (h a)
      have := (hR.count i).triangle hd (h y₂) (h y₁) (h a)
      have := (hR.count i).comm (h b) (h y₂)
      rw [← hR.matrix i j y₁ a h1 (hj ▸ h1'), ← hR.matrix i e₂ y₂ b h2 h2']
      omega
    · obtain ⟨h3, h4⟩ := hoff' j _ _ (huw j) (huw' j) hj j.2
      rw [h3, h4, hR.matrix i j _ _ (huw j) (huw' j)]
      exact ⟨Nat.le_add_right _ _, fun _ ↦ le_rfl⟩

end IsRep

end Gersten.Brinkmann
