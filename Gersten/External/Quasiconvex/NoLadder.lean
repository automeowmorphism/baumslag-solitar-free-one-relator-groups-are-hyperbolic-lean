module

public import Gersten.External.Quasiconvex.Match
public import Gersten.External.Quasiconvex.Pull
import Mathlib.Algebra.Group.Pointwise.Set.Finite
import Mathlib.Tactic.Group

/-!
# There are no infinite ladders

Let `M` be a subgroup such that `M ⊓ g M g⁻¹` is cyclic for all `g ∉ M`. There is no ladder whose
first row is near `M` and whose edges lie at different distances from the subtree of `M`.
-/

public section

open scoped Pointwise

namespace Gersten

variable {ι G : Type*} [Finite ι] [DecidableEq ι] [Group G] {f : FreeGroup ι →* G} {t : G}
  {S S₀ : Set G} {C₁ C₂ δ : ℕ} {n : ℕ → ℕ} {e : ℕ → G} {x : ℕ → ℤ → FreeGroup ι} {M : Subgroup G}
  {d : G → G → ℕ}

private lemma mul_inv_eq_conj {g p p' m m' y y' : G} (h : g * p = y) (h' : g * p' = y')
    (hm : m'⁻¹ * p' = m⁻¹ * p) : y' * y⁻¹ = g * (m' * m⁻¹) * g⁻¹ := by
  obtain rfl := inv_mul_eq_iff_eq_mul.mp hm
  subst h h'
  group

private lemma mul_inv_eq_of_mul_eq {w p p' m m' y y' : G} (h : y * w = p) (h' : y' * w = p')
    (hm : m'⁻¹ * p' = m⁻¹ * p) : y' * y⁻¹ = m' * m⁻¹ := by
  obtain rfl := inv_mul_eq_iff_eq_mul.mp hm
  obtain rfl := eq_mul_inv_of_mul_eq h
  obtain rfl := eq_mul_inv_of_mul_eq h'
  group

/-- Two segments in translates of `M` by an element outside `M` cannot be close for long. -/
private lemma IsLadder.exists_follows_le (hL : IsLadder f S C₁ C₂ n e x) (hS : S.Finite)
    (hf : Function.Injective f) (hd : IsHypDist d δ) (hd' : ∀ g x y, d (g * x) (g * y) = d x y)
    (hcyc : ∀ c, ∃ κ, IsUndistorted d κ c) (hS₀ : S₀.Finite)
    (hbase : ∀ k, ∃ μ ∈ M, μ⁻¹ * pt f e x 0 k ∈ S₀)
    (hM : ∀ g ∉ M, IsCyclic ↥(M ⊓ MulAut.conj g • M)) (N : ℕ) :
    ∃ B, ∀ i ≤ N, ∀ i' ≤ N, ∀ g ∉ M, ((g * e i : G) : G ⧸ f.range) = e i' → ∀ l,
      Follows f e x C₂ g i i' l → l ≤ B := by
  classical
  obtain ⟨P, hP, hP'⟩ := hL.exists_finite hS N
  -- the points of the first rows are close to `M`
  obtain ⟨F, hF⟩ : ∃ F : Finset G, ∀ i ≤ N, ∀ k, ∃ μ ∈ M, μ⁻¹ * pt f e x i k ∈ F := by
    refine ⟨(hS₀.image2 (· * ·) hP).toFinset, fun i hi k ↦ ?_⟩
    obtain ⟨μ, hμ, h⟩ := hbase k
    refine ⟨μ, hμ, ?_⟩
    have := hP' i hi 0 k
    rw [zero_add] at this
    rw [Set.Finite.mem_toFinset]
    exact ⟨_, h, _, this, by simp [mul_assoc]⟩
  choose! μ hμM hμ using hF
  obtain ⟨Y, hY⟩ : ∃ Y : Finset G, ∀ y, len 1 y ≤ C₂ → f y ∈ Y :=
    ⟨((finite_setOf_len_le 1 C₂).image f).toFinset, fun y hy ↦ by simpa using ⟨y, hy, rfl⟩⟩
  -- the cyclic groups `M ⊓ q M q⁻¹` that occur
  have hq (q) : ∃ c κ, q ∉ M →
      IsUndistorted d κ c ∧ M ⊓ MulAut.conj q • M ≤ Subgroup.zpowers c := by
    by_cases hqM : q ∈ M
    · exact ⟨1, 0, fun h ↦ absurd hqM h⟩
    · obtain ⟨c, hc⟩ := (Subgroup.isCyclic_iff_exists_zpowers_eq _).mp (hM q hqM)
      obtain ⟨κ, hκ⟩ := hcyc c
      exact ⟨c, κ, fun _ ↦ ⟨hκ, hc.ge⟩⟩
  choose c κ hc using hq
  obtain ⟨κ₀, hκ₀⟩ := ((F ×ˢ F ×ˢ Y).image fun p ↦ κ (p.2.1 * p.2.2⁻¹ * p.1⁻¹)).bddAbove
  obtain ⟨R, hR⟩ : ∃ R, R = (F ×ˢ F ×ˢ Y).card := ⟨_, rfl⟩
  obtain ⟨K, hK⟩ := hL.exists_sublinear hS hd hd' (4 * κ₀ * C₂ * R + 1)
  refine ⟨2 * C₂ * R + K + 2 * (C₂ + 1 + C₂), fun i hi i' hi' g hg hge l ↦ ?_⟩
  rintro ⟨a, b, a', b', ha, hb, hab⟩
  obtain ⟨h, hh⟩ : ∃ h, g * e i = e i' * f h := by
    obtain ⟨h, hh⟩ := QuotientGroup.eq.mp hge.symm
    exact ⟨h, by simp [hh]⟩
  refine hab.trans ?_
  obtain hl | hl := le_or_gt (len (x i a) (x i b)) (2 * (C₂ + 1 + C₂))
  · omega
  obtain ⟨p, q, hpq, h₁, h₂⟩ := ((hL.row i).smul h).trim (hL.row i')
    ((exists_len_iff hf hh).mp ha) ((exists_len_iff hf hh).mp hb) (by simpa using hl)
  simp only [len_mul_left] at h₂
  refine h₂.trans (Nat.add_le_add_right ?_ _)
  obtain ⟨V, hV⟩ : ∃ V, V = ((Finset.Icc p q).image (x i)).image fun y ↦ g * (e i * f y) := ⟨_, rfl⟩
  have hVk (y) (hy : y ∈ V) : ∃ k, p ≤ k ∧ k ≤ q ∧ g * pt f e x i k = y := by
    simpa [hV, and_assoc, pt] using hy
  choose! k hpk hkq hk using hVk
  have hk' (y) (hy : y ∈ V) : ∃ k', ∃ w ∈ Y, y * w = pt f e x i' k' := by
    obtain ⟨k', hk'⟩ := h₁ (k y) (hpk y hy) (hkq y hy)
    obtain ⟨w, hw, hw'⟩ := (exists_len_iff hf hh).mpr hk'
    exact ⟨k', f w, hY w hw, by rw [← hw', hk y hy]⟩
  choose! k' w hw hk' using hk'
  suffices V.card ≤ (2 * (κ₀ * ((len (x i p) (x i q) + K) / (4 * κ₀ * C₂ * R + 1))) + 1) * R by
    rw [hV, Finset.card_image_of_injective _ fun y y' h ↦ by simpa [hf.eq_iff] using h] at this
    have h := ((hL.row i).len_le_card p q).resolve_right (by omega)
    exact le_of_sublinear (h.trans (Nat.mul_le_mul_left _ this)) (Nat.mul_div_le _ _)
  rw [hR]
  refine card_le_of_undistorted (d := d) (τ := fun y ↦ ((μ i (k y))⁻¹ * pt f e x i (k y),
    (μ i' (k' y))⁻¹ * pt f e x i' (k' y), w y)) (fun y hy ↦ ?_) (fun y hy y' hy' ↦ ?_)
    fun y hy ↦ ?_
  · simp only [Finset.mem_product]
    exact ⟨hμ i hi _, hμ i' hi' _, hw y hy⟩
  · rw [Nat.le_div_iff_mul_le (Nat.succ_pos _), mul_comm]
    have h := hK i (k y) (k y')
    rw [← hd' g, hk y hy, hk y' hy'] at h
    rw [← hR]
    refine h.trans (Nat.add_le_add_right ?_ _)
    obtain h' | h' := le_total (k y) (k y')
    · have := (hL.row i).add (hpk y hy) h'
      have := (hL.row i).add ((hpk y hy).trans h') (hkq y' hy')
      omega
    · have := (hL.row i).add (hpk y' hy') h'
      have := (hL.row i).add ((hpk y' hy').trans h') (hkq y hy)
      have := len_comm (x i (k y)) (x i (k y'))
      omega
  · obtain ⟨m, hm⟩ : ∃ m, m = (μ i' (k' y))⁻¹ * g * μ i (k y) := ⟨_, rfl⟩
    have hmM : m ∉ M := by
      rw [hm, Subgroup.mul_mem_cancel_right _ (hμM i hi _),
        Subgroup.mul_mem_cancel_left _ (inv_mem (hμM i' hi' _))]
      exact hg
    have hm' : m = (μ i' (k' y))⁻¹ * pt f e x i' (k' y) * (w y)⁻¹ *
        ((μ i (k y))⁻¹ * pt f e x i (k y))⁻¹ := by
      rw [← hk' y hy, hm, eq_mul_inv_of_mul_eq (hk y hy)]
      group
    obtain ⟨h₃, h₄⟩ := hc m hmM
    refine ⟨μ i' (k' y) * c m * (μ i' (k' y))⁻¹, (h₃.mono (hκ₀ ?_)).conj hd' _,
      fun y' hy' h ↦ ?_⟩
    · rw [hm']
      exact Finset.mem_coe.mpr (Finset.mem_image_of_mem
        (fun p : G × G × G ↦ κ (p.2.1 * p.2.2⁻¹ * p.1⁻¹)) (a := (_, _, _))
        (Finset.mem_product.mpr ⟨hμ i hi _, Finset.mem_product.mpr ⟨hμ i' hi' _, hw y hy⟩⟩))
    · simp only [Prod.mk.injEq] at h
      obtain ⟨e₁, e₂, e₃⟩ := h
      -- the difference of two points with the same colour, computed in two ways
      have h₅ := mul_inv_eq_conj (hk y hy) (hk y' hy') e₁
      have h₆ := mul_inv_eq_of_mul_eq (hk' y hy) (e₃ ▸ hk' y' hy') e₂
      have h₇ : (μ i' (k' y))⁻¹ * (y' * y⁻¹) * μ i' (k' y) ∈ Subgroup.zpowers (c m) := by
        refine h₄ (Subgroup.mem_inf.mpr ⟨?_, ?_⟩)
        · rw [h₆]
          exact mul_mem (mul_mem (inv_mem (hμM i' hi' _))
            (mul_mem (hμM i' hi' _) (inv_mem (hμM i' hi' _)))) (hμM i' hi' _)
        · rw [Subgroup.mem_pointwise_smul_iff_inv_smul_mem, h₅, hm]
          have : (MulAut.conj ((μ i' (k' y))⁻¹ * g * μ i (k y)))⁻¹ • ((μ i' (k' y))⁻¹ *
              (g * (μ i (k y') * (μ i (k y))⁻¹) * g⁻¹) * μ i' (k' y)) =
                (μ i (k y))⁻¹ * μ i (k y') := by
            rw [← map_inv, MulAut.smul_def, MulAut.conj_apply]
            group
          rw [this]
          exact mul_mem (inv_mem (hμM i hi _)) (hμM i hi _)
      obtain ⟨j, hj⟩ := h₇
      refine ⟨j, ?_⟩
      dsimp only at hj ⊢
      rw [conj_zpow, hj]
      group

/-- There is no two-sided infinite ladder over a subgroup `M` with cyclic intersections of
conjugates. -/
theorem IsLadder.false {height : G →* Multiplicative ℤ} (hsys : IsSystem f t height)
    (hL : IsLadder f S C₁ C₂ n e x) (hS : S.Finite)
    (he : ∀ j, ∃ p, ((e (j + 1) : G) : G ⧸ f.range) = (e j * f p * t : G))
    (hd : IsHypDist d δ) (hd' : ∀ g x y, d (g * x) (g * y) = d x y)
    (hcyc : ∀ c, ∃ κ, IsUndistorted d κ c) (hS₀ : S₀.Finite)
    (hbase : ∀ k, ∃ μ ∈ M, μ⁻¹ * pt f e x 0 k ∈ S₀)
    (hlevel : ∀ μ ∈ M, ∀ i i', ((μ * e i : G) : G ⧸ f.range) = e i' → i = i')
    (hM : ∀ g ∉ M, IsCyclic ↥(M ⊓ MulAut.conj g • M)) : False := by
  obtain ⟨m, r, hr, hpull⟩ := hL.exists_pull hS hsys.injective
  obtain ⟨N, hN⟩ := hL.exists_match hsys hS he hd hd' hcyc r
  obtain ⟨B, hB⟩ := hL.exists_follows_le hS hsys.injective hd hd' hcyc hS₀ hbase hM N
  obtain ⟨i, hi, i', hi', hne, g, hg, a, b, a', b', ha, hb, hab⟩ := hN (m * B)
  have h₀ := hg 0 (Nat.zero_le _)
  have := hB i hi i' hi' g (fun h ↦ hne (hlevel g h _ _ h₀)) h₀ _ (hpull B g i i' hg
    ⟨a, b, a', b', ⟨1, by simp, by simpa using ha⟩, ⟨1, by simp, by simpa using hb⟩, hab⟩)
  exact absurd this (Nat.not_le.mpr B.lt_two_pow_self)

end Gersten
