module

public import Gersten.External.Quasiconvex.Ladder
public import Gersten.System.Branches
import Mathlib.Order.Filter.Ultrafilter.Basic

/-!
# Rows and limit sets

Let `x` be a row that is unbounded in both directions. Colour its points with finitely many colours,
and suppose that `x a * (x b)⁻¹` lies in a subgroup `W` whenever `x a` and `x b` have the same
colour. Then the ends of the row are limit points of `W`. If the row is distorted in a hyperbolic
group, then `W` is not cyclic, and the hull of `W` branches near the row.
-/

public section

open Filter Topology
open scoped Pointwise

namespace Gersten

variable {ι : Type*} [Finite ι] [DecidableEq ι]

/-! The next two lemmas are copies of private lemmas in `Gersten.System.Branches`. -/

omit [Finite ι] in
/-- If three ends have no median vertex and `r` starts like `p` at a vertex between `p` and `q`,
then `r = p`. -/
private lemma eq_of_no_median {p q r : Flow ι} (hr : r.IsEnd)
    (hc : ∀ v, p v ≠ q v → p v ≠ r v → q v ≠ r v → False) {v : FreeGroup ι} (hv : p v ≠ q v)
    (hpr : p v = r v) : p = r := by
  have key n : p.ray v n = r.ray v n ∧ p (r.ray v n) = r (r.ray v n) ∧
      p (r.ray v n) ≠ q (r.ray v n) := by
    induction n with
    | zero => exact ⟨rfl, hpr, hv⟩
    | succ n ih =>
      obtain ⟨h1, h2, h3⟩ := ih
      set w := r.ray v n
      obtain ⟨a, ha⟩ := Option.ne_none_iff_exists'.mp (hr w)
      have hw : r.ray v (n + 1) = w * gen a := by rw [Flow.ray_succ, Flow.step, ha]; rfl
      have hq : q (w * gen a) = some a.bar := by
        by_contra h
        exact h3 (by rw [h2, ha, q.eq_some_iff.mpr h])
      have hp := p.eq_some_iff.mp (h2.trans ha)
      have hr' := r.eq_some_iff.mp ha
      rw [hw]
      refine ⟨by rw [Flow.ray_succ, h1, Flow.step, h2, ha]; rfl, ?_, hq ▸ hp⟩
      by_contra h
      exact hc _ (hq ▸ hp) h (hq ▸ hr'.symm)
  refine tendsto_nhds_unique (Flow.tendsto_ray p v) ?_
  simp only [(key _).1]
  exact Flow.tendsto_ray r v

omit [Finite ι] in
/-- Three different ends have a median vertex. -/
private lemma exists_median {p q r : Flow ι} (hr : r.IsEnd) (hpq : p ≠ q)
    (hpr : p ≠ r) (hqr : q ≠ r) : ∃ v, p v ≠ q v ∧ p v ≠ r v ∧ q v ≠ r v := by
  obtain ⟨v, hv⟩ : ∃ v, p v ≠ q v := by
    by_contra! h
    exact hpq (Flow.ext' h)
  by_contra hc
  push Not at hc
  by_cases h : p v = r v
  · exact hpr (eq_of_no_median hr (fun v h1 h2 h3 ↦ h3 (hc v h1 h2)) hv h)
  · exact hqr (eq_of_no_median hr (fun v h1 h2 h3 ↦ h2 (hc v h1.symm h3)) hv.symm (hc v hv h))

/-- A row, unbounded in both directions, with finitely many colours. Two points of the same colour
differ by an element of `W`. -/
structure IsColored {α : Type*} (C : ℕ) (x : ℤ → FreeGroup ι) (τ : ℤ → α)
    (W : Subgroup (FreeGroup ι)) : Prop where
  row : IsRow C x
  top N : ∃ k, 0 ≤ k ∧ N ≤ len (x 0) (x k)
  bot N : ∃ k, k ≤ 0 ∧ N ≤ len (x 0) (x k)
  finite : (Set.range τ).Finite
  mem a b : τ a = τ b → x a * (x b)⁻¹ ∈ W

namespace IsColored

variable {α : Type*} {C : ℕ} {x : ℤ → FreeGroup ι} {τ : ℤ → α} {W : Subgroup (FreeGroup ι)}

omit [Finite ι] in
/-- The subgroup `W` is not cyclic if the row is distorted. -/
lemma not_isCyclic (hx : IsColored C x τ W) {G : Type*} [Group G] {d : G → G → ℕ}
    {f : FreeGroup ι →* G} (hf : Function.Injective f) (g : G)
    (hd : ∀ g x y, d (g * x) (g * y) = d x y)
    (hsub : ∀ s, ∃ K, ∀ a b, s * d (g * f (x a)) (g * f (x b)) ≤ len (x a) (x b) + K)
    (hcyc : ∀ c, ∃ κ, IsUndistorted d κ c) : ¬IsCyclic W := by
  classical
  intro hW
  obtain ⟨c, hc⟩ := (Subgroup.isCyclic_iff_exists_zpowers_eq W).mp hW
  obtain ⟨κ, hκ⟩ := hcyc (f c)
  obtain ⟨K, hK⟩ := hsub (4 * κ * C * hx.finite.toFinset.card + 1)
  obtain ⟨N, hN, hN'⟩ := hx.top (2 * C * hx.finite.toFinset.card + K + 1)
  suffices ((Finset.Icc 0 N).image x).card ≤ (2 * (κ * ((len (x 0) (x N) + K) /
      (4 * κ * C * hx.finite.toFinset.card + 1))) + 1) * hx.finite.toFinset.card by
    have h := (hx.row.len_le_card 0 N).resolve_right (by omega)
    have := le_of_sublinear (h.trans (Nat.mul_le_mul_left C this)) (Nat.mul_div_le _ _)
    omega
  obtain ⟨V, hV⟩ : ∃ V, V = ((Finset.Icc 0 N).image x).image f := ⟨_, rfl⟩
  have hVk (y) (hy : y ∈ V) : ∃ k, 0 ≤ k ∧ k ≤ N ∧ f (x k) = y := by
    simpa [hV, and_assoc] using hy
  rw [← Finset.card_image_of_injective _ hf, ← hV]
  choose! k hk₀ hkN hk using hVk
  refine card_le_of_undistorted (d := d) (τ := fun y ↦ τ (k y)) (by simp) (fun y hy y' hy' ↦ ?_)
    fun y hy ↦ ⟨f c, hκ, fun y' hy' h ↦ ?_⟩
  · rw [Nat.le_div_iff_mul_le (Nat.succ_pos _), mul_comm]
    have h := hK (k y) (k y')
    rw [hk y hy, hk y' hy', hd] at h
    refine h.trans (Nat.add_le_add_right ?_ _)
    obtain h' | h' := le_total (k y) (k y')
    · have := hx.row.add (hk₀ y hy) h'
      have := hx.row.add ((hk₀ y hy).trans h') (hkN y' hy')
      omega
    · have := hx.row.add (hk₀ y' hy') h'
      have := hx.row.add ((hk₀ y' hy').trans h') (hkN y hy)
      have := len_comm (x (k y)) (x (k y'))
      omega
  · have := hx.mem _ _ h
    rw [← hc] at this
    obtain ⟨m, hm⟩ := this
    refine ⟨m, ?_⟩
    dsimp only at hm ⊢
    rw [← map_zpow, hm, map_mul, map_inv, hk y hy, hk y' hy']

/-- If a set of indices gives points arbitrarily far away, then some of these points converge to a
limit point of `W`. -/
private lemma exists_mem_limitSet (hx : IsColored C x τ W) {A : Set ℤ}
    (hA : ∀ N, ∃ k ∈ A, N ≤ len (x 0) (x k)) : ∃ ξ ∈ Flow.limitSet W,
      ∀ v, ∃ k ∈ A, dir v (x k) = ξ v := by
  obtain ⟨a, ha⟩ : ∃ a, ∀ N, ∃ k ∈ A, N ≤ len (x 0) (x k) ∧ τ k = a := by
    by_contra! h
    choose N hN using h
    obtain ⟨B, hB⟩ := (hx.finite.image N).bddAbove
    obtain ⟨k, hk, hk'⟩ := hA B
    exact hN (τ k) k hk ((hB ⟨_, ⟨k, rfl⟩, rfl⟩).trans hk') rfl
  choose k hkA hkN hka using ha
  let U := hyperfilter ℕ
  obtain ⟨ξ, -, hξ⟩ := isCompact_univ.ultrafilter_le_nhds (U.map fun n ↦ Flow.ofVertex (x (k n)))
    (by simp)
  have hξ : Tendsto (fun n ↦ Flow.ofVertex (x (k n))) U (𝓝 ξ) := hξ
  have hξ' := Flow.tendsto_iff.mp hξ
  have hend : ξ.IsEnd := fun v hv ↦ by
    have h₁ : ∀ᶠ n in (U : Filter ℕ), len (x 0) v < n :=
      Nat.hyperfilter_le_atTop (eventually_gt_atTop _)
    obtain ⟨n, h₁, h₂⟩ := (h₁.and (hξ' v)).exists
    rw [hv, Flow.ofVertex_apply, dir_eq_none] at h₂
    have := hkN n
    rw [← h₂] at this
    omega
  refine ⟨ξ, ⟨hend, hend.mem_closure_of_near (S := Set.range fun n ↦ x (k n))
    (mem_closure_of_tendsto hξ (.of_forall fun n ↦ ⟨_, ⟨n, rfl⟩, rfl⟩)) (len 1 (x (k 0))⁻¹) ?_⟩,
    fun v ↦ ?_⟩
  · rintro _ ⟨n, rfl⟩
    refine ⟨_, hx.mem (k n) (k 0) (by rw [hka, hka]), ?_⟩
    rw [← len_mul_left (x (k n)) 1, mul_one]
  · obtain ⟨n, hn⟩ := (hξ' v).exists
    exact ⟨k n, hkA n, hn⟩

/-- The hull of `W` branches near the row. -/
lemma exists_branches (hx : IsColored C x τ W) (hW : ¬IsCyclic W) :
    ∃ u k, len u (x k) ≤ C ∧ 3 ≤ (branches (MulAut.conj u⁻¹ • W)).ncard := by
  obtain ⟨p, hp, hp'⟩ := hx.exists_mem_limitSet (A := {k | 0 ≤ k}) hx.top
  obtain ⟨q, hq, hq'⟩ := hx.exists_mem_limitSet (A := {k | k ≤ 0}) hx.bot
  have hpq : p ≠ q := by
    rintro rfl
    obtain ⟨k, hk, h₁⟩ := hp' (x 0)
    obtain ⟨l, hl, h₂⟩ := hq' (x 0)
    obtain ⟨a, ha⟩ := Option.ne_none_iff_exists'.mp (hp.1 (x 0))
    have := len_lt_of_dir_eq (h₂.trans ha) (h₁.trans ha)
    have := hx.row.add hl hk
    omega
  obtain ⟨c, hcW, hc⟩ : ∃ c ∈ W, c ≠ 1 := by
    by_contra! h
    rw [(Subgroup.eq_bot_iff_forall W).mpr h] at hW
    exact hW inferInstance
  obtain ⟨r, hr, hpr, hqr⟩ : ∃ r ∈ Flow.limitSet W, p ≠ r ∧ q ≠ r := by
    by_contra! h
    have h' (r) (hr : r ∈ Flow.limitSet W) : r = p ∨ r = q := by
      by_cases hpr : p = r
      · exact .inl hpr.symm
      · exact .inr (h r hr hpr).symm
    obtain ⟨r, hr, hrc⟩ := exists_smul_ne hW (c := c ^ 2) (by simpa using hc) (W.pow_mem hcW 2)
    have h₁ : c • r ≠ r := fun h ↦ hrc (by rw [pow_two, mul_smul, h, h])
    have h₂ : c • c • r ≠ c • r := fun h ↦ h₁ (smul_left_cancel c h)
    rw [pow_two, mul_smul] at hrc
    have h₃ := Flow.smul_mem_limitSet hcW hr
    have h₄ := Flow.smul_mem_limitSet hcW h₃
    grind
  obtain ⟨u, h₁, h₂, h₃⟩ := exists_median hr.1 hpq hpr hqr
  obtain ⟨k, -, hk⟩ := hp' u
  obtain ⟨l, -, hl⟩ := hq' u
  obtain ⟨i, hi⟩ := hx.row.exists_len_le (len_add_len_of_dir_ne (hk ▸ hl ▸ h₁))
  obtain ⟨a, ha⟩ := Option.ne_none_iff_exists'.mp (hp.1 u)
  obtain ⟨b, hb⟩ := Option.ne_none_iff_exists'.mp (hq.1 u)
  obtain ⟨c, hc⟩ := Option.ne_none_iff_exists'.mp (hr.1 u)
  rw [ha, hb] at h₁
  rw [ha, hc] at h₂
  rw [hb, hc] at h₃
  exact ⟨u, i, hi, three_le_ncard (mem_branches_conj.mpr ⟨p, hp, ha⟩)
    (mem_branches_conj.mpr ⟨q, hq, hb⟩) (mem_branches_conj.mpr ⟨r, hr, hc⟩)
    (by simpa using h₁) (by simpa using h₂) (by simpa using h₃)⟩

end IsColored

end Gersten
