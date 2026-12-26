module

public import Gersten.External.Flaring.Hallway
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Pi
import Mathlib.Tactic.Group
import Mathlib.Tactic.Linarith

/-!
# Runs in hallways

Long runs of good steps bound annuli, so they grow by the flaring hypothesis. We conclude that the
total length of the corridors in a minimal matching is linear in the length of the loop.
-/

@[expose] public section

open HNNExtension Finset

namespace Gersten

variable {H : Type*} [Group H] {A B : Subgroup H} {φ : A ≃* B} {ι : Type*} [DecidableEq ι]
  {e : FreeGroup ι ≃* A} {D : Type} {S : Set H} {s : Equiv.Perm D}
  {γ : D → HNNExtension H A B φ} {σ : D → Option Bool} {μ : D → D} {c : D → FreeGroup ι}
  {d : H → H → ℕ} {δ M κ ρ : ℕ} {F : D → ℕ → D × ℕ} {Good : D → ℕ → Prop}

/-- All points of a long run of good steps are ends of good steps, and they stay so. -/
private lemma IsLoopFollow.run_spec (hF : IsLoopFollow e d ρ γ σ c F Good)
    (hμ : IsPairing e s γ σ μ c) (h : IsLoop S s γ σ) (hd : IsEdgeDist φ e d δ M κ) {x : D}
    {u v m : ℕ} (hrun : ∀ i, u ≤ i → i < v →
      GoodAt (fun x ↦ (c x).norm) (next μ c F) Good m x i)
    (huv : degenerateBound M κ ρ m < v - u) {k : ℕ} (hk : k ≤ m) {i j : ℕ} (hi : u ≤ i)
    (hij : i ≤ j) (hj : j ≤ v) :
    ((next μ c F)^[k] (x, j)).1 = ((next μ c F)^[k] (x, i)).1 ∧
      ((next μ c F)^[k] (x, i)).2 ≤ ((next μ c F)^[k] (x, j)).2 ∧
      ((next μ c F)^[k] (x, j)).2 ≤ (c ((next μ c F)^[k] (x, i)).1).norm ∧
      0 < (c ((next μ c F)^[k] (x, i)).1).norm ∧
      (k < m → IsStepEnd Good ((next μ c F)^[k] (x, i))) := by
  have hG := hF.isMonoFollow hμ h
  have h₀ := hF.nondegenerate hμ h hd hrun huv hk
  obtain ⟨a₁, a₂, a₃, a₄⟩ := hG.orbit hrun hk le_rfl (by omega) le_rfl
  obtain ⟨b₁, b₂, -⟩ := hG.orbit hrun hk le_rfl hi (by omega)
  obtain ⟨c₁, c₂, -⟩ := hG.orbit hrun hk hi hij hj
  obtain ⟨-, d₂, -⟩ := hG.orbit hrun hk (hi.trans hij) hj le_rfl
  have a₅ := a₄ (by omega)
  rw [← b₁] at a₃ a₅
  refine ⟨c₁, c₂, d₂.trans a₅, by omega, fun hk' ↦ ?_⟩
  obtain h₁ | h₁ := b₂.eq_or_lt
  · exact ⟨_, a₃ hk' _ b₂ (by omega), .inl rfl⟩
  · exact ⟨((next μ c F)^[k] (x, i)).2 - 1, a₃ hk' _ (by omega) (by omega), .inr (by omega)⟩

/-- Points of the same colour in a long run are ends of rows. -/
private lemma IsLoopFollow.exists_isHalfAnnulus (hF : IsLoopFollow e d ρ γ σ c F Good)
    (hμ : IsPairing e s γ σ μ c) (h : IsLoop S s γ σ) (hd : IsEdgeDist φ e d δ M κ)
    {β : D × ℕ → H} (hβ : IsBridge e d ρ γ σ c F β) {x : D} {u v m : ℕ}
    (hrun : ∀ i, u ≤ i → i < v → GoodAt (fun x ↦ (c x).norm) (next μ c F) Good m x i)
    (huv : degenerateBound M κ ρ m < v - u) {i j : ℕ} (hi : u ≤ i) (hij : i ≤ j) (hj : j ≤ v)
    (hcol : ∀ k < m, β ((next μ c F)^[k] (x, j)) = β ((next μ c F)^[k] (x, i))) :
    ∃ η a W, IsHalfAnnulus φ e m η a W ∧ η 0 = (σ x).getD false ∧ W 0 = between c x i j ∧
      (∀ k, d 1 (a k) ≤ ρ) ∧
      ((W m).norm : ℤ) = ((next μ c F)^[m] (x, j)).2 - ((next μ c F)^[m] (x, i)).2 := by
  have key {k} (hk : k ≤ m) := hF.run_spec hμ h hd hrun huv hk hi hij hj
  refine ⟨_, _, _, hF.isHalfAnnulus hμ h hβ (p := (x, i)) (q := (x, j)) (m := m)
    (fun k hk ↦ (key hk).1) (fun k hk ↦ (key hk.le).2.2.2.2 hk)
    (fun k hk ↦ (hF.run_spec hμ h hd hrun huv hk.le (hi.trans hij) le_rfl hj).2.2.2.2 hk)
    (fun k hk ↦ (key hk).2.2.2.1) hcol, rfl, rfl, fun k ↦ (hβ _).1, ?_⟩
  obtain ⟨-, h₁, h₂, -⟩ := key le_rfl
  rw [between, norm_pre_inv_mul_pre _ h₁ h₂]
  omega

/-- The flaring hypothesis for two points of the same colour. -/
private lemma IsLoopFollow.three_mul_le (hF : IsLoopFollow e d ρ γ σ c F Good)
    (hμ : IsPairing e s γ σ μ c) (h : IsLoop S s γ σ) (hd : IsEdgeDist φ e d δ M κ)
    {β : D × ℕ → H} (hβ : IsBridge e d ρ γ σ c F β) {m n : ℕ} (hm : 1 ≤ m)
    (hfl : ∀ ε a c, IsAnnulus φ e m ε a c → (∀ s ∈ Set.Ico (-m : ℤ) m, d 1 (a s) ≤ ρ) →
      n ≤ (c 0).norm → 3 * (c 0).norm ≤ (c (-m)).norm + (c m).norm)
    {x : D} {u v : ℕ} (hv : v ≤ (c x).norm)
    (hrun : ∀ i, u ≤ i → i < v → GoodAt (fun x ↦ (c x).norm) (next μ c F) Good m x i ∧
      GoodAt (fun x ↦ (c x).norm) (next μ c F) Good m (μ x) ((c x).norm - 1 - i))
    (huv : degenerateBound M κ ρ m < v - u) {i j : ℕ} (hi : u ≤ i) (hij : i < j) (hj : j ≤ v)
    (hn : n ≤ j - i)
    (hcol : ∀ k < m, β ((next μ c F)^[k] (x, j)) = β ((next μ c F)^[k] (x, i)))
    (hcol' : ∀ k < m, β ((next μ c F)^[k] (μ x, (c x).norm - i)) =
      β ((next μ c F)^[k] (μ x, (c x).norm - j))) :
    3 * (j - i : ℤ) ≤ (((next μ c F)^[m] (x, j)).2 - ((next μ c F)^[m] (μ x, (c x).norm - j)).2) -
      (((next μ c F)^[m] (x, i)).2 - ((next μ c F)^[m] (μ x, (c x).norm - i)).2) := by
  obtain ⟨η, a, W, h₁, h₂, h₃, h₄, h₅⟩ := hF.exists_isHalfAnnulus hμ h hd hβ
    (fun i hi hi' ↦ (hrun i hi hi').1) huv hi hij.le hj hcol
  obtain ⟨η', a', W', h₁', h₂', h₃', h₄', h₅'⟩ := hF.exists_isHalfAnnulus hμ h hd hβ (x := μ x)
    (u := (c x).norm - v) (v := (c x).norm - u) (i := (c x).norm - j) (j := (c x).norm - i)
    (fun i hi hi' ↦ by
      have := (hrun ((c x).norm - 1 - i) (by omega) (by omega)).2
      rwa [show (c x).norm - 1 - ((c x).norm - 1 - i) = i by omega] at this)
    (by omega) (by omega) (by omega) (by omega) hcol'
  obtain ⟨ε, hε⟩ : ∃ ε, σ x = some ε := by
    match h : σ x with
    | none =>
      have := (hμ.of_none x h).2
      rw [this, FreeGroup.norm_one] at hv
      omega
    | some ε => exact ⟨ε, rfl⟩
  have h₆ : (W 0).norm = j - i := by
    rw [h₃, between, norm_pre_inv_mul_pre _ hij.le (hj.trans hv)]
  have h₇ : W' 0 = (W 0)⁻¹ := by
    simp only [h₃, h₃', between, hμ.apply_mu h, pre_inv]
    group
  have h₈ : W 0 ≠ 1 := by
    intro h
    rw [h, FreeGroup.norm_one] at h₆
    omega
  have h₉ (a) : d 1 a⁻¹ = d 1 a := by
    rw [← hd.mul_left a, mul_one, mul_inv_cancel, hd.hyp.comm]
  have key := hfl _ _ _ (h₁.glue h₁' (by rw [h₂, h₂', hε, (hμ.of_some x ε hε).1]; rfl) h₇ h₈)
    (fun s _ ↦ by split_ifs <;> simp only [h₉, h₄, h₄']) (by simpa [h₆] using hn)
  rw [ite_eq_left le_rfl, ite_eq_right (by omega), ite_eq_left (by omega), FreeGroup.norm_inv_eq,
    neg_neg, Int.toNat_natCast, Int.toNat_zero, h₆] at key
  omega

/-- The corridors of a minimal matching have at most linear total length. -/
theorem IsEdgeDist.exists_sum_norm_le (hd : IsEdgeDist φ e d δ M κ)
    (hfl : ∃ m : ℕ, 1 ≤ m ∧ ∀ Q : Finset H, ∃ h : ℕ, ∀ ε a c, IsAnnulus φ e m ε a c →
      (∀ s ∈ Set.Ico (-m : ℤ) m, a s ∈ Q) → h ≤ (c 0).norm →
        3 * (c 0).norm ≤ (c (-m)).norm + (c m).norm) :
    ∃ C : ℕ, ∀ (D : Type) [Fintype D] (S : Set H) (s : Equiv.Perm D)
      (γ : D → HNNExtension H A B φ) (σ : D → Option Bool) (μ : D → D) (c : D → FreeGroup ι),
      IsLoop S s γ σ → (∀ h ∈ S, d 1 h ≤ 1) → IsPairing e s γ σ μ c →
      (∀ μ' c', IsPairing e s γ σ μ' c' → ∑ x, (c x).norm ≤ ∑ x, (c' x).norm) →
      ∑ x, (c x).norm ≤ C * Fintype.card D := by
  classical
  obtain ⟨ρ, C, hC⟩ := hd.exists_isLoopFollow φ e
  obtain ⟨m, hm, hfl⟩ := hfl
  let Q : Finset H := (hd.finite ρ).toFinset
  have hQ (a) : a ∈ Q ↔ d 1 a ≤ ρ := by simp [Q]
  obtain ⟨n, hfl⟩ := hfl Q
  let T : Finset ((Fin m → H) × (Fin m → H)) :=
    (Fintype.piFinset fun _ ↦ Q) ×ˢ (Fintype.piFinset fun _ ↦ Q)
  let E := 3 * degenerateBound M κ ρ m + 3 * (n + 1 + 1) * #T
  refine ⟨(E + 3) * (2 * (m * C) + 1), fun D _ S s γ σ μ c h hS hμ hmin ↦ ?_⟩
  obtain ⟨F, Good, hF, hbad⟩ := hC D S s γ σ μ c h hS hμ hmin
  obtain ⟨β, hβ⟩ : ∃ β, IsBridge e d ρ γ σ c F β := by
    have h₁ (p : D × ℕ) : ∃ b, d 1 b ≤ ρ ∧ ((∃ a, d 1 a ≤ ρ ∧
        side e γ σ c (F p.1 p.2).1 (F p.1 p.2).2 = side e γ σ c p.1 p.2 * of a) →
        side e γ σ c (F p.1 p.2).1 (F p.1 p.2).2 = side e γ σ c p.1 p.2 * of b) := by
      by_cases h₂ : ∃ a, d 1 a ≤ ρ ∧
        side e γ σ c (F p.1 p.2).1 (F p.1 p.2).2 = side e γ σ c p.1 p.2 * of a
      · obtain ⟨a, ha, ha'⟩ := h₂
        exact ⟨a, ha, fun _ ↦ ha'⟩
      · exact ⟨1, by rw [(hd.hyp.eq_zero _ _).mpr rfl]; omega, fun h ↦ absurd h h₂⟩
    choose β hβ using h₁
    exact ⟨β, hβ⟩
  have hG := hF.isMonoFollow hμ h
  refine (hG.sum_len_le (m := m) (B := C * Fintype.card D) (C := E) hμ.invol (hμ.norm_mu h) ?_
    fun x u v huv hv hrun ↦ ?_).trans_eq (by ring)
  · intro _
    exact hbad
  -- the images of a run are monotone
  have hmono (i j) (hi : u ≤ i) (hij : i ≤ j) (hj : j ≤ v) :
      (((next μ c F)^[m] (x, i)).2 : ℤ) - ((next μ c F)^[m] (μ x, (c x).norm - i)).2 ≤
        ((next μ c F)^[m] (x, j)).2 - ((next μ c F)^[m] (μ x, (c x).norm - j)).2 := by
    have h₁ := (hG.orbit (fun i hi hi' ↦ (hrun i hi hi').1) le_rfl hi hij hj).2.1
    have h₂ := (hG.orbit (x := μ x) (u := (c x).norm - v) (v := (c x).norm - u) (m := m)
      (fun i hi hi' ↦ by
        have := (hrun ((c x).norm - 1 - i) (by omega) (by omega)).2
        rwa [show (c x).norm - 1 - ((c x).norm - 1 - i) = i by omega] at this) le_rfl
      (i := (c x).norm - j) (j := (c x).norm - i) (by omega) (by omega) (by omega)).2.1
    omega
  have hE : (E : ℤ) = 3 * degenerateBound M κ ρ m + 3 * ((n + 1 : ℕ) + 1) * #T := by
    simp only [E]; push_cast; ring
  have hT : (0 : ℤ) ≤ 3 * ((n + 1 : ℕ) + 1) * #T := by positivity
  obtain huv' | huv' := le_or_gt (v - u) (degenerateBound M κ ρ m)
  · have := hmono u v le_rfl huv le_rfl
    omega
  · have := three_mul_le_of_color
      (χ := fun i ↦ ((fun k : Fin m ↦ β ((next μ c F)^[k] (x, i))),
        fun k : Fin m ↦ β ((next μ c F)^[k] (μ x, (c x).norm - i))))
      (t := fun i ↦ (((next μ c F)^[m] (x, i)).2 : ℤ) -
        ((next μ c F)^[m] (μ x, (c x).norm - i)).2) (n + 1) T huv
      (fun i _ _ ↦ by simp [T, hQ, (hβ _).1])
      (fun i hi hi' ↦ hmono i (i + 1) hi (Nat.le_succ _) hi')
      (fun i j hi hij hj hcol hn ↦ by
        obtain ⟨h₁, h₂⟩ := Prod.mk.inj hcol
        exact hF.three_mul_le hμ h hd hβ hm (n := n) (fun ε a c hc ha ↦ hfl ε a c hc
          fun s hs ↦ (hQ _).mpr (ha s hs)) hv hrun huv' hi (by omega) hj (by omega)
          (fun k hk ↦ (congrFun h₁ ⟨k, hk⟩).symm) (fun k hk ↦ congrFun h₂ ⟨k, hk⟩))
    omega

end Gersten
