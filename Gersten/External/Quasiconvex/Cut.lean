module

public import Gersten.External.Quasiconvex.Descent
import Mathlib.Tactic.Ring

/-!
# Finite strips

If the descents to two nearby points begin far from each other, then their edges span a strip. The
strip begins along the subtree of `M` and ends at the first edge at which it is short.
-/

@[expose] public section

open HNNExtension

namespace Gersten

variable {H : Type*} [Group H] {A B : Subgroup H} {φ : A ≃* B} {P : Subgroup H} {ι : Type*}
  [DecidableEq ι] {e : FreeGroup ι ≃* A} {d : H → H → ℕ} {δ M κ : ℕ}

variable (φ e P d) in
/-- A strip of width `L` whose first row is near the subtree of `M` and whose last row `N` is short.
The point at place `k` of row `j` is `v j * edgeHom φ e (x j k)`. -/
structure IsStrip (K N L : ℕ) (v : ℕ → HNNExtension H A B φ) (ε : ℕ → Bool)
    (x : ℕ → ℕ → FreeGroup ι) : Prop where
  level_in : ∀ j ≤ N, level φ P (v j * (inLetter φ (ε j))⁻¹) = j
  level_out : ∀ j ≤ N, level φ P (v j * outLetter φ (ε j)) = j + 1
  add : ∀ j ≤ N, ∀ i i' i'', i ≤ i' → i' ≤ i'' → i'' ≤ L →
    len (x j i) (x j i') + len (x j i') (x j i'') = len (x j i) (x j i'')
  step : ∀ j < N, ∀ k ≤ L, ∃ h, d 1 h ≤ K ∧
    (v j * edgeHom φ e (x j k))⁻¹ * (v (j + 1) * edgeHom φ e (x (j + 1) k)) =
      outLetter φ (ε j) * of h * inLetter φ (ε (j + 1))
  base : ∀ k ≤ L, ∃ h, d 1 h ≤ K ∧
    v 0 * edgeHom φ e (x 0 k) * (of h * inLetter φ (ε 0))⁻¹ ∈ withT φ P
  jump : ∀ k < L, len (x 0 k) (x 0 (k + 1)) ≤ K
  far : ∀ i i', i ≤ i' → i' ≤ L → i' - i ≤ K * len (x 0 i) (x 0 i') + K
  last : len (x N 0) (x N L) ≤ K

section

omit [DecidableEq ι] in
private lemma dist_mul (hd : ∀ g x y, d (g * x) (g * y) = d x y) (g x : H) :
    d g (g * x) = d 1 x := by
  rw [← hd g 1 x, mul_one]

lemma IsEdgeDist.isQuasiPath (hd : IsEdgeDist φ e d δ M κ) (g : H) (ε : Bool) (w : FreeGroup ι) :
    IsQuasiPath d M κ w.norm fun i ↦ g * edge φ e ε (pre w i) := by
  have h (i j) : d (g * edge φ e ε (pre w i)) (g * edge φ e ε (pre w j)) =
      d 1 (edge φ e ε ((pre w i)⁻¹ * pre w j)) := by
    rw [hd.mul_left, ← hd.mul_left (edge φ e ε (pre w i))⁻¹, inv_mul_cancel, map_mul, map_inv]
  refine ⟨fun i hi ↦ ?_, fun i j hij hj ↦ ?_⟩
  · rw [h]
    obtain ⟨a, ha⟩ : ∃ a, (pre w i)⁻¹ * pre w (i + 1) = .mk [a] := by
      have h₁ := norm_pre_inv_mul_pre w (Nat.le_succ i) hi
      rw [Nat.succ_eq_add_one, Nat.add_sub_cancel_left] at h₁
      obtain ⟨a, ha⟩ := List.length_eq_one_iff.mp h₁
      exact ⟨a, by rw [← ha, FreeGroup.mk_toWord]⟩
    rw [ha]
    exact hd.letter_le _ a
  · rw [h]
    have h₁ := norm_pre_inv_mul_pre w hij hj
    have h₂ := hd.norm_le ε ((pre w i)⁻¹ * pre w j)
    omega

lemma IsEdgeDist.le_norm (hd : IsEdgeDist φ e d δ M κ) (ε : Bool) (w : FreeGroup ι) :
    d 1 (edge φ e ε w) ≤ M * w.norm := by
  simpa using (hd.isQuasiPath 1 ε w).dist_le hd.hyp (Nat.zero_le _) le_rfl

omit [DecidableEq ι] in
/-- The projection of a path to a subgroup, in terms of nearest points. -/
private lemma exists_link (hd : IsHypDist d δ) (hd' : ∀ g x y, d (g * x) (g * y) = d x y)
    (M κ σ : ℕ) : ∃ D K, ∀ {Q : Subgroup H}, IsQuasiconvexSet d σ Q → ∀ {m n : ℕ} {p q : ℕ → H}
      {y y' : H}, IsQuasiPath d M κ m p → IsQuasiPath d M κ n q → p 0 = 1 → q 0 = y → p m ∈ Q →
        q n = p m * y' → IsNear d Q y → IsNear d Q y' → d 1 (p m) ≤ d y (q n) + D ∧
          (D < d 1 (p m) → ∃ g : ℕ → ℕ, Monotone g ∧ (∀ i, g i ≤ n) ∧
            ∀ i ≤ m, d (p i) (q (g i)) ≤ K) := by
  obtain ⟨D, K, h⟩ := hd.exists_project M κ σ
  refine ⟨D, K, fun {Q} hQ {m n p q y y'} hp hq hp₀ hq₀ hm hn hy hy' ↦ ?_⟩
  have := h hp hq hQ (by rw [hp₀]; exact one_mem _) hm (by rw [hp₀, hq₀]; exact hy) (by
    intro b hb
    rw [hn, dist_mul hd', ← hd' (p m)⁻¹ b, inv_mul_cancel_left]
    exact hy' _ (mul_mem (inv_mem hm) hb))
  rwa [hp₀, hq₀] at this

end

/-- Either two descents begin near each other, or there is a strip between them. -/
theorem IsEdgeDist.exists_isStrip (hd : IsEdgeDist φ e d δ M κ) {σ : ℕ}
    (hσ : ∀ ε, IsQuasiconvexSet d σ (edgeGroup A B ε)) (hP : IsQuasiconvexSet d σ P)
    (hφ : ∀ a : A, (a : H) ∈ P ↔ (φ a : H) ∈ P) (c₀ : ℕ) :
    ∃ (K : ℕ) (F : ℕ → ℕ), ∀ {n : ℕ} {a a' : ℕ → HNNExtension H A B φ} {ε ε' : ℕ → Bool}
      {y y' : ℕ → H} {h : H}, IsDescent P d n a ε y → IsDescent P d n a' ε' y' →
        a' n = a n * of h → d 1 h ≤ c₀ → ∃ k₀, y 0 * k₀ * (y' 0)⁻¹ ∈ P ∧ a' 0 = a 0 * of k₀ ∧
          (d 1 (y 0 * k₀ * (y' 0)⁻¹) ≤ K ∨ ∃ N L v x,
            IsStrip φ P e d K N L v ε x ∧ L = d 1 (y 0 * k₀ * (y' 0)⁻¹) ∧ L ≤ F N) := by
  obtain ⟨D, K₁, hlink⟩ := exists_link hd.hyp hd.mul_left (M + 1) κ σ
  obtain ⟨R, hR⟩ : ∃ R, R = κ * (c₀ + D) := ⟨_, rfl⟩
  let G : ℕ → ℕ := Nat.rec R fun _ r ↦ κ * (M * r + D)
  obtain ⟨K, hK⟩ : ∃ K, K = K₁ + σ + κ * (2 * K₁ + 1) + 2 * K₁ + M + R + D + c₀ := ⟨_, rfl⟩
  refine ⟨K, fun N ↦ M * G N + D, fun {n a a' ε ε' y y' h} ha ha' h₀ hh ↦ ?_⟩
  obtain ⟨k, c, hkn, hk, hπ, hc⟩ := ha.exists_eq hφ ha' e h₀
  obtain ⟨π, hπ'⟩ : ∃ π, π = y 0 * k 0 * (y' 0)⁻¹ := ⟨_, rfl⟩
  refine ⟨k 0, hπ, hk 0 (Nat.zero_le _), ?_⟩
  rw [← hπ'] at hπ ⊢
  have hyk : y 0 * k 0 = π * y' 0 := by rw [hπ', inv_mul_cancel_right]
  have h1κ := hd.one_le
  have hgeo {p : ℕ → H} {n : ℕ} (h : ∀ i j, i ≤ j → j ≤ n → d (p i) (p j) = j - i) :
      IsQuasiPath d (M + 1) κ n p := (isQuasiPath_of_geodesic h).mono (by omega) h1κ
  have hedge (g ε w) := (hd.isQuasiPath g ε w).mono (Nat.le_succ M) le_rfl
  obtain ⟨γ, hγ₀, hγ₁, hγ⟩ := hd.hyp.exists_geodesic 1 π
  -- a segment is not much longer than its projection
  have hle₀ : d 1 π ≤ d 1 (k 0) + D := by
    obtain ⟨p, hp₀, hp₁, hp⟩ := hd.hyp.exists_geodesic (y 0) (y 0 * k 0)
    have := (hlink hP (hgeo hγ) (hgeo hp) hγ₀ hp₀ (by rw [hγ₁]; exact hπ) (by rw [hp₁, hγ₁, hyk])
      ha.near_zero ha'.near_zero).1
    rwa [hγ₁, hp₁, hd.dist_mul] at this
  have hle (j) (hj : j < n) : (c j).norm ≤ κ * (d 1 (k (j + 1)) + D) := by
    obtain ⟨p, hp₀, hp₁, hp⟩ := hd.hyp.exists_geodesic (y (j + 1)) (y (j + 1) * k (j + 1))
    obtain ⟨h₁, -, h₂⟩ := hc j hj
    have := (hlink (hσ (ε j)) (hedge 1 (ε j) (c j)) (hgeo hp) (by simp) hp₀
      (by simp [← range_edge (φ := φ) (e := e)]) (by simpa [hp₁] using h₂) (ha.near_succ j hj)
        (h₁ ▸ ha'.near_succ j hj)).1
    rw [hp₁, hd.dist_mul (y (j + 1))] at this
    simp only [one_mul, pre_norm] at this
    exact (hd.norm_le (ε j) (c j)).trans (Nat.mul_le_mul_left _ this)
  obtain _ | n := n
  · left
    rw [hkn] at hle₀
    omega
  by_cases hL : d 1 π ≤ K
  · exact .inl hL
  right
  -- the first short edge
  have hex : ∃ j, j < n + 1 ∧ (c j).norm ≤ R := by
    refine ⟨n, by omega, (hle n (by omega)).trans ?_⟩
    rw [hkn, hR]
    exact Nat.mul_le_mul_left _ (by omega)
  classical
  obtain ⟨N, ⟨hN, hNR⟩, hmin⟩ : ∃ N, (N < n + 1 ∧ (c N).norm ≤ R) ∧ ∀ j < N, R < (c j).norm :=
    ⟨_, Nat.find_spec hex, fun j hj ↦ by
      have h₁ := Nat.find_min hex hj
      have h₂ := (Nat.find_spec hex).1
      by_contra h₃
      exact h₁ ⟨by omega, by omega⟩⟩
  have hkM (j) (hj : j < n + 1) : d 1 (k j) ≤ M * (c j).norm := by
    rw [(hc j hj).2.1]
    exact hd.le_norm _ _
  have hG (i) (hi : i ≤ N) : (c (N - i)).norm ≤ G i := by
    induction i with
    | zero => exact hNR
    | succ i ih =>
      have h₁ := hle (N - (i + 1)) (by omega)
      rw [show N - (i + 1) + 1 = N - i by omega] at h₁
      exact h₁.trans (Nat.mul_le_mul_left _ (Nat.add_le_add_right
        ((hkM _ (by omega)).trans (Nat.mul_le_mul_left _ (ih (by omega)))) _))
  -- the maps between consecutive edges
  obtain ⟨T₀, hT₀, hT₀', hT₀''⟩ := (hlink hP (hgeo hγ) (hedge (y 0) (!ε 0) (c 0)) hγ₀ (by simp)
    (by rw [hγ₁]; exact hπ) (by rw [hγ₁, pre_norm, ← (hc 0 (by omega)).2.1, hyk])
    ha.near_zero ha'.near_zero).2
      (by rw [hγ₁]; omega)
  have hT (j) : ∃ T : ℕ → ℕ, j < N → Monotone T ∧ (∀ i, T i ≤ (c (j + 1)).norm) ∧
      ∀ i ≤ (c j).norm, d (edge φ e (ε j) (pre (c j) i))
        (y (j + 1) * edge φ e (!ε (j + 1)) (pre (c (j + 1)) (T i))) ≤ K₁ := by
    by_cases hj : j < N
    · obtain ⟨h₁, -, h₂⟩ := hc j (by omega)
      obtain ⟨T, hT⟩ := (hlink (hσ (ε j)) (hedge 1 (ε j) (c j))
        (hedge (y (j + 1)) (!ε (j + 1)) (c (j + 1))) (by simp) (by simp)
        (by simp [← range_edge (φ := φ) (e := e)])
        (by simpa [← (hc (j + 1) (by omega)).2.1] using h₂) (ha.near_succ j (by omega))
        (h₁ ▸ ha'.near_succ j (by omega))).2 (by
          have h₃ := hmin j hj
          have h₄ := hd.norm_le (ε j) (c j)
          simp only [one_mul, pre_norm]
          by_contra! h₅
          have h₆ := Nat.mul_le_mul_left κ (h₅.trans (Nat.le_add_left D c₀))
          omega)
      exact ⟨T, fun _ ↦ by simpa using hT⟩
    · exact ⟨id, fun h ↦ absurd h hj⟩
  choose T hT using hT
  let τ : ℕ → ℕ → ℕ := Nat.rec T₀ fun j τ k ↦ T j (τ k)
  have hτ (j) (hj : j ≤ N) : Monotone (τ j) ∧ ∀ i, τ j i ≤ (c j).norm := by
    induction j with
    | zero => exact ⟨hT₀, hT₀'⟩
    | succ j ih =>
      exact ⟨(hT j (by omega)).1.comp (ih (by omega)).1, fun i ↦ (hT j (by omega)).2.1 _⟩
  have hlen (j) (hj : j ≤ N) {i i'} (hi : i ≤ i') :
      len (pre (c j) (τ j i)) (pre (c j) (τ j i')) = τ j i' - τ j i :=
    norm_pre_inv_mul_pre _ ((hτ j hj).1 hi) ((hτ j hj).2 _)
  -- the first row follows the geodesic `γ`
  have hrow (i i') (hi : i ≤ i') (hi' : i' ≤ d 1 π) :
      d (y 0 * edge φ e (!ε 0) (pre (c 0) (T₀ i))) (y 0 * edge φ e (!ε 0) (pre (c 0) (T₀ i'))) ≤
        2 * K₁ + (i' - i) ∧ i' - i ≤ 2 * K₁ + d (y 0 * edge φ e (!ε 0) (pre (c 0) (T₀ i)))
          (y 0 * edge φ e (!ε 0) (pre (c 0) (T₀ i'))) := by
    have h₁ := hT₀'' i (by omega)
    have h₂ := hT₀'' i' hi'
    have h₃ := hγ i i' hi hi'
    generalize y 0 * edge φ e (!ε 0) (pre (c 0) (T₀ i)) = u at *
    generalize y 0 * edge φ e (!ε 0) (pre (c 0) (T₀ i')) = u' at *
    have h₄ := hd.hyp.triangle u (γ i) u'
    have h₅ := hd.hyp.triangle (γ i) (γ i') u'
    have h₆ := hd.hyp.triangle (γ i) u (γ i')
    have h₇ := hd.hyp.triangle u u' (γ i')
    have h₈ := hd.hyp.comm u (γ i)
    have h₉ := hd.hyp.comm u' (γ i')
    omega
  refine ⟨N, _, fun j ↦ a j * inLetter φ (ε j), fun j i ↦ pre (c j) (τ j i),
    ⟨fun j hj ↦ ?_, fun j hj ↦ ?_, fun j hj i i' i'' h₁ h₂ _ ↦ ?_, fun j hj i hi ↦ ?_,
      fun i hi ↦ ?_,
      fun i hi ↦ ?_, fun i i' hi hi' ↦ ?_, ?_⟩, rfl, ?_⟩
  · rw [mul_inv_cancel_right]
    exact ha.level j (by omega)
  · rw [mul_assoc, inLetter_mul_outLetter, ← level_mul_of _ (y (j + 1)), ← ha.succ j (by omega)]
    exact ha.level _ (by omega)
  · have := (hτ j hj).1 h₁
    have := (hτ j hj).1 h₂
    rw [hlen j hj h₁, hlen j hj h₂, hlen j hj (h₁.trans h₂)]
    omega
  · refine ⟨(edge φ e (ε j) (pre (c j) (τ j i)))⁻¹ *
      (y (j + 1) * edge φ e (!ε (j + 1)) (pre (c (j + 1)) (T j (τ j i)))), ?_, ?_⟩
    · rw [← hd.mul_left (edge φ e (ε j) (pre (c j) (τ j i))), mul_one, mul_inv_cancel_left]
      exact ((hT j hj).2.2 _ ((hτ j hj.le).2 _)).trans (by omega)
    · have h₁ := edgeHom_mul_outLetter (φ := φ) (e := e) (ε j) (pre (c j) (τ j i))⁻¹
      rw [map_inv, map_inv, map_inv] at h₁
      rw [ha.succ j (by omega), mul_assoc _ (inLetter φ (ε (j + 1))), ← edge_mul_inLetter,
        ← inLetter_mul_outLetter, map_mul, map_mul, map_inv, ← mul_assoc (outLetter φ (ε j)), ← h₁]
      simp only [mul_assoc, mul_inv_rev, inv_mul_cancel_left]
      rfl
  · obtain ⟨p, hp, hp'⟩ := hP 1 (one_mem _) π hπ (γ i) (by
      have h₁ := hγ 0 i (Nat.zero_le _) hi
      have h₂ := hγ i _ hi le_rfl
      rw [hγ₀] at h₁
      rw [hγ₁] at h₂
      omega)
    refine ⟨p⁻¹ * (y 0 * edge φ e (!ε 0) (pre (c 0) (T₀ i))), ?_, ?_⟩
    · rw [← hd.mul_left p, mul_one, mul_inv_cancel_left]
      have h₁ := hd.hyp.triangle p (γ i) (y 0 * edge φ e (!ε 0) (pre (c 0) (T₀ i)))
      have h₂ := hT₀'' i hi
      have h₃ := hd.hyp.comm p (γ i)
      omega
    · have h₁ := mul_mem ha.zero (of_mem_withT (φ := φ) hp)
      convert h₁ using 1
      change a 0 * inLetter φ (ε 0) * edgeHom φ e (pre (c 0) (T₀ i)) * _ = _
      rw [mul_assoc (a 0), ← edge_mul_inLetter]
      simp only [map_mul, map_inv, mul_inv_rev, mul_assoc, inv_inv, mul_inv_cancel_left]
  · have h₁ := (hrow i (i + 1) (by omega) (by omega)).1
    have h₂ := hd.norm_le (!ε 0) ((pre (c 0) (T₀ i))⁻¹ * pre (c 0) (T₀ (i + 1)))
    rw [hd.mul_left, ← hd.mul_left (edge φ e (!ε 0) (pre (c 0) (T₀ i)))⁻¹, inv_mul_cancel,
      ← map_inv, ← map_mul] at h₁
    rw [Nat.add_sub_cancel_left] at h₁
    have h₃ := Nat.mul_le_mul_left κ h₁
    change ((pre (c 0) (T₀ i))⁻¹ * pre (c 0) (T₀ (i + 1))).norm ≤ K
    omega
  · have h₁ := (hrow i i' hi hi').2
    have h₂ := hd.le_norm (!ε 0) ((pre (c 0) (T₀ i))⁻¹ * pre (c 0) (T₀ i'))
    rw [hd.mul_left, ← hd.mul_left (edge φ e (!ε 0) (pre (c 0) (T₀ i)))⁻¹, inv_mul_cancel,
      ← map_inv, ← map_mul] at h₁
    have h₃ := Nat.mul_le_mul_right ((pre (c 0) (T₀ i))⁻¹ * pre (c 0) (T₀ i')).norm
      (show M ≤ K by omega)
    change i' - i ≤ K * ((pre (c 0) (T₀ i))⁻¹ * pre (c 0) (T₀ i')).norm + K
    omega
  · rw [hlen N le_rfl (Nat.zero_le _)]
    have := (hτ N le_rfl).2 (d 1 π)
    omega
  · have h₁ := hG N le_rfl
    rw [Nat.sub_self] at h₁
    exact hle₀.trans (Nat.add_le_add_right
      ((hkM 0 (by omega)).trans (Nat.mul_le_mul_left _ h₁)) _)

end Gersten
