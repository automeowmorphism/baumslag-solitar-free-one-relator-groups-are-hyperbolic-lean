module

public import Gersten.External.Quasiconvex.Fellow

/-!
# Projections to quasiconvex sets

Let `x` and `y` be points nearest to `x'` and `y'` in a quasiconvex set of a hyperbolic space. If
`x` and `y` are far apart, then quasi-geodesics from `x` to `y` follow quasi-geodesics from `x'` to
`y'`.
-/

@[expose] public section

namespace Gersten

variable {X : Type*} {d : X → X → ℕ} {δ : ℕ}

/-- Geodesics between two points of `Y` stay within `σ` of `Y`. -/
def IsQuasiconvexSet (d : X → X → ℕ) (σ : ℕ) (Y : Set X) : Prop :=
  ∀ x ∈ Y, ∀ y ∈ Y, ∀ z, d x z + d z y = d x y → ∃ w ∈ Y, d z w ≤ σ

lemma IsHypDist.exists_geodesic (hd : IsHypDist d δ) (x y : X) :
    ∃ p : ℕ → X, p 0 = x ∧ p (d x y) = y ∧ ∀ i j, i ≤ j → j ≤ d x y → d (p i) (p j) = j - i := by
  have h₀ (x) : d x x = 0 := (hd.eq_zero x x).mpr rfl
  induction hn : d x y generalizing y with
  | zero =>
    obtain rfl := (hd.eq_zero x y).mp hn
    exact ⟨fun _ ↦ x, rfl, rfl, fun i j _ hj ↦ by rw [h₀]; omega⟩
  | succ n ih =>
    obtain ⟨z, h₁, h₂⟩ := hd.exists_between x y n (by omega)
    obtain ⟨p, hp₀, hpn, hp⟩ := ih z h₁
    refine ⟨fun i ↦ if i ≤ n then p i else y, by simpa using hp₀, by simp, fun i j hij hj ↦ ?_⟩
    obtain hj | rfl := Nat.le_succ_iff.mp hj
    · simp only [hj, hij.trans hj, ite_true]
      exact hp i j hij hj
    · obtain hi | rfl := Nat.le_succ_iff.mp hij
      · simp only [hi, ite_true, Nat.not_succ_le_self, ite_false]
        have h₃ := hp i n hi le_rfl
        have h₄ := hp 0 i (Nat.zero_le _) hi
        have h₅ := hd.triangle (p i) (p n) y
        have h₆ := hd.triangle x (p i) y
        rw [hp₀] at h₄
        rw [hpn] at h₃ h₅
        omega
      · simp [h₀]

lemma isQuasiPath_of_geodesic {p : ℕ → X} {n : ℕ}
    (h : ∀ i j, i ≤ j → j ≤ n → d (p i) (p j) = j - i) : IsQuasiPath d 1 1 n p :=
  ⟨fun i hi ↦ by rw [h i (i + 1) (by omega) hi]; omega,
    fun i j hij hj ↦ by rw [h i j hij hj]; omega⟩

/-- The path from a point to its projection continues to a path to any other point of the set. -/
private lemma IsQuasiconvexSet.add_le (hd : IsHypDist d δ) {σ : ℕ} {Y : Set X}
    (hY : IsQuasiconvexSet d σ Y) {x y z : X} (hx : x ∈ Y) (hxy : ∀ w ∈ Y, d x y ≤ d w y)
    (hz : z ∈ Y) : d y x + d x z ≤ d y z + (2 * (2 * δ + σ) + 1) := by
  obtain h | h := le_total (d y x + d x z) (d y z)
  · omega
  have h₁ := hd.triangle z x y
  have h₂ := hd.triangle y z x
  have h₃ := hd.comm x y
  have h₄ := hd.comm x z
  have h₅ := hd.comm y z
  obtain ⟨w, hw, hw'⟩ := hd.exists_between x z ((d y x + d x z - d y z) / 2) (by omega)
  obtain ⟨w', hwY, h₆⟩ := hY x hx z hz w (by omega)
  have h₇ := hxy w' hwY
  have h₈ := hd.triangle w' w y
  have h₉ := hd.four_point y w x z
  rw [hd.comm w' w, hd.comm w y] at h₈
  rw [hd.comm w x] at h₉
  omega

/-- Projection to a quasiconvex set, along quasi-geodesics. -/
theorem IsHypDist.exists_project (hd : IsHypDist d δ) (M κ σ : ℕ) : ∃ D K, ∀ {m n : ℕ}
    {p q : ℕ → X} {Y : Set X}, IsQuasiPath d M κ m p → IsQuasiPath d M κ n q →
      IsQuasiconvexSet d σ Y → p 0 ∈ Y → p m ∈ Y → (∀ y ∈ Y, d (p 0) (q 0) ≤ d y (q 0)) →
        (∀ y ∈ Y, d (p m) (q n) ≤ d y (q n)) → d (p 0) (p m) ≤ d (q 0) (q n) + D ∧
          (D < d (p 0) (p m) → ∃ g : ℕ → ℕ, Monotone g ∧ (∀ i, g i ≤ n) ∧
            ∀ i ≤ m, d (p i) (q (g i)) ≤ K) := by
  obtain ⟨c, hc⟩ : ∃ c, c = 2 * (2 * δ + σ) + 1 := ⟨_, rfl⟩
  obtain ⟨K₀, hK₀⟩ := hd.exists_fellow (M + 1) (κ + 1) 0
  obtain ⟨K, hK⟩ := hd.exists_fellow M κ (2 * c + 4 * δ + K₀)
  refine ⟨2 * c + 2 * δ, K, fun {m n p q Y} hp hq hY h₀ hm h₀' hm' ↦ ?_⟩
  have h₁ := hY.add_le hd h₀ h₀' hm
  have h₂ := hY.add_le hd hm hm' h₀
  rw [← hc] at h₁ h₂
  have h₃ := hd.four_point (q 0) (p m) (q n) (p 0)
  have e₁ := hd.comm (p m) (p 0)
  have e₂ := hd.comm (q n) (p 0)
  have e₃ := hd.comm (q 0) (p 0)
  have e₄ := hd.comm (q n) (p m)
  refine ⟨by omega, fun hD ↦ ?_⟩
  have h₄ : d (q 0) (p 0) + d (p 0) (p m) + d (p m) (q n) ≤ d (q 0) (q n) + 2 * c + 2 * δ := by
    omega
  obtain ⟨γ, hγ₀, hγn, hγ⟩ := hd.exists_geodesic (q 0) (q n)
  obtain ⟨g, hg, hgn, hg'⟩ := hK₀ ((isQuasiPath_of_geodesic hγ).mono (by omega) (by omega))
    (hq.mono (by omega) (by omega)) (by rw [hγ₀, (hd.eq_zero _ _).mpr rfl])
    (by rw [hγn, (hd.eq_zero _ _).mpr rfl])
  obtain ⟨L, hL⟩ : ∃ L, L = d (q 0) (q n) := ⟨_, rfl⟩
  -- the points on the geodesic near `p 0` and `p m`
  have near {x : X} {s : ℕ} (hs : s ≤ L) (hx : d x (q 0) ≤ s + 2 * c + 2 * δ)
      (hx' : d x (q n) ≤ L - s + 2 * c + 2 * δ) (hx'' : d x (q 0) = s ∨ d x (q n) = L - s) :
      d x (q (g s)) ≤ 2 * c + 4 * δ + K₀ := by
    have h₅ := hd.four_point x (γ s) (q 0) (q n)
    have h₆ := hγ 0 s (Nat.zero_le _) (by omega)
    have h₇ := hγ s (d (q 0) (q n)) (by omega) le_rfl
    rw [hγ₀] at h₆
    rw [hγn] at h₇
    have h₈ := hd.comm (γ s) (q 0)
    have h₉ := hg' s (by omega)
    have := hd.triangle x (γ s) (q (g s))
    omega
  have h₅ := hd.triangle (p 0) (p m) (q n)
  have h₆ := hd.triangle (p m) (p 0) (q 0)
  have ha := near (x := p 0) (s := d (q 0) (p 0)) (by omega) (by omega) (by omega) (by omega)
  have hb := near (x := p m) (s := L - d (p m) (q n)) (by omega) (by omega) (by omega) (by omega)
  have hab : g (d (q 0) (p 0)) ≤ g (L - d (p m) (q n)) := hg (by omega)
  have hbn := hgn (L - d (p m) (q n))
  generalize g (d (q 0) (p 0)) = a at *
  generalize g (L - d (p m) (q n)) = b at *
  obtain ⟨g', h₇, h₈, h₉⟩ := hK hp ((hq.take hbn).drop hab) ha
    (by rwa [Nat.add_sub_of_le hab])
  exact ⟨fun i ↦ a + g' i, fun i j hij ↦ Nat.add_le_add_left (h₇ hij) a,
    fun i ↦ by have := h₈ i; dsimp only; omega, h₉⟩

/-- Two quasi-geodesics that end close to each other are uniformly close, except near their
beginnings. -/
theorem IsHypDist.exists_middle (hd : IsHypDist d δ) (M κ r : ℕ) : ∃ K, ∀ c, ∃ N, ∀ {m n : ℕ}
    {p q : ℕ → X}, IsQuasiPath d M κ m p → IsQuasiPath d M κ n q → d (p 0) (q 0) ≤ c →
      d (p m) (q n) ≤ r → ∀ i, N ≤ i → i ≤ m → ∃ j ≤ n, d (p i) (q j) ≤ K := by
  obtain ⟨K₀, hK₀⟩ := hd.exists_fellow (M + 1) (κ + 1) 0
  refine ⟨2 * K₀ + r + 4 * δ, fun c ↦ ⟨(κ + 1) * (c + r + K₀),
    fun {m n p q} hp hq h₀ hm i hi him ↦ ?_⟩⟩
  have h₁ (x) : d x x = 0 := (hd.eq_zero x x).mpr rfl
  obtain ⟨γ, hγ₀, hγm, hγ⟩ := hd.exists_geodesic (p 0) (p m)
  obtain ⟨γ', hγ₀', hγn', hγ'⟩ := hd.exists_geodesic (q 0) (q n)
  obtain ⟨g, -, hgn, hg⟩ := hK₀ (hp.mono (by omega) (by omega))
    ((isQuasiPath_of_geodesic hγ).mono (by omega) (by omega)) (by rw [hγ₀, h₁])
    (by rw [hγm, h₁])
  obtain ⟨g', -, hgn', hg'⟩ := hK₀ ((isQuasiPath_of_geodesic hγ').mono (by omega) (by omega))
    (hq.mono (by omega) (by omega)) (by rw [hγ₀', h₁]) (by rw [hγn', h₁])
  have h₂ := hg i him
  have h₃ := hgn i
  generalize g i = s at *
  -- `s` is large
  have h₄ : c + r ≤ s := by
    have h₅ := hp.le 0 i (Nat.zero_le _) him
    have h₆ : i ≤ (κ + 1) * d (p 0) (p i) := by rw [add_mul]; omega
    have := Nat.le_of_mul_le_mul_left (hi.trans h₆) (Nat.succ_pos κ)
    have := hd.triangle (p 0) (γ s) (p i)
    have := hd.comm (γ s) (p i)
    have := hγ 0 s (Nat.zero_le _) h₃
    rw [hγ₀] at this
    omega
  have h₅ := hγ 0 s (Nat.zero_le _) h₃
  have h₆ := hγ s _ h₃ le_rfl
  rw [hγ₀] at h₅
  rw [hγm] at h₆
  have h₇ := hd.triangle (p 0) (q 0) (p m)
  have h₈ := hd.triangle (q 0) (q n) (p m)
  have h₉ := hd.triangle (q 0) (p m) (q n)
  have h₁₀ := hd.comm (p m) (q n)
  obtain ⟨u, hu⟩ : ∃ u, u + (d (p 0) (p m) - s) = d (q 0) (q n) :=
    ⟨_, Nat.sub_add_cancel (by omega)⟩
  have h₁₁ := hγ' 0 u (Nat.zero_le _) (by omega)
  have h₁₂ := hγ' u _ (by omega) le_rfl
  rw [hγ₀'] at h₁₁
  rw [hγn'] at h₁₂
  have h₁₃ := hd.four_point (γ s) (q 0) (p 0) (p m)
  have h₁₄ := hd.four_point (γ s) (γ' u) (q 0) (q n)
  have h₁₅ := hd.triangle (γ s) (p m) (q n)
  have h₁₆ := hd.comm (γ s) (p 0)
  have h₁₇ := hd.comm (q 0) (p 0)
  have h₁₈ := hd.comm (γ' u) (q 0)
  have h₁₉ : d (γ s) (γ' u) ≤ r + 4 * δ := by omega
  refine ⟨g' u, hgn' u, ?_⟩
  have := hg' u (by omega)
  have := hd.triangle (p i) (γ s) (q (g' u))
  have := hd.triangle (γ s) (γ' u) (q (g' u))
  omega

end Gersten
