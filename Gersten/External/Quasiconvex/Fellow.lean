module

public import Gersten.External.Flaring.Bigon
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Fellow travelling

Two quasi-geodesics with nearby endpoints stay close along a monotone map.
-/

@[expose] public section

namespace Gersten

variable {X : Type*} {d : X → X → ℕ} {δ M κ : ℕ}

/-- `p` is a path of length `n` with steps at most `M` and distortion at most `κ`. -/
structure IsQuasiPath (d : X → X → ℕ) (M κ n : ℕ) (p : ℕ → X) : Prop where
  step : ∀ i < n, d (p i) (p (i + 1)) ≤ M
  le : ∀ i j, i ≤ j → j ≤ n → j ≤ i + κ * d (p i) (p j)

namespace IsQuasiPath

variable {n m : ℕ} {p q : ℕ → X}

lemma mono {M' κ' : ℕ} (hp : IsQuasiPath d M κ n p) (hM : M ≤ M') (hκ : κ ≤ κ') :
    IsQuasiPath d M' κ' n p :=
  ⟨fun i hi ↦ (hp.step i hi).trans hM, fun i j hij hj ↦
    (hp.le i j hij hj).trans (Nat.add_le_add_left (Nat.mul_le_mul_right _ hκ) _)⟩

lemma dist_le (hd : IsHypDist d δ) (hp : IsQuasiPath d M κ n p) {i j : ℕ} (hij : i ≤ j)
    (hj : j ≤ n) : d (p i) (p j) ≤ M * (j - i) :=
  IsSides.dist_le (D := Unit) (len := fun _ ↦ n) (y := fun _ ↦ p) hd
    ⟨fun _ ↦ hp.step, fun _ ↦ hp.le⟩ (e := ()) hij hj

lemma reverse (hd : IsHypDist d δ) (hp : IsQuasiPath d M κ n p) :
    IsQuasiPath d M κ n fun i ↦ p (n - i) := by
  refine ⟨fun i hi ↦ ?_, fun i j hij hj ↦ ?_⟩
  · rw [hd.comm, show n - i = n - (i + 1) + 1 by omega]
    exact hp.step _ (by omega)
  · have := hp.le (n - j) (n - i) (by omega) (by omega)
    rw [hd.comm]
    omega

lemma drop (hp : IsQuasiPath d M κ n p) {a : ℕ} (ha : a ≤ n) :
    IsQuasiPath d M κ (n - a) fun i ↦ p (a + i) :=
  ⟨fun i hi ↦ hp.step (a + i) (by omega), fun i j hij hj ↦ by
    have := hp.le (a + i) (a + j) (by omega) (by omega)
    omega⟩

lemma take (hp : IsQuasiPath d M κ n p) (h : m ≤ n) : IsQuasiPath d M κ m p :=
  ⟨fun i hi ↦ hp.step i (by omega), fun i j hij hj ↦ hp.le i j hij (by omega)⟩

end IsQuasiPath

/-- The distance `d / s`, rounded up. -/
private lemma isHypDist_ceil (hd : IsHypDist d δ) {s : ℕ} (hs : 1 ≤ s) :
    IsHypDist (fun x y ↦ (d x y + (s - 1)) / s) (δ + 1) := by
  have h0 : 0 < s := hs
  have lo (a : ℕ) : a ≤ s * ((a + (s - 1)) / s) := by
    have := Nat.lt_mul_div_succ (a + (s - 1)) h0
    rw [mul_add] at this
    omega
  have up {a b : ℕ} (h : a ≤ s * b) : (a + (s - 1)) / s ≤ b :=
    Nat.lt_succ_iff.mp ((Nat.div_lt_iff_lt_mul h0).mpr (by rw [Nat.succ_mul, mul_comm b]; omega))
  refine ⟨fun x y ↦ ?_, fun x y ↦ by simp only [hd.comm], fun x y z ↦ ?_, fun x y k hk ↦ ?_,
    fun x y z w ↦ ?_⟩
  · rw [← hd.eq_zero]
    refine ⟨fun h ↦ ?_, fun h ↦ ?_⟩
    · have := lo (d x y)
      rw [h] at this
      omega
    · rw [h]
      exact Nat.div_eq_of_lt (by omega)
  · refine up ?_
    have := hd.triangle x y z
    have := lo (d x y)
    have := lo (d y z)
    rw [mul_add]
    omega
  · obtain h | h := le_total (s * k) (d x y)
    · obtain ⟨z, h₁, h₂⟩ := hd.exists_between x y (s * k) h
      refine ⟨z, ?_, ?_⟩
      · rw [h₁, Nat.mul_add_div h0, Nat.div_eq_of_lt (by omega), add_zero]
      · rw [h₂, show d x y - s * k + (s - 1) = d x y + (s - 1) - s * k by omega,
          Nat.sub_mul_div]
    · refine ⟨y, ?_, ?_⟩
      · exact (up h).antisymm hk
      · rw [(hd.eq_zero y y).mpr rfl]
        rw [Nat.div_eq_of_lt (by omega)]
        have := up h
        omega
  · have h₁ := hd.four_point x y z w
    have a₁ := lo (d x z)
    have a₂ := lo (d y w)
    have a₃ := lo (d x w)
    have a₄ := lo (d y z)
    have b (a : ℕ) : s * ((a + (s - 1)) / s) ≤ a + (s - 1) := Nat.mul_div_le _ _
    have b₁ := b (d x y)
    have b₂ := b (d z w)
    have h2 : 2 * δ ≤ s * (2 * δ) := Nat.le_mul_of_pos_left _ h0
    refine Nat.le_of_mul_le_mul_left ?_ h0
    rcases le_max_iff.mp (Nat.sub_le_iff_le_add.mpr h₁) with h | h
    · refine le_trans ?_ (Nat.mul_le_mul_left s (Nat.add_le_add_right (le_max_left _ _) _))
      simp only [mul_add] at *
      omega
    · refine le_trans ?_ (Nat.mul_le_mul_left s (Nat.add_le_add_right (le_max_right _ _) _))
      simp only [mul_add] at *
      omega

/-- Two quasi-geodesics whose endpoints are at distance at most `r` stay close along a monotone
map that takes endpoints to endpoints. -/
theorem IsHypDist.exists_fellow (hd : IsHypDist d δ) (M κ r : ℕ) : ∃ K, ∀ {m n : ℕ} {p q : ℕ → X},
    IsQuasiPath d M κ m p → IsQuasiPath d M κ n q → d (p 0) (q 0) ≤ r → d (p m) (q n) ≤ r →
      ∃ g : ℕ → ℕ, Monotone g ∧ (∀ i, g i ≤ n) ∧ ∀ i ≤ m, d (p i) (q (g i)) ≤ K := by
  obtain ⟨s, hs⟩ : ∃ s, s = r + 1 := ⟨_, rfl⟩
  have h0 : 0 < s := by omega
  have hd' := isHypDist_ceil hd (s := s) (by omega)
  have lo (a : ℕ) : a ≤ s * ((a + (s - 1)) / s) := by
    have := Nat.lt_mul_div_succ (a + (s - 1)) h0
    rw [mul_add] at this
    omega
  have up {a b : ℕ} (h : a ≤ s * b) : (a + (s - 1)) / s ≤ b :=
    Nat.lt_succ_iff.mp ((Nat.div_lt_iff_lt_mul h0).mpr (by rw [Nat.succ_mul, mul_comm b]; omega))
  obtain ⟨ρ, c, hρ, hT⟩ := hd'.exists_tightBound M (κ := κ * s + 1) (by omega)
  refine ⟨s * (ρ + M * (2 * c)), fun {m n p q} hp hq h₁ h₂ ↦ ?_⟩
  have hq' := hq.reverse hd
  have key {n p} (hp : IsQuasiPath d M κ n p) :
      IsQuasiPath (fun x y ↦ (d x y + (s - 1)) / s) M (κ * s + 1) n p := by
    refine ⟨fun i hi ↦ up ((hp.step i hi).trans (Nat.le_mul_of_pos_left _ h0)), fun i j hij hj ↦ ?_⟩
    refine (hp.le i j hij hj).trans (Nat.add_le_add_left ?_ _)
    rw [add_mul, mul_assoc]
    exact (Nat.mul_le_mul_left κ (lo _)).trans (Nat.le_add_right _ _)
  have hp₁ := key hp
  have hq₁ := key hq'
  have hy : IsSides (fun x y ↦ (d x y + (s - 1)) / s) M (κ * s + 1)
      (fun b : Bool ↦ if b then m else n) (fun b ↦ if b then p else fun i ↦ q (n - i)) :=
    ⟨by rintro (_ | _); exacts [hq₁.step, hp₁.step], by rintro (_ | _); exacts [hq₁.le, hp₁.le]⟩
  obtain ⟨g, hg, hg'⟩ := hT.exists_antitone hd' hy (e := true) (e' := false) (by simp)
    (a := 0) (b := m) (a' := 0) (b' := n) (by simp) (by simp) (by simp) (by simp)
    (up (by simp; nlinarith)) (up (by simp; nlinarith))
  refine ⟨fun i ↦ n - g (min i m), fun i j hij ↦ ?_, fun i ↦ Nat.sub_le _ _, fun i hi ↦ ?_⟩
  · have := hg (min i m) (min j m) (by simp) (by omega) (by simp)
    dsimp only
    omega
  · dsimp only
    rw [min_eq_left hi]
    have := (hg' i (by simp) hi).2.2
    simp only [ite_true, Bool.false_eq_true, ite_false] at this
    exact (lo _).trans (Nat.mul_le_mul_left s this)

end Gersten
