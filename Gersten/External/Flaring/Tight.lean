module

public import Gersten.External.Flaring.Path
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.Ring.Abs
import Mathlib.Data.Finset.Lattice.Fold
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Tight polygons

A polygon in a hyperbolic space has sides that are paths with uniformly bounded distortion. It is
tight if different sides are far apart, except at the corners. We bound the perimeter of a tight
polygon by a constant times the number of sides. The proof integrates a sum of cochains, one for
each side, that is supported near the interior of that side.
-/

@[expose] public section

open Finset

namespace Gersten

variable {X : Type*} {d : X → X → ℕ} {δ R M κ : ℕ}

/-- The cochain `2 r df`. -/
def cochain (f r : X → ℤ) (x z : X) : ℤ := (r x + r z) * (f z - f x)

lemma cochain_symm (f r : X → ℤ) (x z : X) : cochain f r z x = -cochain f r x z := by
  simp only [cochain]
  ring

lemma IsHypDist.dist_le_mul (hd : IsHypDist d δ) {p : ℕ → X} {n : ℕ}
    (hp : ∀ i < n, d (p i) (p (i + 1)) ≤ R) {i : ℕ} (hi : i ≤ n) : d (p 0) (p i) ≤ i * R := by
  induction i with
  | zero => rw [(hd.eq_zero _ _).mpr rfl]; omega
  | succ i ih =>
    have := hd.triangle (p 0) (p i) (p (i + 1))
    have := hp i hi
    have := ih (by omega)
    rw [Nat.succ_mul]
    omega

/-- The integral of a Lipschitz cochain over a short closed path is bounded. -/
lemma IsHypDist.cochain_le (hd : IsHypDist d δ) {f r : X → ℤ}
    (hf : ∀ x z, |f x - f z| ≤ κ * d x z) (hr : ∀ x z, |r x - r z| ≤ d x z) {x : X} {n : ℕ}
    {I : ℤ} (hn : n ≤ 7) (h : Path d R (cochain f r) x x n I) : I ≤ (98 * κ * R ^ 2 : ℕ) := by
  obtain ⟨p, hp0, hpn, hpR, rfl⟩ := h
  have e : ∑ i ∈ range n, cochain f r (p i) (p (i + 1)) =
      ∑ i ∈ range n,
        ((r (p i) - r (p 0)) + (r (p (i + 1)) - r (p 0))) * (f (p (i + 1)) - f (p i)) := by
    have := sum_range_sub (fun i ↦ f (p i)) n
    rw [hpn, hp0, sub_self] at this
    rw [← sub_eq_zero, ← sum_sub_distrib, ← mul_zero (2 * r (p 0)), ← this, mul_sum]
    exact sum_congr rfl fun i _ ↦ by simp only [cochain]; ring
  have key (i) (hi : i ≤ n) : |r (p i) - r (p 0)| ≤ 7 * R := by
    have h₁ := hd.dist_le_mul hpR hi
    have h₂ : i * R ≤ 7 * R := Nat.mul_le_mul_right _ (hi.trans hn)
    refine (hr _ _).trans ?_
    rw [hd.comm]
    exact_mod_cast h₁.trans h₂
  calc _ = _ := e
    _ ≤ ∑ i ∈ range n, (14 * κ * R ^ 2 : ℤ) := by
      refine sum_le_sum fun i hi ↦ (le_abs_self _).trans ?_
      have hi := mem_range.mp hi
      have h₁ := (abs_add_le _ _).trans (add_le_add (key i hi.le) (key (i + 1) hi))
      have h₂ : |f (p (i + 1)) - f (p i)| ≤ κ * R := by
        refine (hf _ _).trans (mul_le_mul_of_nonneg_left ?_ (by positivity))
        rw [hd.comm]
        exact_mod_cast hpR i hi
      rw [abs_mul]
      calc _ ≤ (7 * R + 7 * R : ℤ) * (κ * R) := mul_le_mul h₁ h₂ (abs_nonneg _) (by positivity)
        _ = _ := by ring
    _ ≤ _ := by
      rw [sum_const, card_range, nsmul_eq_mul]
      push_cast
      have : (n : ℤ) ≤ 7 := by exact_mod_cast hn
      calc _ ≤ 7 * (14 * κ * R ^ 2 : ℤ) := mul_le_mul_of_nonneg_right this (by positivity)
        _ = _ := by ring

/-- The cochain of a side: `f` is the coordinate on the side, extended to the space, and `r` is a
cutoff supported near the interior of the side. -/
private lemma exists_cochain (hd : IsHypDist d δ) {y : ℕ → X} {a b : ℕ} (hab : a ≤ b)
    (hy : ∀ i j, a ≤ i → i ≤ j → j ≤ b → j ≤ i + κ * d (y i) (y j)) (w : ℕ) :
    ∃ f r : X → ℤ, (∀ x z, |f x - f z| ≤ κ * d x z) ∧ (∀ x z, |r x - r z| ≤ d x z) ∧
      (∀ x, 0 ≤ r x ∧ r x ≤ w) ∧ (∀ i, a ≤ i → i ≤ b → f (y i) = i) ∧
      (∀ i, a < i → i < b → r (y i) = w) ∧
      ∀ x, r x ≠ 0 → ∃ i, a < i ∧ i < b ∧ d x (y i) < w := by
  have hne : (Icc a b).Nonempty := ⟨a, by simpa using hab⟩
  let f (x : X) : ℕ := (Icc a b).inf' hne fun i ↦ i + κ * d x (y i)
  let r (x : X) : ℕ := (Ioo a b).sup fun i ↦ w - d x (y i)
  have hf (x z) : f x ≤ f z + κ * d x z := by
    obtain ⟨i, hi, h⟩ := exists_mem_eq_inf' hne fun i ↦ i + κ * d z (y i)
    refine (inf'_le _ hi).trans ?_
    have : f z = _ := h
    rw [this, add_assoc, ← mul_add, add_comm (d z (y i))]
    exact Nat.add_le_add_left (Nat.mul_le_mul_left _ (hd.triangle _ _ _)) _
  have hr (x z) : r x ≤ r z + d x z := by
    refine Finset.sup_le fun i hi ↦ ?_
    have h₁ : w - d z (y i) ≤ r z := le_sup (f := fun i ↦ w - d z (y i)) hi
    have := hd.triangle z x (y i)
    rw [hd.comm z x] at this
    omega
  refine ⟨fun x ↦ f x, fun x ↦ r x, fun x z ↦ ?_, fun x z ↦ ?_, fun x ↦ ⟨by positivity, ?_⟩,
    fun i h₁ h₂ ↦ ?_, fun i h₁ h₂ ↦ ?_, fun x hx ↦ ?_⟩
  · have h₁ := hf x z
    have h₂ := hf z x
    rw [hd.comm z x] at h₂
    rw [abs_le]
    zify at h₁ h₂
    constructor <;> linarith
  · have h₁ := hr x z
    have h₂ := hr z x
    rw [hd.comm z x] at h₂
    dsimp only
    rw [abs_le]
    omega
  · exact Nat.cast_le.mpr (Finset.sup_le fun i _ ↦ Nat.sub_le _ _)
  · refine congrArg Nat.cast (le_antisymm ?_ (le_inf' _ _ fun j hj ↦ ?_))
    · refine (inf'_le _ (mem_Icc.mpr ⟨h₁, h₂⟩)).trans ?_
      simp [(hd.eq_zero _ _).mpr rfl]
    · obtain ⟨h₃, h₄⟩ := mem_Icc.mp hj
      obtain h | h := le_total i j
      · omega
      · have := hy j i h₃ h h₂
        rwa [hd.comm] at this
  · refine congrArg Nat.cast (le_antisymm (Finset.sup_le fun i _ ↦ Nat.sub_le _ _) ?_)
    refine le_trans ?_ (le_sup (f := fun j ↦ w - d (y i) (y j)) (mem_Ioo.mpr ⟨h₁, h₂⟩))
    simp [(hd.eq_zero _ _).mpr rfl]
  · by_contra! h
    refine hx (congrArg Nat.cast ((Finset.sup_eq_bot_iff _ _).mpr fun i hi ↦ ?_))
    obtain ⟨h₁, h₂⟩ := mem_Ioo.mp hi
    exact Nat.sub_eq_zero_of_le (h i h₁ h₂)

/-- A family of paths `y e` of length `len e` with bounded distortion. -/
structure IsSides {D : Type*} (d : X → X → ℕ) (M κ : ℕ) (len : D → ℕ) (y : D → ℕ → X) : Prop where
  step : ∀ e i, i < len e → d (y e i) (y e (i + 1)) ≤ M
  le : ∀ e i j, i ≤ j → j ≤ len e → j ≤ i + κ * d (y e i) (y e j)

/-- Consecutive elements of a cyclic list satisfy `J`. -/
def IsCyc {D : Type*} (J : D → D → Prop) : List D → Prop
  | [] => True
  | e :: l => List.IsChain J (e :: (l ++ [e]))

variable {D : Type*} {len : D → ℕ} {y : D → ℕ → X}

/-- The end of a side is close to the start of another side. -/
def Corner (d : X → X → ℕ) (ρ : ℕ) (y : D → ℕ → X) (a b : D → ℕ) (e e' : D) : Prop :=
  d (y e (b e)) (y e' (a e')) ≤ ρ

/-- A tight polygon with corners of size `ρ` has perimeter at most `c` times the number of sides.
Tight means that the interior of a side is not `ρ`-close to another side. -/
def TightBound (d : X → X → ℕ) (M κ ρ c : ℕ) : Prop :=
  ∀ (D : Type) (len : D → ℕ) (y : D → ℕ → X), IsSides d M κ len y → ∀ (L : List D) (a b : D → ℕ),
    (∀ e ∈ L, a e ≤ b e ∧ b e ≤ len e) → IsCyc (Corner d ρ y a b) L →
    (∀ e ∈ L, ∀ e' ∈ L, e ≠ e' → ∀ i j, a e < i → i < b e → a e' ≤ j → j ≤ b e' →
      ρ < d (y e i) (y e' j)) → (L.map fun e ↦ b e - a e).sum ≤ c * L.length

private lemma sum_cutoff_ge {a b w : ℕ} {r : ℕ → ℤ} (h₀ : ∀ i, 0 ≤ r i)
    (hr : ∀ i, a < i → i < b → r i = w) :
    2 * w * (b - a : ℕ) - 4 * w ≤ ∑ i ∈ Ico a b, (r i + r (i + 1)) := by
  have h : ∑ i ∈ Ico a b, (2 * w - (if i = a then (2 * w : ℤ) else 0) -
      (if i = b - 1 then (2 * w : ℤ) else 0))
      ≤ ∑ i ∈ Ico a b, (r i + r (i + 1)) := by
    refine sum_le_sum fun i hi ↦ ?_
    obtain ⟨h₁, h₂⟩ := mem_Ico.mp hi
    have := h₀ i
    have := h₀ (i + 1)
    split_ifs with h₃ h₄ h₄
    · omega
    · omega
    · omega
    · rw [hr i (by omega) (by omega), hr (i + 1) (by omega) (by omega)]
      omega
  refine le_trans ?_ h
  rw [sum_sub_distrib, sum_sub_distrib, sum_const, Nat.card_Ico, nsmul_eq_mul, sum_ite_eq',
    sum_ite_eq']
  have : (0 : ℤ) ≤ 2 * w := by positivity
  rw [mul_comm ((b - a : ℕ) : ℤ)]
  split_ifs <;> linarith

/-- The perimeter of a tight polygon is at most linear in the number of its sides. -/
theorem IsHypDist.exists_tightBound (hd : IsHypDist d δ) (M : ℕ) (hκ : 1 ≤ κ) :
    ∃ ρ c : ℕ, 1 ≤ ρ ∧ TightBound d M κ ρ c := by
  classical
  obtain ⟨R, hR₁, hR₂, hR₃⟩ : ∃ R, 2 * δ ≤ R ∧ M ≤ R ∧ 1 ≤ R :=
    ⟨2 * δ + M + 1, by omega, by omega, by omega⟩
  obtain ⟨w, hw⟩ : ∃ w, w = 98 * κ * R ^ 2 := ⟨_, rfl⟩
  obtain ⟨q, hq⟩ : ∃ q, q = 196 * κ * R + 14 := ⟨_, rfl⟩
  have hρ : q * R = 2 * w + 14 * R := by rw [hq, hw]; ring
  refine ⟨q * R, 4 * w + q * (2 * w * (κ * R)) + w * q, by omega,
    fun D len y hy L a b hab hcyc hfar ↦ ?_⟩
  have hw₀ : 1 ≤ w := hw ▸ Nat.mul_pos (Nat.mul_pos (by norm_num) hκ) (pow_pos hR₃ 2)
  have hex (e) : ∃ f r : X → ℤ, e ∈ L → (∀ x z, |f x - f z| ≤ κ * d x z) ∧
      (∀ x z, |r x - r z| ≤ d x z) ∧ (∀ x, 0 ≤ r x ∧ r x ≤ w) ∧
      (∀ i, a e ≤ i → i ≤ b e → f (y e i) = i) ∧ (∀ i, a e < i → i < b e → r (y e i) = w) ∧
      ∀ x, r x ≠ 0 → ∃ i, a e < i ∧ i < b e ∧ d x (y e i) < w := by
    by_cases he : e ∈ L
    · obtain ⟨f, r, h⟩ := exists_cochain hd (hab e he).1 (y := y e) (κ := κ)
        (fun i j _ h h' ↦ hy.le e i j h (h'.trans (hab e he).2)) w
      exact ⟨f, r, fun _ ↦ h⟩
    · exact ⟨0, 0, fun h ↦ absurd h he⟩
  choose f r hf hr hrw hfy hry hrs using hex
  let Θ (x z : X) : ℤ := ∑ e ∈ L.toFinset, cochain (f e) (r e) x z
  -- near any point at most one of the cochains is nonzero
  have hact (h0 : ∃ e, e ∈ L) (x : X) : ∃ e ∈ L, ∀ u v, d x u ≤ 7 * R → d x v ≤ 7 * R →
      Θ u v = cochain (f e) (r e) u v := by
    obtain ⟨e, he, h⟩ : ∃ e ∈ L, ∀ e' ∈ L, e' ≠ e → ∀ z, d x z ≤ 7 * R → r e' z = 0 := by
      by_cases h : ∃ e ∈ L, ∃ z, d x z ≤ 7 * R ∧ r e z ≠ 0
      · obtain ⟨e, he, z, hz, hz'⟩ := h
        refine ⟨e, he, fun e' he' hne z' hz'' ↦ ?_⟩
        by_contra h
        obtain ⟨i, h₁, h₂, h₃⟩ := hrs e he z hz'
        obtain ⟨j, h₄, h₅, h₆⟩ := hrs e' he' z' h
        have := hfar e he e' he' hne.symm i j h₁ h₂ h₄.le h₅.le
        have := hd.triangle (y e i) z (y e' j)
        have := hd.triangle z z' (y e' j)
        have := hd.triangle z x z'
        have := hd.comm (y e i) z
        have := hd.comm z x
        omega
      · push Not at h
        obtain ⟨e, he⟩ := h0
        exact ⟨e, he, fun e' he' _ z hz ↦ h e' he' z hz⟩
    refine ⟨e, he, fun u v hu hv ↦ sum_eq_single_of_mem e (List.mem_toFinset.mpr he)
      fun e' he' hne ↦ ?_⟩
    rw [cochain, h e' (List.mem_toFinset.mp he') hne u hu, h e' (List.mem_toFinset.mp he') hne v hv]
    simp
  have hclosed (h0 : ∃ e, e ∈ L) (x n I) (hn : n ≤ 7) (h : Path d R Θ x x n I) : I ≤ w := by
    obtain ⟨p, hp0, hpn, hpR, rfl⟩ := h
    obtain ⟨e, he, h⟩ := hact h0 x
    have key (i) (hi : i ≤ n) : d x (p i) ≤ 7 * R := by
      rw [← hp0]
      exact (hd.dist_le_mul hpR hi).trans (Nat.mul_le_mul_right _ (hi.trans hn))
    rw [hw]
    refine hd.cochain_le (hf e he) (hr e he) hn ⟨p, hp0, hpn, hpR, sum_congr rfl fun i hi ↦ ?_⟩
    have := mem_range.mp hi
    exact (h _ _ (key i this.le) (key (i + 1) this)).symm
  have hjump (h0 : ∃ e, e ∈ L) (x z) (h : d x z ≤ R) : -(2 * w * (κ * R) : ℤ) ≤ Θ x z := by
    obtain ⟨e, he, h'⟩ := hact h0 x
    rw [h' x z (by rw [(hd.eq_zero _ _).mpr rfl]; omega) (by omega), cochain]
    refine (abs_le.mp ?_).1
    rw [abs_mul]
    refine mul_le_mul ?_ ?_ (abs_nonneg _) (by positivity)
    · have := hrw e he x
      have := hrw e he z
      rw [abs_le]
      omega
    · refine (hf e he _ _).trans (mul_le_mul_of_nonneg_left ?_ (by positivity))
      rw [hd.comm]
      exact_mod_cast h
  have hside (e) (he : e ∈ L) : ∃ I, Path d R Θ (y e (a e)) (y e (b e)) (b e - a e) I ∧
      2 * w * (b e - a e : ℕ) - 4 * w ≤ I := by
    refine ⟨_, .of_segment (hab e he).1 fun i _ hi ↦
      (hy.step e i (hi.trans_le (hab e he).2)).trans hR₂, ?_⟩
    refine (sum_cutoff_ge (fun i ↦ (hrw e he (y e i)).1) (hry e he)).trans_eq ?_
    refine sum_congr rfl fun i hi ↦ ?_
    obtain ⟨h₁, h₂⟩ := mem_Ico.mp hi
    have h₀ (e') (he' : e' ∈ L) (hne : e' ≠ e) (i) (h₁ : a e ≤ i) (h₂ : i ≤ b e) :
        r e' (y e i) = 0 := by
      by_contra h
      obtain ⟨j, h₃, h₄, h₅⟩ := hrs e' he' _ h
      have := hfar e' he' e he hne j i h₃ h₄ h₁ h₂
      rw [hd.comm] at this
      omega
    refine .symm ((sum_eq_single_of_mem e (List.mem_toFinset.mpr he) fun e' he' hne ↦ ?_).trans ?_)
    · rw [cochain, h₀ e' (List.mem_toFinset.mp he') hne i h₁ h₂.le,
        h₀ e' (List.mem_toFinset.mp he') hne (i + 1) (by omega) h₂]
      simp
    · rw [cochain, hfy e he i h₁ h₂.le, hfy e he (i + 1) (by omega) h₂]
      push_cast
      ring
  have hcorner (e) (he : e ∈ L) (e') (h : Corner d (q * R) y a b e e') :
      ∃ I, Path d R Θ (y e (a e)) (y e' (a e')) (b e - a e + q) I ∧
        2 * w * (b e - a e : ℕ) - (4 * w + q * (2 * w * (κ * R)) : ℕ) ≤ I := by
    obtain ⟨I, hI, hI'⟩ := hside e he
    obtain ⟨J, hJ⟩ := hd.exists_path Θ q h
    refine ⟨_, hI.trans hJ, ?_⟩
    obtain ⟨p, -, -, hpR, rfl⟩ := hJ
    have := sum_le_sum fun i hi ↦ hjump ⟨e, he⟩ _ _ (hpR i (mem_range.mp hi))
    rw [sum_const, card_range, nsmul_eq_mul] at this
    push_cast
    linarith
  have hchain (l : List D) (e z) (hl : ∀ x ∈ e :: l, x ∈ L)
      (h : List.IsChain (Corner d (q * R) y a b) (e :: (l ++ [z]))) :
      ∃ I, Path d R Θ (y e (a e)) (y z (a z)) (((e :: l).map fun e ↦ b e - a e).sum +
          q * (e :: l).length) I ∧ 2 * w * ((e :: l).map fun e ↦ b e - a e).sum -
        (e :: l).length * (4 * w + q * (2 * w * (κ * R)) : ℕ) ≤ I := by
    induction l generalizing e with
    | nil =>
      obtain ⟨I, h₁, h₂⟩ := hcorner e (hl e (by simp)) z (by simpa using h)
      exact ⟨I, by simpa using h₁, by simpa using h₂⟩
    | cons e' l ih =>
      rw [List.cons_append, List.isChain_cons_cons] at h
      obtain ⟨I, h₁, h₂⟩ := hcorner e (hl e (by simp)) e' h.1
      obtain ⟨J, h₃, h₄⟩ := ih e' (fun x hx ↦ hl x (List.mem_cons_of_mem _ hx)) h.2
      refine ⟨I + J, ?_, ?_⟩
      · convert h₁.trans h₃ using 1
        rw [List.map_cons, List.sum_cons, List.length_cons]
        ring
      · rw [List.map_cons, List.sum_cons, List.length_cons]
        push_cast at h₂ h₄ ⊢
        linarith
  cases L with
  | nil => simp
  | cons e l =>
    obtain ⟨I, h₁, h₂⟩ := hchain l e e (fun _ h ↦ h) hcyc
    have h₃ := hd.integral_le hR₁ (fun x z ↦ by
      simp only [Θ, cochain_symm (z := z), sum_neg_distrib]) (hclosed ⟨e, by simp⟩) h₁
    generalize ((e :: l).map fun e ↦ b e - a e).sum = s at *
    generalize (e :: l).length = n at *
    have h₄ : (w : ℤ) * s ≤ (4 * w + q * (2 * w * (κ * R)) + w * q : ℕ) * n := by
      push_cast at h₂ h₃ ⊢
      linarith
    have h₅ : s ≤ w * s := Nat.le_mul_of_pos_left _ hw₀
    exact h₅.trans (by exact_mod_cast h₄)

end Gersten
