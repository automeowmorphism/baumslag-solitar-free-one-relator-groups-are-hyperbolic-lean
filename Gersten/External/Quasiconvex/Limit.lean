module

public import Gersten.External.Quasiconvex.Cut
import Mathlib.Order.Filter.Ultrafilter.Basic
import Mathlib.Algebra.Group.Pointwise.Set.Finite
import Mathlib.Tactic.Group

/-!
# From strips to ladders

Strips of increasing size have a limit, after a translation that moves their centers to a finite
set. The limit is a two-sided ladder.
-/

@[expose] public section

open HNNExtension Filter

open scoped Pointwise

namespace Gersten

variable {H : Type*} [Group H] {A B : Subgroup H} {φ : A ≃* B} {P : Subgroup H} {ι : Type*}
  [DecidableEq ι] {e : FreeGroup ι ≃* A} {d : H → H → ℕ} {δ M κ K C : ℕ} {l : ℕ → ℕ}

variable (φ P e d) in
/-- The part `0 ≤ j ≤ n`, `|k| ≤ n` of a two-sided strip. -/
structure IsPiece (K C : ℕ) (l : ℕ → ℕ) (n : ℕ) (v : ℕ → HNNExtension H A B φ) (ε : ℕ → Bool)
    (x : ℕ → ℤ → FreeGroup ι) : Prop where
  level_in : ∀ j ≤ n, level φ P (v j * (inLetter φ (ε j))⁻¹) = j
  level_out : ∀ j ≤ n, level φ P (v j * outLetter φ (ε j)) = j + 1
  start : ∃ h, d 1 h ≤ K ∧ v 0 = of h * inLetter φ (ε 0)
  one : ∀ j ≤ n, x j 0 = 1
  add : ∀ j ≤ n, ∀ i i' i'' : ℤ, -n ≤ i → i ≤ i' → i' ≤ i'' → i'' ≤ n →
    len (x j i) (x j i') + len (x j i') (x j i'') = len (x j i) (x j i'')
  step : ∀ j < n, ∀ k : ℤ, -n ≤ k → k ≤ n → ∃ h, d 1 h ≤ K ∧
    (v j * edgeHom φ e (x j k))⁻¹ * (v (j + 1) * edgeHom φ e (x (j + 1) k)) =
      outLetter φ (ε j) * of h * inLetter φ (ε (j + 1))
  base : ∀ k : ℤ, -n ≤ k → k ≤ n → ∃ h, d 1 h ≤ K ∧
    v 0 * edgeHom φ e (x 0 k) * (of h * inLetter φ (ε 0))⁻¹ ∈ withT φ P
  jump : ∀ k : ℤ, -n ≤ k → k < n → len (x 0 k) (x 0 (k + 1)) ≤ K
  far : ∀ i i' : ℤ, -n ≤ i → i ≤ i' → i' ≤ n → i' ≤ i + (K * len (x 0 i) (x 0 i') + K)
  contract : ∀ r j i, ∀ a b : ℤ, j + i ≤ n → -n ≤ a → a ≤ n → -n ≤ b → b ≤ n →
    len (x j a) (x j b) ≤ r →
    l r ≤ i → len (x (j + i) a) (x (j + i) b) ≤ C

variable (φ d) in
/-- The vertical steps of a strip. -/
def steps (K : ℕ) : Set (HNNExtension H A B φ) :=
  {g | ∃ h ε ε', d 1 h ≤ K ∧ g = outLetter φ ε * of h * inLetter φ ε'}

variable (φ d) in
/-- The first points of a strip, up to translation. -/
def starts (K : ℕ) : Set (HNNExtension H A B φ) := {g | ∃ h ε, d 1 h ≤ K ∧ g = of h * inLetter φ ε}

omit [DecidableEq ι] in
lemma finite_steps (hd : ∀ r, {x | d 1 x ≤ r}.Finite) (K : ℕ) : (steps φ d K).Finite := by
  refine (((hd K).prod (Set.finite_univ (α := Bool × Bool))).image
    fun p ↦ outLetter φ p.2.1 * of p.1 * inLetter φ p.2.2).subset ?_
  rintro _ ⟨h, ε, ε', hh, rfl⟩
  exact ⟨(h, ε, ε'), ⟨hh, trivial⟩, rfl⟩

omit [DecidableEq ι] in
lemma finite_starts (hd : ∀ r, {x | d 1 x ≤ r}.Finite) (K : ℕ) : (starts φ d K).Finite := by
  refine (((hd K).prod (Set.finite_univ (α := Bool))).image
    fun p ↦ of p.1 * inLetter φ p.2).subset ?_
  rintro _ ⟨h, ε, hh, rfl⟩
  exact ⟨(h, ε), ⟨hh, trivial⟩, rfl⟩

omit [DecidableEq ι] in
lemma edgeHom_mul_inLetter_inv (ε : Bool) (w : FreeGroup ι) :
    edgeHom φ e w * (inLetter φ ε)⁻¹ = (inLetter φ ε)⁻¹ * of (edge φ e (!ε) w) := by
  rw [mul_inv_eq_iff_eq_mul, mul_assoc, edge_mul_inLetter, inv_mul_cancel_left]

/-- A wide strip contains a piece. -/
private lemma IsStrip.exists_isPiece {N L : ℕ} {v : ℕ → HNNExtension H A B φ} {ε : ℕ → Bool}
    {x : ℕ → ℕ → FreeGroup ι} (h : IsStrip φ P e d K N L v ε x)
    (hc : ∀ r j i a b, j + i ≤ N → a ≤ L → b ≤ L → len (x j a) (x j b) ≤ r → l r ≤ i →
      len (x (j + i) a) (x (j + i) b) ≤ C) {n : ℕ} (hN : n ≤ N) (hL : 2 * n ≤ L) :
    ∃ v x, IsPiece φ P e d K C l n v ε x := by
  obtain ⟨h₀, hh₀, hm⟩ := h.base n (by omega)
  obtain ⟨m, hm'⟩ : ∃ m, m = v 0 * edgeHom φ e (x 0 n) * (of h₀ * inLetter φ (ε 0))⁻¹ := ⟨_, rfl⟩
  rw [← hm'] at hm
  have hpt (j k) : m⁻¹ * v j * edgeHom φ e (x j n) *
      edgeHom φ e ((x j n)⁻¹ * x j (n + k : ℤ).toNat) =
        m⁻¹ * (v j * edgeHom φ e (x j (n + k : ℤ).toNat)) := by
    simp [mul_assoc]
  refine ⟨fun j ↦ m⁻¹ * v j * edgeHom φ e (x j n), fun j k ↦ (x j n)⁻¹ * x j (n + k : ℤ).toNat,
    fun j hj ↦ ?_, fun j hj ↦ ?_, ⟨h₀, hh₀, ?_⟩, fun j hj ↦ ?_, fun j hj i i' i'' h₁ h₂ h₃ h₄ ↦ ?_,
      fun j hj k h₁ h₂ ↦ ?_, fun k h₁ h₂ ↦ ?_, fun k h₁ h₂ ↦ ?_, fun i i' h₁ h₂ h₃ ↦ ?_,
        fun r j i a b h₁ h₂ h₃ h₄ h₅ h₆ h₇ ↦ ?_⟩
  · rw [mul_assoc, edgeHom_mul_inLetter_inv, ← mul_assoc, level_mul_of, mul_assoc,
      level_mul (inv_mem hm), h.level_in j (by omega)]
  · rw [mul_assoc, edgeHom_mul_outLetter, ← mul_assoc, level_mul_of, mul_assoc,
      level_mul (inv_mem hm), h.level_out j (by omega)]
  · rw [mul_assoc, inv_mul_eq_iff_eq_mul, hm', inv_mul_cancel_right]
  · simp
  · simp only [len_mul_left]
    exact h.add j (by omega) _ _ _ (by omega) (by omega) (by omega)
  · obtain ⟨g, hg, hg'⟩ := h.step j (by omega) (n + k : ℤ).toNat (by omega)
    refine ⟨g, hg, ?_⟩
    rw [hpt, hpt, ← hg']
    group
  · obtain ⟨g, hg, hg'⟩ := h.base (n + k : ℤ).toNat (by omega)
    refine ⟨g, hg, ?_⟩
    rw [hpt, mul_assoc]
    exact mul_mem (inv_mem hm) hg'
  · simp only [len_mul_left]
    rw [show (n + (k + 1) : ℤ).toNat = (n + k : ℤ).toNat + 1 by omega]
    exact h.jump _ (by omega)
  · simp only [len_mul_left]
    have := h.far (n + i : ℤ).toNat (n + i' : ℤ).toNat (by omega) (by omega)
    omega
  · simp only [len_mul_left] at h₆ ⊢
    exact hc r j i _ _ (by omega) (by omega) (by omega) h₆ h₇

private lemma IsPiece.congr {n m : ℕ} {v v' : ℕ → HNNExtension H A B φ} {ε ε' : ℕ → Bool}
    {x x' : ℕ → ℤ → FreeGroup ι} (h : IsPiece φ P e d K C l n v ε x) (hm : m ≤ n)
    (hv : ∀ j ≤ m, v j = v' j) (hε : ∀ j ≤ m, ε j = ε' j)
    (hx : ∀ j ≤ m, ∀ k ∈ Set.Icc (-m : ℤ) m, x j k = x' j k) :
    IsPiece φ P e d K C l m v' ε' x' := by
  refine ⟨fun j hj ↦ ?_, fun j hj ↦ ?_, ?_, fun j hj ↦ ?_, fun j hj i i' i'' h₁ h₂ h₃ h₄ ↦ ?_,
      fun j hj k h₁ h₂ ↦ ?_, fun k h₁ h₂ ↦ ?_, fun k h₁ h₂ ↦ ?_, fun i i' h₁ h₂ h₃ ↦ ?_,
        fun r j i a b h₁ h₂ h₃ h₄ h₅ h₆ h₇ ↦ ?_⟩
  · rw [← hv j hj, ← hε j hj]
    exact h.level_in j (by omega)
  · rw [← hv j hj, ← hε j hj]
    exact h.level_out j (by omega)
  · rw [← hv 0 (by omega), ← hε 0 (by omega)]
    exact h.start
  · rw [← hx j hj 0 ⟨by omega, by omega⟩]
    exact h.one j (by omega)
  · rw [← hx j hj i ⟨by omega, by omega⟩, ← hx j hj i' ⟨by omega, by omega⟩,
      ← hx j hj i'' ⟨by omega, by omega⟩]
    exact h.add j (by omega) _ _ _ (by omega) h₂ h₃ (by omega)
  · rw [← hx j hj.le k ⟨h₁, h₂⟩, ← hx (j + 1) hj k ⟨h₁, h₂⟩, ← hv j hj.le, ← hv (j + 1) hj,
      ← hε j hj.le, ← hε (j + 1) hj]
    exact h.step j (by omega) k (by omega) (by omega)
  · rw [← hx 0 (by omega) k ⟨h₁, h₂⟩, ← hv 0 (by omega), ← hε 0 (by omega)]
    exact h.base k (by omega) (by omega)
  · rw [← hx 0 (by omega) k ⟨h₁, h₂.le⟩, ← hx 0 (by omega) (k + 1) ⟨by omega, by omega⟩]
    exact h.jump k (by omega) (by omega)
  · rw [← hx 0 (by omega) i ⟨h₁, by omega⟩, ← hx 0 (by omega) i' ⟨by omega, by omega⟩]
    exact h.far i i' (by omega) h₂ (by omega)
  · rw [← hx j (by omega) a ⟨h₂, h₃⟩, ← hx j (by omega) b ⟨h₄, h₅⟩] at h₆
    rw [← hx _ h₁ a ⟨h₂, h₃⟩, ← hx _ h₁ b ⟨h₄, h₅⟩]
    exact h.contract r j i a b (by omega) (by omega) (by omega) (by omega) (by omega) h₆ h₇

omit [DecidableEq ι] in
/-- Along an ultrafilter, a sequence in a finite set is constant. -/
private lemma exists_eventually_eq {α : Type*} {U : Ultrafilter ℕ} {u : ℕ → α} {T : Set α}
    (hT : T.Finite) (h : ∀ᶠ n in U, u n ∈ T) : ∃ a, ∀ᶠ n in U, u n = a := by
  have : ∀ᶠ n in U, ∃ a ∈ T, u n = a := h.mono fun n hn ↦ ⟨_, hn, rfl⟩
  obtain ⟨a, -, ha⟩ := (Ultrafilter.eventually_exists_mem_iff hT).mp this
  exact ⟨a, ha⟩

/-- Pieces of increasing size have a limit. -/
private lemma exists_limit [Finite ι] (hd : ∀ r, {x | d 1 x ≤ r}.Finite)
    (h : ∀ n, ∃ v ε x, IsPiece φ P e d K C l n v ε x) :
    ∃ v ε x, ∀ n, IsPiece φ P e d K C l n v ε x := by
  choose v ε x h using h
  have hf := edgeHom_injective (φ := φ) (e := e)
  -- the points lie in finite sets
  have h₀ (k : ℤ) : ∃ T : Set (HNNExtension H A B φ), T.Finite ∧ ∀ n : ℕ, k ∈ Set.Icc (-n : ℤ) n →
      v n 0 * edgeHom φ e (x n 0 k) ∈ T := by
    have key (m n : ℕ) (i i' : ℤ) (h₁ : -n ≤ i) (h₂ : i' ≤ n) (h₃ : i' = i + m) :
        len (x n 0 i) (x n 0 i') ≤ K * m := by
      induction m generalizing i' with
      | zero => simp [h₃]
      | succ m ih =>
        have h₄ := ih (i + m) (by omega) rfl
        have h₅ := (h n).jump (i + m) (by omega) (by omega)
        have h₆ := len_triangle (x n 0 i) (x n 0 (i + m)) (x n 0 i')
        rw [h₃, Nat.cast_add, Nat.cast_one, ← add_assoc] at h₆ ⊢
        rw [mul_add, mul_one]
        omega
    refine ⟨starts φ d K * edgeHom φ e '' {w | len 1 w ≤ K * k.natAbs},
      (finite_starts hd K).mul ((finite_setOf_len_le _ _).image _), fun n hn ↦ ?_⟩
    obtain ⟨g, hg, hg'⟩ := (h n).start
    refine Set.mul_mem_mul ⟨g, _, hg, hg'⟩ ⟨_, ?_, rfl⟩
    rw [Set.mem_ofPred_eq, ← (h n).one 0 (Nat.zero_le _)]
    obtain hk | hk := le_total 0 k
    · exact key _ n 0 k (by omega) hn.2 (by omega)
    · rw [len_comm]
      exact key _ n k 0 hn.1 (by omega) (by omega)
  have h₁ (j : ℕ) (k : ℤ) : ∃ T : Set (HNNExtension H A B φ), T.Finite ∧ ∀ n : ℕ, j ≤ n →
      k ∈ Set.Icc (-n : ℤ) n → v n j * edgeHom φ e (x n j k) ∈ T := by
    induction j with
    | zero =>
      obtain ⟨T, hT, hT'⟩ := h₀ k
      exact ⟨T, hT, fun n _ ↦ hT' n⟩
    | succ j ih =>
      obtain ⟨T, hT, hT'⟩ := ih
      refine ⟨T * steps φ d K, hT.mul (finite_steps hd K), fun n hn hk ↦ ?_⟩
      obtain ⟨g, hg, hg'⟩ := (h n).step j (by omega) k hk.1 hk.2
      refine Set.mem_mul.mpr ⟨_, hT' n (by omega) hk, _, ⟨g, _, _, hg, hg'⟩, ?_⟩
      rw [mul_inv_cancel_left]
  let U : Ultrafilter ℕ := hyperfilter ℕ
  have hU (m : ℕ) : ∀ᶠ n in U, m ≤ n := by
    have : (U : Filter ℕ) ≤ atTop := Nat.hyperfilter_le_atTop
    exact this (eventually_ge_atTop m)
  have hv (j) : ∃ a, ∀ᶠ n in U, v n j = a := by
    obtain ⟨T, hT, hT'⟩ := h₁ j 0
    refine exists_eventually_eq hT ((hU j).mono fun n hn ↦ ?_)
    have := hT' n hn ⟨by omega, by omega⟩
    rwa [(h n).one j hn, map_one, mul_one] at this
  choose v' hv' using hv
  have hε (j) : ∃ a, ∀ᶠ n in U, ε n j = a :=
    exists_eventually_eq Set.finite_univ (Eventually.of_forall fun _ ↦ Set.mem_univ _)
  choose ε' hε' using hε
  have hx (j k) : ∃ a, ∀ᶠ n in U, x n j k = a := by
    obtain ⟨T, hT, hT'⟩ := h₁ j k
    refine exists_eventually_eq (T := (fun w ↦ v' j * edgeHom φ e w) ⁻¹' T)
      (hT.preimage (((mul_right_injective _).comp hf).injOn)) ?_
    filter_upwards [hU (max j k.natAbs), hv' j] with n hn hv
    rw [Set.mem_preimage, ← hv]
    exact hT' n (by omega) ⟨by omega, by omega⟩
  choose x' hx' using hx
  refine ⟨v', ε', x', fun m ↦ ?_⟩
  have h₂ : ∀ᶠ n in U, ∀ j ∈ Set.Iic m, v n j = v' j ∧ ε n j = ε' j ∧
      ∀ k ∈ Set.Icc (-m : ℤ) m, x n j k = x' j k := by
    refine (eventually_all_finite (Set.finite_Iic m)).mpr fun j _ ↦ (hv' j).and ((hε' j).and ?_)
    exact (eventually_all_finite (Set.finite_Icc _ _)).mpr fun k _ ↦ hx' j k
  obtain ⟨n, h₂, h₃⟩ := (h₂.and (hU m)).exists
  exact (h n).congr h₃ (fun j hj ↦ (h₂ j hj).1) (fun j hj ↦ (h₂ j hj).2.1)
    fun j hj ↦ (h₂ j hj).2.2

/-- The limit of strips of increasing size. The constants `C` and `l` bound the size of rows. -/
theorem exists_isPiece [Finite ι] (hd : IsEdgeDist φ e d δ M κ)
    {dG : HNNExtension H A B φ → HNNExtension H A B φ → ℕ} {δG : ℕ} (hdG : IsGroupDist dG δG)
    (h : ∀ n, ∃ N L v ε x, IsStrip φ P e d K N L v ε x ∧ n ≤ N ∧ n ≤ L) :
    ∃ C l v ε x, ∀ n, IsPiece φ P e d K C l n v ε x := by
  obtain ⟨C, l, hC⟩ := exists_contract (e := e) hdG (finite_steps (φ := φ) hd.finite K) P K
  refine ⟨C, l, exists_limit hd.finite fun n ↦ ?_⟩
  obtain ⟨N, L, v, ε, x, h, hN, hL⟩ := h (2 * n)
  suffices ∀ r j i a b, j + i ≤ N → a ≤ L → b ≤ L → len (x j a) (x j b) ≤ r → l r ≤ i →
      len (x (j + i) a) (x (j + i) b) ≤ C by
    obtain ⟨v, x, h⟩ := h.exists_isPiece this (by omega) hL
    exact ⟨v, ε, x, h⟩
  intro r j i a b hj ha hb hr hl
  refine hC N v (fun j ↦ x j a) (fun j ↦ x j b) (fun j hj ↦ ?_) (fun j hj ↦ ?_) (fun j hj ↦ ?_) ?_
    r j i hj hr hl
  · have h₁ := h.level_in j hj
    have h₂ := h.level_out j hj
    rw [edgeLevel]
    cases hε : ε j <;> simp only [hε, inLetter, outLetter, ite_true, ite_false, Bool.false_eq_true,
      inv_one, mul_one] at h₁ h₂ <;> omega
  · obtain ⟨g, hg, hg'⟩ := h.step j hj a ha
    exact ⟨g, _, _, hg, hg'⟩
  · obtain ⟨g, hg, hg'⟩ := h.step j hj b hb
    exact ⟨g, _, _, hg, hg'⟩
  · wlog hab : a ≤ b generalizing a b
    · rw [len_comm]
      exact this b a hb ha (by rwa [len_comm]) (by omega)
    have h₁ := h.add N le_rfl 0 a b (Nat.zero_le _) hab hb
    have h₂ := h.add N le_rfl 0 b L (Nat.zero_le _) hb le_rfl
    have h₃ := h.last
    omega

end Gersten
