module

public import Gersten.Annulus.Basic
public import Gersten.Tree.Rational
import Gersten.Pre.Commensurator
import TauCeti.GroupTheory.HNNExtension.Basic

/-!
# Repetitions along a path

This file proves `stat:repetition` in the form that we use. Consecutive rows of a trajectory give a
link between two rational ends. If a chain of links returns to the orbit of its first end with the
same sign, then the HNN extension has a Baumslag–Solitar subgroup.

The paper uses that the path in the Bass–Serre tree is reduced. We use that the word of the path is
cyclically reduced, so that its powers are too long to be conjugate to elements of `H`.
-/

public section

open HNNExtension

namespace Gersten

variable {H : Type*} [Group H] {A B : Subgroup H} {φ : A ≃* B}

section Word

variable (φ) in
/-- `y` has a reduced word with at most `n` letters `t` and `t⁻¹`. -/
private def HasWord (n : ℕ) (y : HNNExtension H A B φ) : Prop :=
  ∃ w : NormalWord.ReducedWord H A B, w.prod φ = y ∧ w.toList.length ≤ n

private lemma HasWord.of_mul {n : ℕ} {y : HNNExtension H A B φ} (hy : HasWord φ n y) (h : H) :
    HasWord φ n (of h * y) := by
  obtain ⟨w, rfl, hw⟩ := hy
  exact ⟨⟨h * w.head, w.toList, w.chain⟩, by simp [NormalWord.ReducedWord.prod, mul_assoc], hw⟩

private lemma HasWord.t_zpow_mul {n : ℕ} {y : HNNExtension H A B φ} (hy : HasWord φ n y)
    (u : ℤˣ) : HasWord φ (n + 1) (t ^ (u : ℤ) * y) := by
  obtain ⟨⟨h, l, hl⟩, rfl, hw⟩ := hy
  by_cases hc : ∀ b ∈ l.head?, h ∈ toSubgroup A B u → u = b.1
  · exact ⟨⟨1, (u, h) :: l, List.isChain_cons.mpr ⟨hc, hl⟩⟩,
      by simp [NormalWord.ReducedWord.prod, mul_assoc], by simpa using hw⟩
  · push Not at hc
    obtain ⟨⟨v, k⟩, hb, hh, hne⟩ := hc
    obtain ⟨l, rfl⟩ : ∃ l', l = (v, k) :: l' := by
      cases l with
      | nil => simp at hb
      | cons b l => exact ⟨l, by simpa using hb⟩
    obtain rfl : v = -u := by
      rcases Int.units_eq_one_or u with rfl | rfl <;>
        rcases Int.units_eq_one_or v with rfl | rfl <;> simp_all
    obtain ⟨c, -, hc⟩ := exists_t_zpow_conj_eq_of (φ := φ) (-u) (x := h) (by simpa using hh)
    refine ⟨⟨c * k, l, (List.isChain_cons.mp hl).2⟩, ?_, by simp at hw ⊢; omega⟩
    simp only [NormalWord.ReducedWord.prod, List.map_cons, List.prod_cons, map_mul, ← hc]
    simp [mul_assoc]

/-- Multiplication by `x` or `x⁻¹` adds a bounded number of letters. -/
private lemma exists_hasWord_mul (x : HNNExtension H A B φ) :
    ∃ m, ∀ n y, HasWord φ n y → HasWord φ (n + m) (x * y) ∧ HasWord φ (n + m) (x⁻¹ * y) := by
  induction x using HNNExtension.induction_on with
  | of h => exact ⟨0, fun n y hy ↦ ⟨hy.of_mul h, by simpa using hy.of_mul h⁻¹⟩⟩
  | t => exact ⟨1, fun n y hy ↦
      ⟨by simpa using hy.t_zpow_mul 1, by simpa using hy.t_zpow_mul (-1)⟩⟩
  | mul x y hx hy =>
    obtain ⟨m, hm⟩ := hx
    obtain ⟨k, hk⟩ := hy
    refine ⟨m + k, fun n z hz ↦ ⟨?_, ?_⟩⟩
    · simpa [mul_assoc, add_assoc, add_comm k] using (hm _ _ (hk n z hz).1).1
    · simpa [mul_assoc, add_assoc] using (hk _ _ (hm n z hz).2).2
  | inv x hx =>
    obtain ⟨m, hm⟩ := hx
    exact ⟨m, fun n y hy ↦ ⟨(hm n y hy).2, by simpa using (hm n y hy).1⟩⟩

/-- A cyclically reduced word with a letter `t` or `t⁻¹` is not conjugate to an element of `H`. The
word is given as one period of an infinite reduced word. -/
private lemma conj_ne_of {u : ℕ → ℤˣ} {a : ℕ → H} {n : ℕ} (hn : 0 < n)
    (hu : ∀ s, u (n + s) = u s) (ha : ∀ s, a (n + s) = a s)
    (h : ∀ s, a s ∈ toSubgroup A B (u s) → u s = u (s + 1)) (x : HNNExtension H A B φ) (c : H) :
    x * ((List.range n).map fun s ↦ t ^ (u s : ℤ) * of (a s)).prod * x⁻¹ ≠ of c := by
  intro hx
  set b : ℕ → HNNExtension H A B φ := fun s ↦ t ^ (u s : ℤ) * of (a s) with hb
  have hpow (N : ℕ) : ((List.range (n * N)).map b).prod = ((List.range n).map b).prod ^ N := by
    induction N with
    | zero => simp
    | succ N ih =>
      have : b ∘ (n + ·) = b := by ext s; simp [hb, hu, ha]
      rw [Nat.mul_succ, add_comm, List.range_add, List.map_append, List.prod_append, List.map_map,
        this, ih, pow_succ']
  obtain ⟨m, hm⟩ := exists_hasWord_mul x
  let w : NormalWord.ReducedWord H A B :=
    ⟨1, (List.range (n * (2 * m + 1))).map fun s ↦ (u s, a s),
      List.isChain_iff_getElem.mpr fun i _ ↦ by simpa using h i⟩
  have hw : w.prod φ = x⁻¹ * (of (c ^ (2 * m + 1)) * (x * 1)) := by
    rw [map_pow, ← hx, conj_pow, ← hpow]
    simp [w, NormalWord.ReducedWord.prod, Function.comp_def, hb, mul_assoc]
  obtain ⟨w', hw', hlen⟩ := (hm _ _ (((hm 0 1
    ⟨.empty H A B, by simp [NormalWord.ReducedWord.prod], by simp⟩).1).of_mul (c ^ (2 * m + 1)))).2
  have := congrArg List.length
    (ReducedWord.map_fst_eq_and_of_prod_eq φ (hw'.trans hw.symm)).1
  simp only [List.length_map, w, List.length_range] at this
  have := Nat.le_mul_of_pos_left (2 * m + 1) hn
  omega

end Word

variable {ι : Type*} {e : FreeGroup ι ≃* A}

/-- The bridge `a` is essential and matches a nontrivial element that fixes the end `ξ` with one
that fixes the end `η`. -/
structure IsLink (φ : A ≃* B) (e : FreeGroup ι ≃* A) (ε δ : Bool) (a : H) (ξ η : Flow ι) :
    Prop where
  essential : IsEssential φ e ε δ a
  isEnd_left : ξ.IsEnd
  isEnd_right : η.IsEnd
  exists_eq : ∃ c c', c ≠ 1 ∧ c • ξ = ξ ∧ c' • η = η ∧
    edge φ e ε c = a * edge φ e (!δ) c' * a⁻¹

private lemma IsLink.smul_right {ε δ : Bool} {a : H} {ξ η : Flow ι} (h : IsLink φ e ε δ a ξ η)
    (q : FreeGroup ι) : ∃ a', IsLink φ e ε δ a' ξ (q • η) := by
  obtain ⟨hess, h1, h2, c, c', hc, hξ, hη, heq⟩ := h
  refine ⟨a * edge φ e (!δ) q⁻¹, fun hne hmem ↦ hess hne ?_, h1, Flow.isEnd_smul.mpr h2,
    c, q * c' * q⁻¹, hc, hξ, by simp [mul_smul, hη], by rw [heq]; simp [mul_assoc]⟩
  obtain rfl : ε = !δ := by revert hne; cases ε <;> cases δ <;> simp
  exact (Subgroup.mul_mem_cancel_right _ (MonoidHom.mem_range.mpr ⟨q⁻¹, rfl⟩)).mp hmem

/-- The exponent of the stable letter that crosses an edge of sign `ε`. -/
private def unit (ε : Bool) : ℤˣ := if ε then 1 else -1

private lemma unit_injective : Function.Injective unit := by decide

private lemma t_zpow_unit_mul (ε : Bool) (c : FreeGroup ι) :
    (t : HNNExtension H A B φ) ^ (unit ε : ℤ) * of (edge φ e ε c) * (t ^ (unit ε : ℤ))⁻¹ =
      of (edge φ e (!ε) c) := by
  cases ε
  · simpa [unit, edge] using (equiv_symm_eq_conj (φ := φ) (φ (e c))).symm
  · simpa [unit, edge] using (equiv_eq_conj (φ := φ) (e c)).symm

variable [Finite ι]

/-- Two nontrivial elements that fix the same end have a common power. -/
private lemma exists_zpow_eq {ξ : Flow ι} (hξ : ξ.IsEnd) {c c' : FreeGroup ι} (hc : c ≠ 1)
    (hc' : c' ≠ 1) (h : c • ξ = ξ) (h' : c' • ξ = ξ) :
    ∃ p q : ℤ, p ≠ 0 ∧ q ≠ 0 ∧ c ^ p = c' ^ q := by
  classical
  obtain ⟨n, hn, p, hp⟩ := Flow.exists_pow_mem (inferInstanceAs (IsMulFG (Subgroup.zpowers c)))
    (Flow.mem_limitSet_zpowers hξ hc h) hc' h'
  replace hp : c ^ p = c' ^ n := hp
  refine ⟨p, n, ?_, by omega, by simpa using hp⟩
  rintro rfl
  exact hc' ((pow_eq_one_iff_left (by omega)).mp (hp.symm.trans (zpow_zero c)))

/-- `stat:repetition`, in the form that we use. -/
theorem not_bsFree_of_isLink (hR : IsRestricted A B φ) {ε : ℕ → Bool} {a : ℕ → H}
    {ξ : ℕ → Flow ι} (h : ∀ s, IsLink φ e (ε s) (ε (s + 1)) (a s) (ξ s) (ξ (s + 1))) {i j : ℕ}
    (hij : i < j) (hε : ε i = ε j) {q : FreeGroup ι} (hq : q • ξ j = ξ i) :
    ¬BSFree (HNNExtension H A B φ) := by
  -- close the chain between `i` and `j` and repeat it
  obtain ⟨n, hn, rfl⟩ : ∃ n, 0 < n ∧ j = i + n := ⟨j - i, by omega, by omega⟩
  let ε' (s : ℕ) : Bool := ε (i + s % n)
  let ξ' (s : ℕ) : Flow ι := ξ (i + s % n)
  have h₀ (s : ℕ) : ∃ a', IsLink φ e (ε' s) (ε' (s + 1)) a' (ξ' s) (ξ' (s + 1)) := by
    have hs := Nat.mod_lt s hn
    by_cases hs' : s % n + 1 = n
    · have h1 : (s + 1) % n = 0 := by rw [← Nat.mod_add_mod, hs', Nat.mod_self]
      obtain ⟨a', ha'⟩ := (h (i + s % n)).smul_right q
      rw [add_assoc, hs', ← hε, hq] at ha'
      exact ⟨a', by simpa only [ε', ξ', h1, add_zero] using ha'⟩
    · have h1 : (s + 1) % n = s % n + 1 := by
        rw [← Nat.mod_add_mod, Nat.mod_eq_of_lt (by omega)]
      exact ⟨_, by simpa only [ε', ξ', h1, ← add_assoc] using h (i + s % n)⟩
  choose a₀ ha₀ using h₀
  let a' (s : ℕ) : H := a₀ (s % n)
  have ha' (s : ℕ) : IsLink φ e (ε' s) (ε' (s + 1)) (a' s) (ξ' s) (ξ' (s + 1)) := by
    simpa only [ε', ξ', Nat.mod_mod, Nat.mod_add_mod] using ha₀ (s % n)
  let b (s : ℕ) : HNNExtension H A B φ := t ^ (unit (ε' s) : ℤ) * of (a' s)
  have key (m : ℕ) : ∀ c c', c ≠ 1 → c' ≠ 1 → c • ξ' 0 = ξ' 0 → c' • ξ' m = ξ' m →
      ∃ p q : ℤ, p ≠ 0 ∧ q ≠ 0 ∧ ((List.range m).map b).prod * of (edge φ e (!ε' m) c') ^ p *
        ((List.range m).map b).prod⁻¹ = of (edge φ e (!ε' 0) c) ^ q := by
    induction m with
    | zero =>
      intro c c' hc hc' h h'
      obtain ⟨p, q, hp, hq, hpq⟩ := exists_zpow_eq (ha' 0).isEnd_left hc' hc h' h
      exact ⟨p, q, hp, hq, by simp [← map_zpow, hpq]⟩
    | succ m ih =>
      intro c c' hc hc' h h'
      obtain ⟨d, d', hd, hdξ, hdξ', heq⟩ := (ha' m).exists_eq
      have hd' : d' ≠ 1 := by
        rintro rfl
        exact hd (edge_injective φ e _ (by simpa using heq))
      obtain ⟨p, q, hp, hq, hpq⟩ := exists_zpow_eq (ha' m).isEnd_right hc' hd' h' hdξ'
      obtain ⟨p', q', hp', hq', hpq'⟩ := ih c d hc hd h hdξ
      have hb : b m * of (edge φ e (!ε' (m + 1)) d') * (b m)⁻¹ = of (edge φ e (!ε' m) d) := by
        rw [← t_zpow_unit_mul (φ := φ) (ε' m) d, heq]
        simp [b, mul_assoc]
      have hb' : b m * of (edge φ e (!ε' (m + 1)) c') ^ p * (b m)⁻¹ =
          of (edge φ e (!ε' m) d) ^ q := by
        rw [← hb, conj_zpow, ← map_zpow, ← map_zpow, hpq, map_zpow, map_zpow]
      refine ⟨p * p', q' * q, mul_ne_zero hp hp', mul_ne_zero hq' hq, ?_⟩
      rw [zpow_mul _ q', ← hpq', conj_zpow, ← zpow_mul, mul_comm p' q, zpow_mul _ q, ← hb',
        conj_zpow, ← zpow_mul, List.range_succ]
      simp [mul_assoc]
  obtain ⟨c, -, hc, hξ, -⟩ := (ha' 0).exists_eq
  have hξn : ξ' n = ξ' 0 := by simp [ξ']
  have hεn : ε' n = ε' 0 := by simp [ε']
  obtain ⟨p, q, hp, hq, hpq⟩ := key n c c hc hc hξ (hξn ▸ hξ)
  rw [hεn] at hpq
  refine not_bsFree_of_commensurates φ hR.hyperbolic hR.torsionFree
    (fun h ↦ hc (edge_injective φ e _ (h.trans (map_one _).symm))) (conj_ne_of
      (u := fun s ↦ unit (ε' s)) (a := a') hn (fun s ↦ by simp [ε']) (fun s ↦ by simp [a'])
      fun s hs ↦ ?_) hp hq hpq
  by_contra hne
  refine (ha' s).essential (fun h ↦ hne (congrArg unit h)) ?_
  revert hs
  cases ε' s
  · simp [unit, range_edge_false]
  · simp [unit, range_edge_true]

end Gersten
