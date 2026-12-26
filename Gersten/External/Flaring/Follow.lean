module

public import Mathlib.Algebra.BigOperators.Intervals
public import Mathlib.Data.Finset.Sigma
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Finset.Max
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Following a monotone map

A piecewise monotone map `G` acts on the points of finitely many intervals, with few exceptional
steps, and the images of the other steps are disjoint. If the images of long runs under the
`m`-th iterates grow by a definite factor on average, then the intervals are short.
-/

@[expose] public section

open Finset

namespace Gersten

variable {D : Type} {len : D → ℕ} {G : D × ℕ → D × ℕ} {Good : D → ℕ → Prop}

/-- `G` is monotone on good steps and the images of different good steps are disjoint. -/
structure IsMonoFollow (len : D → ℕ) (G : D × ℕ → D × ℕ) (Good : D → ℕ → Prop) : Prop where
  lt : ∀ e i, Good e i → i < len e
  fst : ∀ e i, Good e i → (G (e, i + 1)).1 = (G (e, i)).1
  le : ∀ e i, Good e i → (G (e, i)).2 ≤ (G (e, i + 1)).2 ∧ (G (e, i + 1)).2 ≤ len (G (e, i)).1
  disjoint : ∀ e i e' i' q, Good e i → Good e' i' → (G (e, i)).1 = (G (e', i')).1 →
    (G (e, i)).2 ≤ q → q < (G (e, i + 1)).2 → (G (e', i')).2 ≤ q → q < (G (e', i' + 1)).2 →
      e = e' ∧ i = i'

/-- A step is good up to level `m` if all steps in its images under `G^[s]`, `s < m`, are good. -/
def GoodAt (len : D → ℕ) (G : D × ℕ → D × ℕ) (Good : D → ℕ → Prop) (m : ℕ) (e : D) (i : ℕ) :
    Prop :=
  i < len e ∧ ∀ s < m, ∀ q, (G^[s] (e, i)).2 ≤ q → q < (G^[s] (e, i + 1)).2 →
    Good (G^[s] (e, i)).1 q

lemma GoodAt.mono {m n : ℕ} (hmn : n ≤ m) {e : D} {i : ℕ} (h : GoodAt len G Good m e i) :
    GoodAt len G Good n e i := ⟨h.1, fun s hs ↦ h.2 s (hs.trans_le hmn)⟩

namespace IsMonoFollow

variable (hG : IsMonoFollow len G Good)

include hG

lemma run {e : D} {u v : ℕ} (huv : u ≤ v) (h : ∀ i, u ≤ i → i < v → Good e i) :
    (G (e, v)).1 = (G (e, u)).1 ∧ (G (e, u)).2 ≤ (G (e, v)).2 ∧
      (u < v → (G (e, v)).2 ≤ len (G (e, u)).1) ∧
      ∀ q, (G (e, u)).2 ≤ q → q < (G (e, v)).2 →
        ∃ r, u ≤ r ∧ r < v ∧ (G (e, r)).1 = (G (e, u)).1 ∧ (G (e, r)).2 ≤ q ∧
          q < (G (e, r + 1)).2 := by
  induction v, huv using Nat.le_induction with
  | base => exact ⟨rfl, le_rfl, fun h ↦ absurd h (lt_irrefl _), fun q h₁ h₂ ↦ by omega⟩
  | succ v huv ih =>
    obtain ⟨h₁, h₂, h₃, h₄⟩ := ih fun i hi hi' ↦ h i hi (by omega)
    have hg := h v huv (by omega)
    have h₅ := hG.fst e v hg
    have h₆ := hG.le e v hg
    refine ⟨h₅.trans h₁, h₂.trans h₆.1, fun _ ↦ h₁ ▸ h₆.2, fun q hq hq' ↦ ?_⟩
    obtain hq'' | hq'' := lt_or_ge q (G (e, v)).2
    · obtain ⟨r, hr, hr', h⟩ := h₄ q hq hq''
      exact ⟨r, hr, by omega, h⟩
    · exact ⟨v, huv, by omega, h₁, hq'', hq'⟩

/-- The images of a step that is good up to level `m`. -/
lemma goodAt_spec {m : ℕ} {e : D} {i : ℕ} (h : GoodAt len G Good m e i) :
    (G^[m] (e, i + 1)).1 = (G^[m] (e, i)).1 ∧ (G^[m] (e, i)).2 ≤ (G^[m] (e, i + 1)).2 ∧
      ((G^[m] (e, i)).2 < (G^[m] (e, i + 1)).2 → (G^[m] (e, i + 1)).2 ≤ len (G^[m] (e, i)).1) := by
  induction m with
  | zero => exact ⟨rfl, Nat.le_succ _, fun _ ↦ h.1⟩
  | succ m ih =>
    obtain ⟨h₁, h₂, h₃⟩ := ih (h.mono m.le_succ)
    have h₄ := hG.run h₂ (h.2 m m.lt_succ_self)
    have e₁ : G^[m] (e, i + 1) = ((G^[m] (e, i)).1, (G^[m] (e, i + 1)).2) := Prod.ext h₁ rfl
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply', e₁]
    refine ⟨h₄.1, h₄.2.1, fun h₅ ↦ h₄.2.2.1 (h₂.lt_of_ne fun h₆ ↦ ?_)⟩
    rw [← h₆] at h₅
    exact lt_irrefl _ h₅

lemma goodAt_disjoint {m : ℕ} {e e' : D} {i i' : ℕ} {q : ℕ} (h : GoodAt len G Good m e i)
    (h' : GoodAt len G Good m e' i') (he : (G^[m] (e, i)).1 = (G^[m] (e', i')).1)
    (h₁ : (G^[m] (e, i)).2 ≤ q) (h₂ : q < (G^[m] (e, i + 1)).2)
    (h₃ : (G^[m] (e', i')).2 ≤ q) (h₄ : q < (G^[m] (e', i' + 1)).2) : e = e' ∧ i = i' := by
  induction m generalizing q with
  | zero =>
    simp only [Function.iterate_zero, id] at he h₁ h₂ h₃ h₄
    exact ⟨he, by omega⟩
  | succ m ih =>
    have key {e i} (h : GoodAt len G Good (m + 1) e i) (h₁ : (G^[m + 1] (e, i)).2 ≤ q)
        (h₂ : q < (G^[m + 1] (e, i + 1)).2) : ∃ r, (G^[m] (e, i)).2 ≤ r ∧
          r < (G^[m] (e, i + 1)).2 ∧ (G ((G^[m] (e, i)).1, r)).1 = (G^[m + 1] (e, i)).1 ∧
          (G ((G^[m] (e, i)).1, r)).2 ≤ q ∧ q < (G ((G^[m] (e, i)).1, r + 1)).2 := by
      obtain ⟨h₅, h₆, h₇⟩ := hG.goodAt_spec (h.mono m.le_succ)
      have e₁ : G^[m] (e, i + 1) = ((G^[m] (e, i)).1, (G^[m] (e, i + 1)).2) := Prod.ext h₅ rfl
      rw [Function.iterate_succ_apply'] at h₁ h₂ ⊢
      rw [e₁] at h₂
      exact (hG.run h₆ (h.2 m m.lt_succ_self)).2.2.2 q h₁ h₂
    obtain ⟨r, a₁, a₂, a₃, a₄, a₅⟩ := key h h₁ h₂
    obtain ⟨r', b₁, b₂, b₃, b₄, b₅⟩ := key h' h₃ h₄
    obtain ⟨h₅, rfl⟩ := hG.disjoint _ _ _ _ q (h.2 m m.lt_succ_self r a₁ a₂)
      (h'.2 m m.lt_succ_self r' b₁ b₂) (a₃.trans (he.trans b₃.symm)) a₄ a₅ b₄ b₅
    exact ih (h.mono m.le_succ) (h'.mono m.le_succ) h₅ a₁ a₂ b₁ b₂

variable [Fintype D]

omit hG in
/-- All steps of the intervals. -/
def _root_.Gersten.stepSet (len : D → ℕ) : Finset (Σ _ : D, ℕ) := univ.sigma fun e ↦ range (len e)

omit hG in
lemma _root_.Gersten.mem_stepSet {p : Σ _ : D, ℕ} : p ∈ stepSet len ↔ p.2 < len p.1 := by
  simp [stepSet]

omit hG in
lemma _root_.Gersten.card_stepSet : #(stepSet len) = ∑ e, len e := by simp [stepSet]

open Classical in
lemma card_not_goodAt_le (m : ℕ) : #{p ∈ stepSet len | ¬GoodAt len G Good m p.1 p.2} ≤
    m * #{p ∈ stepSet len | ¬Good p.1 p.2} := by
  induction m with
  | zero =>
    simp only [zero_mul, Nat.le_zero, card_eq_zero, filter_eq_empty_iff, not_not]
    exact fun p hp ↦ ⟨mem_stepSet.mp hp, by simp⟩
  | succ m ih =>
    rw [add_mul, one_mul]
    have hsub : {p ∈ stepSet len | ¬GoodAt len G Good (m + 1) p.1 p.2} ⊆
        {p ∈ stepSet len | ¬GoodAt len G Good m p.1 p.2} ∪
        {p ∈ stepSet len | GoodAt len G Good m p.1 p.2 ∧ ¬GoodAt len G Good (m + 1) p.1 p.2} := by
      intro p hp
      simp only [mem_filter, mem_union] at hp ⊢
      tauto
    refine (card_le_card hsub).trans ((card_union_le _ _).trans (Nat.add_le_add ih ?_))
    -- a new failure has a bad step in its image at level `m`
    have hex (p : Σ _ : D, ℕ) : ∃ q, GoodAt len G Good m p.1 p.2 ∧
        ¬GoodAt len G Good (m + 1) p.1 p.2 → (G^[m] (p.1, p.2)).2 ≤ q ∧
          q < (G^[m] (p.1, p.2 + 1)).2 ∧ ¬Good (G^[m] (p.1, p.2)).1 q := by
      by_contra! h
      obtain ⟨⟨h₁, h₂⟩, h₃⟩ := (h 0).1
      refine h₃ ⟨h₁, fun s hs q hq hq' ↦ ?_⟩
      obtain h₄ | rfl := Nat.lt_succ_iff_lt_or_eq.mp hs
      · exact h₂ s h₄ q hq hq'
      · by_contra h₄
        exact h₄ ((h q).2 hq hq')
    choose q hq using hex
    refine card_le_card_of_injOn (fun p ↦ ⟨(G^[m] (p.1, p.2)).1, q p⟩) (fun p hp ↦ ?_) ?_
    · simp only [coe_filter, Set.mem_ofPred_eq] at hp ⊢
      obtain ⟨h₁, h₂, h₃⟩ := hq p hp.2
      exact ⟨mem_stepSet.mpr (h₂.trans_le ((hG.goodAt_spec hp.2.1).2.2 (h₁.trans_lt h₂))), h₃⟩
    · intro p hp p' hp' h
      simp only [coe_filter, Set.mem_ofPred_eq] at hp hp'
      simp only [Sigma.mk.injEq, heq_eq_eq] at h
      have h₁ := hq p hp.2
      have h₂ := hq p' hp'.2
      rw [← h.2] at h₂
      have := hG.goodAt_disjoint hp.2.1 hp'.2.1 h.1 h₁.1 h₁.2.1 h₂.1 h₂.2.1
      exact Sigma.ext this.1 (heq_of_eq this.2)

open Classical in
lemma sum_image_le (m : ℕ) : ∑ p ∈ stepSet len with GoodAt len G Good m p.1 p.2,
    ((G^[m] (p.1, p.2 + 1)).2 - (G^[m] (p.1, p.2)).2) ≤ ∑ e, len e := by
  let A (p : Σ _ : D, ℕ) : Finset (Σ _ : D, ℕ) :=
    (Ico (G^[m] (p.1, p.2)).2 (G^[m] (p.1, p.2 + 1)).2).map ⟨fun q ↦ ⟨(G^[m] (p.1, p.2)).1, q⟩,
      fun q q' h ↦ by simpa using h⟩
  calc _ = ∑ p ∈ stepSet len with GoodAt len G Good m p.1 p.2, #(A p) := by simp [A]
    _ = #({p ∈ stepSet len | GoodAt len G Good m p.1 p.2}.biUnion A) := by
      refine (card_biUnion fun p hp p' hp' hne ↦ disjoint_left.mpr fun x hx hx' ↦ hne ?_).symm
      simp only [A, mem_map, mem_Ico] at hx hx'
      obtain ⟨q, hq, rfl⟩ := hx
      obtain ⟨q', hq', h⟩ := hx'
      obtain ⟨h₁, h₂⟩ := Sigma.mk.inj_iff.mp h
      obtain rfl := eq_of_heq h₂
      have := hG.goodAt_disjoint (mem_filter.mp hp).2 (mem_filter.mp hp').2 h₁.symm hq.1 hq.2
        hq'.1 hq'.2
      exact Sigma.ext this.1 (heq_of_eq this.2)
    _ ≤ #(stepSet len) := by
      refine card_le_card fun x hx ↦ ?_
      simp only [A, mem_biUnion, mem_map, mem_Ico, mem_filter] at hx
      obtain ⟨p, ⟨-, hp⟩, q, hq, rfl⟩ := hx
      exact mem_stepSet.mpr (hq.2.trans_le ((hG.goodAt_spec hp).2.2 (hq.1.trans_lt hq.2)))
    _ = _ := card_stepSet

end IsMonoFollow

/-- If `3 (v - u) ≤ t v - t u` up to an error whenever `u` and `v` have the same colour, then
the same holds for all `u ≤ v`, with a larger error. -/
lemma three_mul_le_of_color {α : Type*} [DecidableEq α] (χ : ℕ → α) (t : ℕ → ℤ) (h : ℕ)
    (S : Finset α) {u v : ℕ} (huv : u ≤ v) (hS : ∀ i, u ≤ i → i ≤ v → χ i ∈ S)
    (ht : ∀ i, u ≤ i → i < v → t i ≤ t (i + 1))
    (hχ : ∀ i j, u ≤ i → i ≤ j → j ≤ v → χ i = χ j → h ≤ j - i → 3 * (j - i : ℤ) ≤ t j - t i) :
    3 * (v - u : ℤ) ≤ t v - t u + 3 * (h + 1) * #S := by
  induction hn : #S generalizing S u with
  | zero =>
    have := hS u le_rfl huv
    simp [card_eq_zero.mp hn] at this
  | succ n ih =>
    -- the last point with the colour of `u`
    obtain ⟨j, hj, hmax⟩ := exists_max_image {j ∈ Icc u v | χ j = χ u} id
      ⟨u, by simp [huv]⟩
    simp only [mem_filter, mem_Icc, id] at hj hmax
    obtain ⟨⟨huj, hjv⟩, hju⟩ := hj
    have hmono (i) (hi : u ≤ i) (hi' : i ≤ v) : t u ≤ t i := by
      induction i, hi using Nat.le_induction with
      | base => exact le_rfl
      | succ i hi ih => exact (ih (by omega)).trans (ht i hi (by omega))
    have h₁ : 3 * (j - u : ℤ) ≤ t j - t u + 3 * h := by
      obtain h' | h' := le_or_gt h (j - u)
      · have := hχ u j le_rfl huj hjv hju.symm h'
        omega
      · have := hmono j huj hjv
        omega
    push_cast
    obtain rfl | hjv := hjv.eq_or_lt
    · nlinarith
    · have h₂ := ih (S.erase (χ u)) (u := j + 1) hjv (fun i hi hi' ↦ mem_erase.mpr ⟨fun h' ↦ ?_,
        hS i (by omega) hi'⟩) (fun i hi ↦ ht i (by omega))
        (fun i i' hi ↦ hχ i i' (by omega)) (by rw [card_erase_of_mem (hS u le_rfl huv)]; omega)
      · have h₃ := ht j huj hjv
        push_cast at h₂
        linarith
      · have := hmax i ⟨⟨by omega, hi'⟩, h'⟩
        omega

/-- If `3 (v - u) ≤ t v - t u + C` on intervals of good points, sum over all good points. -/
lemma three_mul_le_of_run {P : ℕ → Prop} [DecidablePred P] {τ : ℕ → ℤ} {C N : ℕ}
    (h : ∀ u v, u ≤ v → v ≤ N → (∀ i, u ≤ i → i < v → P i) →
      3 * (v - u : ℤ) ≤ ∑ i ∈ Ico u v, τ i + C) (n : ℕ) (hn : n ≤ N) :
    3 * (n : ℤ) ≤ ∑ i ∈ range n with P i, τ i + (C + 3) * (#{i ∈ range n | ¬P i} + 1) := by
  induction n using Nat.strong_induction_on with | _ n ih => ?_
  by_cases hP : ∀ i < n, P i
  · have h₁ := h 0 n (Nat.zero_le _) hn fun i _ hi ↦ hP i hi
    rw [filter_true_of_mem fun i hi ↦ hP i (mem_range.mp hi), range_eq_Ico]
    push_cast at h₁
    have : (0 : ℤ) ≤ (C + 3) * #{i ∈ Ico 0 n | ¬P i} := by positivity
    linarith
  -- the last bad point
  push Not at hP
  obtain ⟨b, hb, hmax⟩ := exists_max_image {i ∈ range n | ¬P i} id
    (by obtain ⟨b, hb, hb'⟩ := hP; exact ⟨b, by simp [hb, hb']⟩)
  simp only [mem_filter, mem_range, id] at hb hmax
  have h₁ := ih b hb.1 (by omega)
  have h₂ (i) (hi : b + 1 ≤ i) (hi' : i < n) : P i := by
    by_contra h'
    have := hmax i ⟨hi', h'⟩
    omega
  have h₃ := h (b + 1) n hb.1 hn h₂
  have h₅ : {i ∈ range n | P i} = {i ∈ range b | P i} ∪ Ico (b + 1) n := by
    ext i
    simp only [mem_filter, mem_range, mem_union, mem_Ico]
    constructor
    · rintro ⟨hi, hi'⟩
      have : i ≠ b := by rintro rfl; exact hb.2 hi'
      by_cases i < b
      · exact .inl ⟨‹_›, hi'⟩
      · exact .inr ⟨by omega, hi⟩
    · rintro (⟨hi, hi'⟩ | ⟨hi, hi'⟩)
      · exact ⟨by omega, hi'⟩
      · exact ⟨hi', h₂ i hi hi'⟩
  have h₆ : #{i ∈ range b | ¬P i} + 1 ≤ #{i ∈ range n | ¬P i} := by
    rw [← card_insert_of_notMem (a := b) (by simp)]
    refine card_le_card fun i hi ↦ ?_
    simp only [mem_insert, mem_filter, mem_range] at hi ⊢
    obtain rfl | hi := hi
    · exact hb
    · exact ⟨by omega, hi.2⟩
  rw [h₅, sum_union (disjoint_left.mpr fun i hi hi' ↦ by
    simp only [mem_filter, mem_range, mem_Ico] at hi hi'; omega)]
  have h₇ : ((C + 3 : ℕ) : ℤ) * (#{i ∈ range b | ¬P i} + 1 : ℕ) ≤
      (C + 3 : ℕ) * #{i ∈ range n | ¬P i} :=
    mul_le_mul_of_nonneg_left (by exact_mod_cast h₆) (by positivity)
  push_cast at h₃ h₇
  linarith

/-- If the images of long runs of steps in both directions are on average at least `3 / 2` times as
long as the runs, then the total length is bounded by the number of bad steps. -/
theorem IsMonoFollow.sum_len_le [Fintype D] (hG : IsMonoFollow len G Good) {μ : D → D}
    (hμ : ∀ e, μ (μ e) = e) (hlen : ∀ e, len (μ e) = len e) {m B C : ℕ}
    (hB : ∀ [DecidablePred fun p : Σ _ : D, ℕ ↦ ¬Good p.1 p.2],
      #{p ∈ stepSet len | ¬Good p.1 p.2} ≤ B)
    (hrun : ∀ e u v, u ≤ v → v ≤ len e →
      (∀ i, u ≤ i → i < v → GoodAt len G Good m e i ∧ GoodAt len G Good m (μ e) (len e - 1 - i)) →
      3 * (v - u : ℤ) ≤ ((G^[m] (e, v)).2 - (G^[m] (μ e, len e - v)).2) -
        ((G^[m] (e, u)).2 - (G^[m] (μ e, len e - u)).2) + C) :
    ∑ e, len e ≤ (C + 3) * (2 * (m * B) + Fintype.card D) := by
  classical
  let top (p : Σ _ : D, ℕ) : ℕ := (G^[m] (p.1, p.2 + 1)).2 - (G^[m] (p.1, p.2)).2
  let flip (p : Σ _ : D, ℕ) : Σ _ : D, ℕ := ⟨μ p.1, len p.1 - 1 - p.2⟩
  let Q (p : Σ _ : D, ℕ) : Prop := GoodAt len G Good m p.1 p.2
  have hflip {p} (hp : p ∈ stepSet len) : flip p ∈ stepSet len ∧ flip (flip p) = p := by
    have := mem_stepSet.mp hp
    refine ⟨mem_stepSet.mpr ?_, Sigma.ext (hμ _) (heq_of_eq ?_)⟩ <;>
      simp only [flip, hlen] <;> omega
  have hinj {S : Finset (Σ _ : D, ℕ)} (hS : S ⊆ stepSet len) : Set.InjOn flip S :=
    fun p hp q hq h ↦ by rw [← (hflip (hS hp)).2, h, (hflip (hS hq)).2]
  have h₁ : ∑ p ∈ stepSet len with Q p ∧ Q (flip p), (top p + top (flip p)) ≤
      2 * ∑ e, len e := by
    rw [sum_add_distrib, two_mul]
    refine Nat.add_le_add (le_trans ?_ (hG.sum_image_le m)) (le_trans ?_ (hG.sum_image_le m))
    · exact sum_le_sum_of_subset (monotone_filter_right _ fun p _ h ↦ h.1)
    · rw [← sum_image (f := top) (hinj (filter_subset _ _))]
      refine sum_le_sum_of_subset fun q hq ↦ ?_
      obtain ⟨p, hp, rfl⟩ := mem_image.mp hq
      rw [mem_filter] at hp ⊢
      exact ⟨(hflip hp.1).1, hp.2.2⟩
  have h₂ : #{p ∈ stepSet len | ¬(Q p ∧ Q (flip p))} ≤ 2 * (m * B) := by
    have h₃ : #{p ∈ stepSet len | ¬Q p} ≤ m * B :=
      (hG.card_not_goodAt_le m).trans (Nat.mul_le_mul_left _ (by convert hB))
    have h₄ : #{p ∈ stepSet len | ¬Q (flip p)} ≤ #{p ∈ stepSet len | ¬Q p} := by
      refine card_le_card_of_injOn flip (fun p hp ↦ ?_) (hinj (filter_subset _ _))
      rw [mem_coe, mem_filter] at hp ⊢
      exact ⟨(hflip hp.1).1, hp.2⟩
    have h₅ : {p ∈ stepSet len | ¬(Q p ∧ Q (flip p))} ⊆
        {p ∈ stepSet len | ¬Q p} ∪ {p ∈ stepSet len | ¬Q (flip p)} := by
      intro p hp
      simp only [mem_filter, mem_union] at hp ⊢
      tauto
    have := (card_le_card h₅).trans (card_union_le _ _)
    omega
  have h₃ (e : D) : 3 * (len e : ℤ) ≤ ∑ i ∈ range (len e) with Q ⟨e, i⟩ ∧ Q (flip ⟨e, i⟩),
      ((top ⟨e, i⟩ + top (flip ⟨e, i⟩) : ℕ) : ℤ) +
        (C + 3) * (#{i ∈ range (len e) | ¬(Q ⟨e, i⟩ ∧ Q (flip ⟨e, i⟩))} + 1) := by
    let t (i : ℕ) : ℤ := (G^[m] (e, i)).2 - (G^[m] (μ e, len e - i)).2
    refine three_mul_le_of_run (P := fun i ↦ Q ⟨e, i⟩ ∧ Q (flip ⟨e, i⟩))
      (τ := fun i ↦ ((top ⟨e, i⟩ + top (flip ⟨e, i⟩) : ℕ) : ℤ)) (C := C) (N := len e)
      (fun u v huv hv h ↦ ?_) _ le_rfl
    refine (hrun e u v huv hv h).trans_eq ?_
    congr 1
    calc t v - t u = ∑ i ∈ Ico u v, (t (i + 1) - t i) := by
          rw [sum_Ico_eq_sum_range]
          have := sum_range_sub (fun i ↦ t (u + i)) (v - u)
          rw [add_zero, Nat.add_sub_cancel' huv] at this
          exact this.symm
      _ = _ := by
          refine sum_congr rfl fun i hi ↦ ?_
          obtain ⟨hi, hi'⟩ := mem_Ico.mp hi
          have h₄ := (hG.goodAt_spec (h i hi hi').1).2.1
          have h₅ := (hG.goodAt_spec (h i hi hi').2).2.1
          rw [show len e - 1 - i + 1 = len e - i by omega] at h₅
          have h₆ : len e - (i + 1) = len e - 1 - i := by omega
          simp only [flip] at h₅
          simp only [t, top, flip, h₆, show len e - 1 - i + 1 = len e - i by omega]
          push_cast [Nat.cast_sub h₄, Nat.cast_sub h₅]
          ring
  have h₄ := sum_le_sum fun e (_ : e ∈ univ) ↦ h₃ e
  rw [sum_add_distrib, ← mul_sum, ← mul_sum, sum_add_distrib] at h₄
  have h₅ (P : (Σ _ : D, ℕ) → Prop) [DecidablePred P] (f : (Σ _ : D, ℕ) → ℕ) :
      ∑ p ∈ stepSet len with P p, f p = ∑ e, ∑ i ∈ range (len e) with P ⟨e, i⟩, f ⟨e, i⟩ := by
    rw [sum_filter, stepSet, sum_sigma]
    exact sum_congr rfl fun e _ ↦ (sum_filter _ _).symm
  rw [h₅] at h₁
  rw [card_eq_sum_ones, h₅] at h₂
  simp only [← card_eq_sum_ones] at h₂
  zify at h₁ h₂ ⊢
  simp only [sum_const, card_univ, nsmul_eq_mul, mul_one] at h₄
  have h₆ := mul_le_mul_of_nonneg_left h₂ (by positivity : (0 : ℤ) ≤ C + 3)
  push_cast at h₄
  linarith

end Gersten
