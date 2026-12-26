module

public import Mathlib.Algebra.Order.Group.Nat
public import Mathlib.Algebra.Order.Group.Int
public import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

/-!
# Periodic words whose letters have only one height

We read a word as a periodic sequence of signed letters. A weight gives each time a height. If for
each weight of total height zero all occurrences of a letter have the same height, then the shortest
period of the sequence contains each letter at most once.
-/

public section

namespace Gersten.Collins

variable {ι : Type*}

/-- The change of height along a signed letter. -/
@[expose] def step (m : ι → ℤ) (x : ι × Bool) : ℤ := if x.2 then m x.1 else -m x.1

/-- The height at time `i`. -/
@[expose] def level (a : ℕ → ι × Bool) (m : ι → ℤ) (i : ℕ) : ℤ := ∑ j ∈ Finset.range i, step m (a j)

/-- The time at which the edge of the letter at time `i` starts. -/
@[expose] def start (a : ℕ → ι × Bool) (i : ℕ) : ℕ := if (a i).2 then i else i + 1

variable {a : ℕ → ι × Bool} {n : ℕ}

lemma level_succ (m : ι → ℤ) (i : ℕ) : level a m (i + 1) = level a m i + step m (a i) :=
  Finset.sum_range_succ ..

/-- The path is closed between the times `i` and `k`, up to multiples of the whole period. -/
private def Closed (a : ℕ → ι × Bool) (n i k : ℕ) : Prop :=
  ∀ m : ι → ℤ, level a m n = 0 → level a m i = level a m k

section

variable (red : ∀ i, (a i).1 = (a (i + 1)).1 → (a i).2 = (a (i + 1)).2)
  (H : ∀ m : ι → ℤ, level a m n = 0 → ∀ i k, (a i).1 = (a k).1 →
    level a m (start a i) = level a m (start a k))

include red H

private lemma ne_of_minimal {i k : ℕ}
    (hmin : ∀ s t, i ≤ s → s < t → t ≤ k → Closed a n s t → s = i ∧ t = k) {s t : ℕ}
    (his : i ≤ s) (hst : s < t) (htk : t < k) : (a s).1 ≠ (a t).1 := by
  intro h
  have hred : s + 1 = t → (a s).2 = (a t).2 := by rintro rfl; exact red s h
  have key : (∀ m : ι → ℤ, level a m n = 0 → level a m (s + 1) = level a m t) →
      s + 1 = t := fun hc ↦ by
    by_contra hne
    have := (hmin (s + 1) t (by omega) (by omega) htk.le hc).1
    omega
  cases hs : (a s).2 <;> cases ht : (a t).2
  · have := (hmin (s + 1) (t + 1) (by omega) (by omega) htk fun m hm ↦ by
      simpa [start, hs, ht] using H m hm s t h).1
    omega
  · have := hred (key fun m hm ↦ by simpa [start, hs, ht] using H m hm s t h)
    simp [hs, ht] at this
  · have := hred (key fun m hm ↦ by
      have := H m hm s t h
      simp only [start, hs, ht, ite_true, Bool.false_eq_true, ite_false, level_succ, step, h]
        at this ⊢
      linarith)
    simp [hs, ht] at this
  · have := (hmin s t his hst htk.le fun m hm ↦ by
      simpa [start, hs, ht] using H m hm s t h).2
    omega

omit red H in
private lemma exists_minimal {i k : ℕ} (hik : i < k) (h : Closed a n i k) :
    ∃ s t, i ≤ s ∧ s < t ∧ t ≤ k ∧ Closed a n s t ∧
      ∀ s' t', s ≤ s' → s' < t' → t' ≤ t → Closed a n s' t' → s' = s ∧ t' = t := by
  induction hd : k - i using Nat.strong_induction_on generalizing i k with
  | _ d ih =>
    by_cases hmin : ∀ s' t', i ≤ s' → s' < t' → t' ≤ k → Closed a n s' t' → s' = i ∧ t' = k
    · exact ⟨i, k, le_rfl, hik, le_rfl, h, hmin⟩
    · push Not at hmin
      obtain ⟨s', t', h1, h2, h3, h4, h5⟩ := hmin
      obtain ⟨s, t, h6, h7, h8, h9⟩ := ih (t' - s')
        (by by_cases h : s' = i
            · have := h5 h; omega
            · omega) h2 h4 rfl
      exact ⟨s, t, by omega, h7, by omega, h9⟩

omit red H in
private lemma level_sub {m : ι → ℤ} {s t : ℕ} (hst : s ≤ t) :
    level a m t - level a m s = ∑ j ∈ Finset.Ico s t, step m (a j) :=
  (Finset.sum_Ico_eq_sub _ hst).symm

omit red H in
private lemma mem_of_closed [DecidableEq ι] {s t : ℕ} (hst : s < t) (h : Closed a n s t)
    (hne : ∀ s' t', s ≤ s' → s' < t' → t' < t → (a s').1 ≠ (a t').1) :
    (∀ x, level a (Pi.single x 1) n ≠ 0 → ∃ j, s ≤ j ∧ j < t ∧ (a j).1 = x) ∧
      level a (Pi.single (a s).1 1) n ≠ 0 := by
  have h1 : level a (Pi.single (a s).1 1) t - level a (Pi.single (a s).1 1) s ≠ 0 := by
    rw [level_sub hst.le, Finset.sum_eq_single s]
    · cases hs : (a s).2 <;> simp [step, hs]
    · intro j hj hjs
      rw [Finset.mem_Ico] at hj
      have := hne s j le_rfl (by omega) hj.2
      simp [step, this.symm]
    · intro h; simp [hst] at h
  refine ⟨fun x hx ↦ ?_, fun h0 ↦ h1 (by rw [h _ h0, sub_self])⟩
  by_contra! hno
  have h2 : level a (Pi.single x 1) t - level a (Pi.single x 1) s = 0 := by
    rw [level_sub hst.le]
    refine Finset.sum_eq_zero fun j hj ↦ ?_
    rw [Finset.mem_Ico] at hj
    simp [step, hno j hj.1 hj.2]
  let c := level a (Pi.single (a s).1 1) n
  let d := level a (Pi.single x 1) n
  have hlin (i) : level a (fun y ↦ c * (Pi.single x 1 : ι → ℤ) y -
      d * (Pi.single (a s).1 1 : ι → ℤ) y) i =
      c * level a (Pi.single x 1) i - d * level a (Pi.single (a s).1 1) i := by
    simp only [level, Finset.mul_sum, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    unfold step
    split_ifs <;> ring
  have h3 := h _ (by rw [hlin]; ring)
  rw [hlin, hlin] at h3
  refine mul_ne_zero hx h1 ?_
  linear_combination c * h2 + h3

variable (hn : 0 < n) (per : ∀ i, a (i + n) = a i)

include hn per

/-- The next occurrence of a letter of total height zero. -/
private lemma exists_next [DecidableEq ι] {i : ℕ} (h0 : level a (Pi.single (a i).1 1) n = 0) :
    ∃ k, i + 1 < k ∧ (a k).1 = (a i).1 ∧ Closed a n (i + 1) k ∧
      ∀ j, i < j → j ≤ k → level a (Pi.single (a i).1 1) j =
        level a (Pi.single (a i).1 1) (i + 1) := by
  have hex : ∃ k, i < k ∧ (a k).1 = (a i).1 := ⟨i + n, by omega, by rw [per]⟩
  obtain ⟨hik, hk⟩ := Nat.find_spec hex
  set k := Nat.find hex
  have hno (j) (hij : i < j) (hjk : j < k) : (a j).1 ≠ (a i).1 := fun h ↦
    Nat.find_min hex hjk ⟨hij, h⟩
  have hlev (j) (hij : i < j) (hjk : j ≤ k) : level a (Pi.single (a i).1 1) j =
      level a (Pi.single (a i).1 1) (i + 1) := by
    rw [← sub_eq_zero, level_sub hij]
    refine Finset.sum_eq_zero fun j' hj ↦ ?_
    rw [Finset.mem_Ico] at hj
    simp [step, hno j' (by omega) (by omega)]
  have hsign : (a k).2 ≠ (a i).2 := fun hs ↦ by
    have h1 := H _ h0 i k hk.symm
    have h2 := hlev k hik le_rfl
    cases hi : (a i).2 <;> simp [start, hs, hi, level_succ, step, h2, hk] at h1 h2
  refine ⟨k, ?_, hk, fun m hm ↦ ?_, hlev⟩
  · by_contra hlt
    have hk' : k = i + 1 := by omega
    rw [hk'] at hk hsign
    exact hsign (red i hk.symm).symm
  · have := H m hm i k hk.symm
    cases hi : (a i).2 <;> cases hk' : (a k).2 <;> simp [hi, hk'] at hsign
    · simpa [start, hi, hk'] using this
    · simp only [start, hi, hk', ite_true, Bool.false_eq_true, ite_false, level_succ, step, hk]
        at this ⊢
      linarith

/-- No letter of the sequence has total height zero. -/
private lemma level_single_ne_zero [DecidableEq ι] (i : ℕ) :
    level a (Pi.single (a i).1 1) n ≠ 0 := by
  intro h0
  obtain ⟨k, hik, hk, hc, hlev⟩ := exists_next red H hn per h0
  obtain ⟨l, hkl, -, hc', hlev'⟩ := exists_next red H hn per (i := k) (by rwa [hk])
  rw [hk] at hlev'
  obtain ⟨s, t, h1, h2, h3, h4, h5⟩ := exists_minimal hik hc
  have hz := (mem_of_closed h2 h4 fun _ _ ↦ ne_of_minimal red H h5).2
  obtain ⟨s', t', h1', h2', h3', h4', h5'⟩ := exists_minimal hkl hc'
  obtain ⟨j, h6, h7, h8⟩ := (mem_of_closed h2' h4' fun _ _ ↦ ne_of_minimal red H h5').1 _ hz
  have h9 := H _ h0 j s h8
  have h10 (j) : j ≤ start a j ∧ start a j ≤ j + 1 := by unfold start; split_ifs <;> omega
  have := h10 j
  have := h10 s
  rw [hlev' (start a j) (by omega) (by omega), hlev (start a s) (by omega) (by omega), level_succ,
    hlev k (by omega) le_rfl] at h9
  unfold step at h9
  cases hs : (a k).2 <;> simp [hs, hk] at h9

/-- The sequence has a period that divides `n` and contains each letter at most once. -/
theorem exists_period : ∃ p, 0 < p ∧ p ∣ n ∧ (∀ i, a (i + p) = a i) ∧
    ∀ i j, i < j → j < p → (a i).1 ≠ (a j).1 := by
  classical
  have hex : ∃ p, 0 < p ∧ ∃ i, Closed a n i (i + p) := ⟨n, hn, 0, fun m hm ↦ by
    rw [zero_add, hm]; simp [level]⟩
  obtain ⟨hp, i₀, hi₀⟩ := Nat.find_spec hex
  set p := Nat.find hex
  have hmin {s t} (hst : s < t) (h : Closed a n s t) : p ≤ t - s :=
    Nat.find_min' hex ⟨by omega, s, by rwa [Nat.add_sub_cancel' hst.le]⟩
  have hdist {i} : ∀ s t, i ≤ s → s < t → t < i + p → (a s).1 ≠ (a t).1 := fun _ _ ↦
    ne_of_minimal red H fun s t h1 h2 h3 h4 ↦ by have := hmin h2 h4; omega
  have hper {i} (hi : Closed a n i (i + p)) : a (i + p) = a i := by
    obtain ⟨j, h1, h2, h3⟩ := (mem_of_closed (by omega) hi hdist).1 _
      (level_single_ne_zero red H hn per (i + p))
    have hH := fun m hm ↦ H m hm j (i + p) h3
    cases hj : (a j).2 <;> cases hk : (a (i + p)).2
    · have := hmin (s := j + 1) (t := i + p + 1) (by omega) fun m hm ↦ by
        simpa [start, hj, hk] using hH m hm
      obtain rfl : j = i := by omega
      exact Prod.ext h3.symm (hk.trans hj.symm)
    · have := hmin (s := i) (t := j + 1) (by omega) fun m hm ↦ by
        rw [hi m hm]
        simpa [start, hj, hk] using (hH m hm).symm
      obtain h : j + 1 = i + p := by omega
      have := red j (by rw [h, h3])
      simp [h, hj, hk] at this
    · have := hmin (s := i) (t := j + 1) (by omega) fun m hm ↦ by
        have h4 := hH m hm
        have h5 := hi m hm
        simp only [start, hj, hk, ite_true, Bool.false_eq_true, ite_false, level_succ, step, h3]
          at h4 ⊢
        linarith
      obtain h : j + 1 = i + p := by omega
      have := red j (by rw [h, h3])
      simp [h, hj, hk] at this
    · by_cases hij : i = j
      · subst hij
        exact Prod.ext h3.symm (hk.trans hj.symm)
      · have := hmin (s := i) (t := j) (by omega) fun m hm ↦ by
          rw [hi m hm]
          simpa [start, hj, hk] using (hH m hm).symm
        omega
  have hup (l) : Closed a n (i₀ + l) (i₀ + l + p) := by
    induction l with
    | zero => exact hi₀
    | succ l ih =>
      intro m hm
      rw [show i₀ + (l + 1) + p = i₀ + l + p + 1 by omega, ← add_assoc, level_succ, level_succ,
        ih m hm, hper ih]
  have hshift (m : ι → ℤ) (hm : level a m n = 0) (i) : level a m (i + n) = level a m i := by
    induction i with
    | zero => rw [zero_add, hm]; simp [level]
    | succ i ih => rw [show i + 1 + n = i + n + 1 by omega, level_succ, level_succ, ih, per]
  have hshift' (m : ι → ℤ) (hm : level a m n = 0) (i l) : level a m (i + n * l) = level a m i := by
    induction l with
    | zero => rfl
    | succ l ih => rw [Nat.mul_succ, ← add_assoc, hshift m hm, ih]
  have hall (i) : Closed a n i (i + p) := by
    intro m hm
    have h1 : i₀ ≤ n * i₀ := Nat.le_mul_of_pos_left _ hn
    have := hup (i + n * i₀ - i₀) m hm
    rwa [Nat.add_sub_cancel' (by omega), hshift' m hm, show i + n * i₀ + p = i + p + n * i₀ by ring,
      hshift' m hm] at this
  refine ⟨p, hp, ?_, fun i ↦ hper (hall i), fun i j ↦ by simpa using hdist (i := 0) i j⟩
  have hmul (l) : Closed a n 0 (p * l) := by
    induction l with
    | zero => exact fun _ _ ↦ rfl
    | succ l ih => exact fun m hm ↦ (ih m hm).trans (hall _ m hm)
  rw [Nat.dvd_iff_mod_eq_zero]
  by_contra hr
  have h1 := Nat.div_add_mod n p
  have h2 := Nat.mod_lt n hp
  have := hmin (s := p * (n / p)) (t := n) (by omega) fun m hm ↦ by
    rw [← hmul _ m hm, hm]; simp [level]
  omega

end

end Gersten.Collins
