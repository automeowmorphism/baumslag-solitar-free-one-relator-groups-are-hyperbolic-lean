module

public import Gersten.External.Brinkmann.TreeDist

/-!
# Paths of good segments

Fix a class of good segments of a tree, closed under subsegments. The cost of a pair of vertices
is the smallest number of good segments that lead from one to the other. A path that realizes the
cost can be pulled tight without changing its number of steps.
-/

@[expose] public section

namespace Gersten.Brinkmann

variable {V : Type*} {d : V → V → ℕ} {Good : V → V → Prop}

/-- The points `p 0, …, p n` lie in this order on a segment. -/
def Geod (d : V → V → ℕ) (p : ℕ → V) (n : ℕ) : Prop :=
  ∀ i j k, i ≤ j → j ≤ k → k ≤ n → Btw d (p i) (p j) (p k)

lemma IsTreeDist.geod_of_local (hd : IsTreeDist d) {p : ℕ → V} {n : ℕ}
    (h : ∀ i, i + 2 ≤ n → Btw d (p i) (p (i + 1)) (p (i + 2)))
    (hne : ∀ i, i + 1 ≤ n → p i ≠ p (i + 1)) : Geod d p n := by
  have key (i k : ℕ) (hik : i ≤ k) (hk : k + 1 ≤ n) : Btw d (p i) (p k) (p (k + 1)) := by
    induction k, hik using Nat.le_induction with
    | base => exact hd.left _ _
    | succ k hik ih => exact (hd.concat (ih (by omega)) (h k hk) (hne k (by omega))).1
  intro i j k hij hjk hk
  induction k, hjk using Nat.le_induction with
  | base => exact hd.right _ _
  | succ k hjk ih => exact (hd.trans_left (key i k (hij.trans hjk) hk) (ih (by omega))).2

lemma Geod.le_dist (hd : IsTreeDist d) {p : ℕ → V} {n : ℕ} (h : Geod d p n)
    (hne : ∀ i, i + 1 ≤ n → p i ≠ p (i + 1)) (i j : ℕ) (hij : i ≤ j) (hj : j ≤ n) :
    j - i ≤ d (p i) (p j) := by
  induction j, hij using Nat.le_induction with
  | base => simp
  | succ j hij ih =>
    have h1 := h i j (j + 1) hij (by omega) hj
    have h2 : d (p j) (p (j + 1)) ≠ 0 := fun h ↦ hne j hj ((hd.eq_zero_iff _ _).mp h)
    have := ih (by omega)
    unfold Btw at h1; omega

/-- `v 0, …, v n` is a path of good segments. -/
def IsHop (Good : V → V → Prop) (v : ℕ → V) (n : ℕ) : Prop := ∀ i < n, Good (v i) (v (i + 1))

/-- The smallest number of good segments that lead from `a` to `b`. -/
noncomputable def cost (Good : V → V → Prop) (a b : V) : ℕ :=
  sInf {n | ∃ v, v 0 = a ∧ v n = b ∧ IsHop Good v n}

/-- A class of segments that contains the steps and all subsegments. -/
structure IsGood (d : V → V → ℕ) (Good : V → V → Prop) : Prop where
  of_le a b : d a b ≤ 1 → Good a b
  sub a b x y : Good a b → Btw d a x b → Btw d x y b → Good x y

lemma cost_le {v : ℕ → V} {n : ℕ} (h : IsHop Good v n) : cost Good (v 0) (v n) ≤ n :=
  Nat.sInf_le ⟨v, rfl, rfl, h⟩

lemma cost_map_le {h : V → V} (hh : ∀ a b, Good a b → Good (h a) (h b)) {a b : V}
    (hab : ∃ v n, v 0 = a ∧ v n = b ∧ IsHop Good v n) : cost Good (h a) (h b) ≤ cost Good a b := by
  obtain ⟨v, n, h0, hn, hv⟩ := hab
  obtain ⟨v, h0, hn, hv⟩ := Nat.sInf_mem (s := {n | ∃ v, v 0 = a ∧ v n = b ∧ IsHop Good v n})
    ⟨n, v, h0, hn, hv⟩
  have := cost_le (v := h ∘ v) fun i hi ↦ hh _ _ (hv i hi)
  simp only [Function.comp_apply, h0, hn] at this
  exact this

lemma cost_self (a : V) : cost Good a a = 0 :=
  Nat.le_zero.mp (cost_le (v := fun _ ↦ a) (n := 0) fun _ hi ↦ absurd hi (Nat.not_lt_zero _))

lemma cost_le_one {a b : V} (h : Good a b) : cost Good a b ≤ 1 :=
  cost_le (v := fun i ↦ if i = 0 then a else b) (n := 1) fun i hi ↦ by
    obtain rfl : i = 0 := by omega
    simpa using h

section

variable (hd : IsTreeDist d) (hG : IsGood d Good)

include hd hG

lemma exists_isHop (a b : V) : ∃ v n, v 0 = a ∧ v n = b ∧ n ≤ d a b ∧ IsHop Good v n := by
  choose v hv hv' using fun n : ℕ ↦ hd.exists_dist_eq (a := a) (b := b) (min n (d a b))
    (min_le_right _ _)
  refine ⟨v, d a b, ?_, ?_, le_rfl, fun i hi ↦ hG.of_le _ _ ?_⟩
  · exact ((hd.eq_zero_iff _ _).mp (by simpa using hv' 0)).symm
  · have h1 := hv (d a b); have h2 := hv' (d a b)
    exact (hd.eq_zero_iff _ _).mp (by unfold Btw at h1; simp at h2; omega)
  · have h1 := hv' i; have h2 := hv' (i + 1)
    have := hd.btw_of_le (hv i) (hv (i + 1)) (by omega)
    unfold Btw at this; omega

lemma exists_isHop_cost (a b : V) :
    ∃ v, v 0 = a ∧ v (cost Good a b) = b ∧ IsHop Good v (cost Good a b) := by
  obtain ⟨v, n, h0, hn, -, h⟩ := exists_isHop hd hG a b
  exact Nat.sInf_mem (s := {n | ∃ v, v 0 = a ∧ v n = b ∧ IsHop Good v n}) ⟨n, v, h0, hn, h⟩

lemma cost_le_dist (a b : V) : cost Good a b ≤ d a b := by
  obtain ⟨v, n, rfl, rfl, hn, h⟩ := exists_isHop hd hG a b
  exact (cost_le h).trans hn

lemma cost_triangle (a b c : V) : cost Good a c ≤ cost Good a b + cost Good b c := by
  obtain ⟨v, h0, hn, hv⟩ := exists_isHop_cost hd hG a b
  obtain ⟨w, h0', hn', hw⟩ := exists_isHop_cost hd hG b c
  set n := cost Good a b
  set m := cost Good b c
  have := cost_le (Good := Good) (v := fun i ↦ if i ≤ n then v i else w (i - n)) (n := n + m)
    fun i hi ↦ ?_
  · rcases Nat.eq_zero_or_pos m with hm | hm
    · simpa [hm, hn, h0, h0', ← hn'] using this
    · simpa [h0, hn', hm.ne'] using this
  · rcases lt_trichotomy i n with h | h | h
    · simpa [h.le, Nat.succ_le_of_lt h] using hv i h
    · subst h
      simpa [hn, ← h0'] using hw 0 (by omega)
    · have := hw (i - n) (by omega)
      simpa [h.not_ge, show ¬ i + 1 ≤ n by omega, show i + 1 - n = i - n + 1 by omega] using this

/-- The steps of a path that realizes the cost are pairwise far for the cost. -/
lemma le_cost_of_isHop {v : ℕ → V} {n : ℕ} (hv : IsHop Good v n) (hn : cost Good (v 0) (v n) = n)
    {i j : ℕ} (hij : i ≤ j) (hj : j ≤ n) : j - i ≤ cost Good (v i) (v j) := by
  have h1 : cost Good (v 0) (v i) ≤ i := cost_le fun k hk ↦ hv k (by omega)
  have h2 : cost Good (v j) (v n) ≤ n - j := by
    have := cost_le (Good := Good) (v := fun k ↦ v (j + k)) (n := n - j)
      fun k hk ↦ hv (j + k) (by omega)
    simpa [show j + (n - j) = n by omega] using this
  have := cost_triangle hd hG (v 0) (v i) (v n)
  have := cost_triangle hd hG (v i) (v j) (v n)
  omega

end

/-- The point where the segments between three vertices meet. -/
noncomputable def IsTreeDist.med (hd : IsTreeDist d) (a b c : V) : V :=
  (hd.exists_median a b c).choose

/-- The path `u` pulled tight: every inner point is moved to the median of itself and its
neighbours. -/
noncomputable def tight (hd : IsTreeDist d) (u : ℕ → V) (n i : ℕ) : V :=
  if 0 < i ∧ i < n then hd.med (u (i - 1)) (u i) (u (i + 1)) else u i

section

variable (hd : IsTreeDist d) (hG : IsGood d Good) {u : ℕ → V} {n : ℕ} (hu : IsHop Good u n)
  (hn : cost Good (u 0) (u n) = n)

lemma tight_spec {i : ℕ} (hi : i + 2 ≤ n) :
    Btw d (u i) (tight hd u n (i + 1)) (u (i + 1)) ∧
      Btw d (u (i + 1)) (tight hd u n (i + 1)) (u (i + 2)) ∧
        Btw d (u i) (tight hd u n (i + 1)) (u (i + 2)) := by
  rw [tight, ite_eq_left (by omega)]
  exact (hd.exists_median (u i) (u (i + 1)) (u (i + 2))).choose_spec

@[simp] lemma tight_zero : tight hd u n 0 = u 0 := by simp [tight]

@[simp] lemma tight_self : tight hd u n n = u n := by simp [tight]

include hG hu hn

/-- On each step the two medians come in the right order. -/
lemma tight_step {i : ℕ} (hi : i + 1 ≤ n) :
    Btw d (u i) (tight hd u n i) (tight hd u n (i + 1)) ∧
      Btw d (u i) (tight hd u n i) (u (i + 1)) ∧
        Btw d (tight hd u n i) (tight hd u n (i + 1)) (u (i + 1)) ∧
          tight hd u n i ≠ tight hd u n (i + 1) := by
  -- The two medians lie on the step from `u i` to `u (i + 1)`.
  have hl : Btw d (u i) (tight hd u n i) (u (i + 1)) := by
    rcases Nat.eq_zero_or_pos i with rfl | h
    · simpa using hd.left _ _
    · obtain ⟨i, rfl⟩ := Nat.exists_eq_succ_of_ne_zero h.ne'
      exact (tight_spec hd (by omega)).2.1
  have hr : Btw d (u i) (tight hd u n (i + 1)) (u (i + 1)) := by
    rcases hi.eq_or_lt with h | h
    · rw [h, tight_self]; exact hd.right _ _
    · exact (tight_spec hd (by omega)).1
  have key : d (u i) (tight hd u n i) < d (u i) (tight hd u n (i + 1)) := by
    by_contra! hle
    have hlt := hd.btw_of_le hr hl hle
    -- Otherwise two good steps lead from `u (i - 1)` to `u (i + 2)`.
    obtain ⟨a, ha, ha'⟩ : ∃ a ≤ i, cost Good (u a) (tight hd u n (i + 1)) ≤ i - a := by
      rcases Nat.eq_zero_or_pos i with rfl | h
      · refine ⟨0, le_rfl, ?_⟩
        rw [tight_zero, hd.self] at hle
        rw [← (hd.eq_zero_iff _ _).mp (Nat.le_zero.mp hle), cost_self]
      · obtain ⟨i, rfl⟩ := Nat.exists_eq_succ_of_ne_zero h.ne'
        refine ⟨i, by simp, (cost_le_one (hG.sub _ _ _ _ (hu i (by omega)) (hd.left _ _) ?_)).trans
          (by simp)⟩
        exact hd.symm (hd.trans_left (hd.symm (tight_spec hd (by omega)).1) hlt).2
    obtain ⟨b, hb, hbn, hb'⟩ : ∃ b, i + 1 ≤ b ∧ b ≤ n ∧
        cost Good (tight hd u n (i + 1)) (u b) ≤ b - (i + 1) := by
      rcases hi.eq_or_lt with h | h
      · exact ⟨n, hi, le_rfl, by rw [h, tight_self, cost_self]; omega⟩
      · refine ⟨i + 2, by omega, h, (cost_le_one (hG.sub _ _ _ _ (hu (i + 1) (by omega)) ?_
          (hd.right _ _))).trans (by omega)⟩
        exact (tight_spec hd (by omega)).2.1
    have := le_cost_of_isHop hd hG hu hn (i := a) (j := b) (by omega) hbn
    have := cost_triangle hd hG (u a) (tight hd u n (i + 1)) (u b)
    omega
  have h := hd.btw_of_le hl hr key.le
  exact ⟨h, hl, (hd.trans_left hr h).1, fun h ↦ by rw [h] at key; exact lt_irrefl _ key⟩

/-- A path that realizes the cost, pulled tight, runs along a segment, and it still consists of
good segments. -/
lemma tight_geod : Geod d (tight hd u n) n ∧ IsHop Good (tight hd u n) n := by
  have h := fun i ↦ tight_step hd hG hu hn (i := i)
  refine ⟨hd.geod_of_local (fun i hi ↦ ?_) fun i hi ↦ (h i hi).2.2.2, fun i hi ↦
    hG.sub _ _ _ _ (hu i hi) (h i hi).2.1 (h i hi).2.2.1⟩
  have h1 := (hd.trans_left (tight_spec hd hi).2.2 (h i (by omega)).1).1
  exact (hd.trans_right h1 (h (i + 1) hi).2.2.1).1

/-- The points of a path pulled tight are distinct. -/
lemma le_dist_tight {i j : ℕ} (hij : i ≤ j) (hj : j ≤ n) :
    j - i ≤ d (tight hd u n i) (tight hd u n j) :=
  (tight_geod hd hG hu hn).1.le_dist hd (fun _ hi ↦ (tight_step hd hG hu hn hi).2.2.2) i j hij hj

end

end Gersten.Brinkmann
