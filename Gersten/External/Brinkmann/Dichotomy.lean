module

public import Gersten.External.Brinkmann.Pieces
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Tactic.Ring

/-!
# The cost drops or strong pieces appear

Suppose every long good segment contains a piece of a given kind. After a bounded time, the cost
of a segment has dropped by a definite factor, or the image of the segment has contained many such
pieces, in proportion to the cost.
-/

@[expose] public section

namespace Gersten.Brinkmann

variable {F V : Type*} [Group F] [MulAction F V] {d : V → V → ℕ} {Good R : V → V → Prop}
  {α : MulAut F} {h h' : V → V}

/-- A hop path of minimal length along the segment from `a` to `b`. -/
lemma exists_geod (hd : IsTreeDist d) (hG : IsGood d Good) (a b : V) :
    ∃ v, v 0 = a ∧ v (cost Good a b) = b ∧ IsHop Good v (cost Good a b) ∧
      Geod d v (cost Good a b) := by
  obtain ⟨v, h0, hn, hv⟩ := exists_isHop_cost hd hG a b
  have := tight_geod hd hG hv (by rw [h0, hn])
  exact ⟨_, by rw [tight_zero, h0], by rw [tight_self, hn], this.2, this.1⟩

lemma cost_le_sum (hd : IsTreeDist d) (hG : IsGood d Good) (u : ℕ → V) (r : ℕ) :
    cost Good (u 0) (u r) ≤ ∑ i ∈ Finset.range r, cost Good (u i) (u (i + 1)) := by
  induction r with
  | zero => simp [cost_self]
  | succ r ih =>
    rw [Finset.sum_range_succ]
    exact (cost_triangle hd hG _ (u r) _).trans (by omega)

lemma exists_cancels_iterate (hd : IsTreeDist d) (hF : IsTreeAction F d)
    (hh : ∀ (γ : F) x, h (γ • x) = α γ • h x) (hh' : ∀ (γ : F) x, h' (γ • x) = α⁻¹ γ • h' x)
    (n : ℕ) : ∃ C, ∀ j ≤ n, Cancels d h^[j] C := by
  choose C hC using fun j ↦ exists_cancels hd hF (β := α ^ j) (iterate_smul hh j)
    (ψ := h'^[j]) (by simpa only [inv_pow] using iterate_smul hh' j)
  refine ⟨∑ j ∈ Finset.range (n + 1), C j, fun j hj a b c habc ↦ ?_⟩
  obtain ⟨z, hz, hz'⟩ := hC j a b c habc
  exact ⟨z, hz, hz'.trans (Finset.single_le_sum (f := C) (fun _ _ ↦ Nat.zero_le _)
    (Finset.mem_range.mpr (by omega)))⟩

/-- The dichotomy. -/
theorem exists_dichotomy (hd : IsTreeDist d) (hF : IsTreeAction F d) (hG : IsGood d Good)
    (hα : IsAtoroidal α) (hh : ∀ (γ : F) x, h (γ • x) = α γ • h x)
    (hh' : ∀ (γ : F) x, h' (γ • x) = α⁻¹ γ • h' x)
    (hGh : ∀ a b, Good a b → Good (h a) (h b)) {L : ℕ}
    (hL : ∀ x y, Good x y → L ≤ d x y → ∃ x' y', Btw d x x' y ∧ Btw d x' y' y ∧ R x' y') :
    ∃ n N, 1 ≤ n ∧ 1 ≤ N ∧ ∀ a b, N ≤ cost Good a b →
      cost Good (h^[n] a) (h^[n] b) * (4 * N) ≤ cost Good a b * (4 * N - 1) ∨
        ∃ j ≤ n, ∃ r, cost Good a b ≤ r * (4 * N * (n + 1)) ∧
          HasPieces d R (h^[j] a) (h^[j] b) r := by
  classical
  obtain ⟨N₀, n₀, hlong⟩ := exists_long_step hd hF hG hα hh hGh L
  obtain ⟨C, hC⟩ := exists_cancels_iterate hd hF hh hh' n₀
  set N := N₀ + 2 * C + 4 with hN
  refine ⟨n₀ + 1, N, by omega, by omega, fun a b hab ↦ ?_⟩
  obtain ⟨v, rfl, hb, hv, hgeo⟩ := exists_geod hd hG a b
  set c := cost Good (v 0) b with hc
  have hvc : cost Good (v 0) (v c) = c := by rw [hb]
  -- Cut the path into blocks of `N` steps.
  set r := c / N with hr
  have hrc : r * N ≤ c := Nat.div_mul_le_self c N
  have hcr : c < (r + 1) * N := by
    rw [mul_comm]; exact Nat.lt_mul_div_succ c (by omega)
  have hr1 : 1 ≤ r := (Nat.one_le_div_iff (by omega)).mpr hab
  set u := fun i ↦ v (min (i * N) c) with hu
  have hu' (i : ℕ) (hi : i ≤ r) : u i = v (i * N) := by
    simp only [hu, min_eq_left ((Nat.mul_le_mul_right N hi).trans hrc)]
  have hu0 : u 0 = v 0 := by simp [hu]
  have hur : u (r + 1) = b := by simp only [hu, min_eq_right hcr.le, hb]
  have hugeo : Geod d u (r + 1) := fun i j k hij hjk _ ↦
    hgeo _ _ _ (min_le_min_right _ (Nat.mul_le_mul_right _ hij))
      (min_le_min_right _ (Nat.mul_le_mul_right _ hjk)) (min_le_right _ _)
  have hblock (i : ℕ) (hi : i < r) : (i + 1) * N ≤ c := (Nat.mul_le_mul_right N hi).trans hrc
  have hhop (i : ℕ) (hi : i < r) : IsHop Good (fun k ↦ v (i * N + k)) N := fun k hk ↦
    hv _ (by have := hblock i hi; rw [add_mul, one_mul] at this; omega)
  have hle (n i : ℕ) (hi : i < r) : cost Good (h^[n] (u i)) (h^[n] (u (i + 1))) ≤ N := by
    refine (cost_iterate_le hd hG hGh n _ _).trans ?_
    have := cost_le (hhop i hi)
    rwa [add_zero, ← hu' i hi.le, show i * N + N = (i + 1) * N by ring, ← hu' (i + 1) hi] at this
  set J := (Finset.range r).filter
    fun i ↦ cost Good (h^[n₀ + 1] (u i)) (h^[n₀ + 1] (u (i + 1))) < N with hJ
  by_cases hJr : r ≤ 2 * J.card
  · -- The cost drops in many blocks.
    left
    have h1 := cost_le_sum hd hG (fun i ↦ h^[n₀ + 1] (u i)) (r + 1)
    simp only [hu0, hur] at h1
    have h2 : ∑ i ∈ Finset.range r, cost Good (h^[n₀ + 1] (u i)) (h^[n₀ + 1] (u (i + 1))) +
        J.card ≤ r * N := by
      rw [hJ, Finset.card_filter, ← Finset.sum_add_distrib]
      refine (Finset.sum_le_card_nsmul _ _ N fun i hi ↦ ?_).trans (by simp)
      have := hle (n₀ + 1) i (Finset.mem_range.mp hi)
      split_ifs <;> omega
    have h3 : cost Good (h^[n₀ + 1] (u r)) (h^[n₀ + 1] (u (r + 1))) ≤ c - r * N := by
      refine (cost_iterate_le hd hG hGh _ _ _).trans ?_
      have := cost_le (Good := Good) (v := fun k ↦ v (r * N + k)) (n := c - r * N)
        fun k hk ↦ hv _ (by omega)
      simpa only [add_zero, ← hu' r le_rfl, Nat.add_sub_cancel' hrc, hb, ← hur] using this
    rw [Finset.sum_range_succ] at h1
    have h4 : cost Good (h^[n₀ + 1] (v 0)) (h^[n₀ + 1] b) + J.card ≤ c := by
      rw [hur] at h1 h3; omega
    have h5 : c ≤ 4 * N * J.card := by
      calc c ≤ (r + 1) * N := hcr.le
        _ ≤ (2 * r) * N := Nat.mul_le_mul_right _ (by omega)
        _ ≤ (2 * (2 * J.card)) * N := by gcongr
        _ = _ := by ring
    calc _ ≤ (c - J.card) * (4 * N) := Nat.mul_le_mul_right _ (by omega)
      _ = c * (4 * N) - 4 * N * J.card := by rw [Nat.sub_mul, mul_comm (4 * N)]
      _ ≤ c * (4 * N) - c := Nat.sub_le_sub_left h5 _
      _ = _ := by rw [Nat.mul_sub, mul_one]
  · -- In many blocks the cost does not drop, and so a long step appears.
    right
    push Not at hJr
    set I := (Finset.range r).filter
      fun i ↦ ¬ cost Good (h^[n₀ + 1] (u i)) (h^[n₀ + 1] (u (i + 1))) < N with hI
    have hIJ : J.card + I.card = r :=
      (Finset.card_filter_add_card_filter_not _).trans (Finset.card_range r)
    have key (i : ℕ) (hi : i ∈ I) : ∃ j ≤ n₀, ∃ x' y',
        Inner d C (h^[j] (u i)) (h^[j] (u (i + 1))) x' y' ∧ R x' y' := by
      obtain ⟨hir, hcost⟩ := Finset.mem_filter.mp hi
      rw [Finset.mem_range] at hir
      have hcost' := le_antisymm (hle (n₀ + 1) i hir) (not_lt.mp hcost)
      obtain ⟨w, hw⟩ : ∃ w : ℕ → V, w = fun k ↦ v (i * N + k) := ⟨_, rfl⟩
      have hhopw : IsHop Good w N := hw ▸ hhop i hir
      have hw0 : u i = w 0 := by rw [hu' i hir.le, hw]; simp
      have hwN : u (i + 1) = w N := by rw [hu' (i + 1) hir, hw]; ring_nf
      have hwgeo : Geod d w N := hw ▸ fun k k' k'' hk hk' hk'' ↦
        hgeo _ _ _ (by omega) (by omega)
          (by have := hblock i hir; rw [add_mul, one_mul] at this; omega)
      rw [hw0, hwN] at hcost' ⊢
      have hcostj {j : ℕ} (hj : j ≤ n₀) := cost_iterate_eq hd hG hGh hhopw hcost'
        (hj.trans (Nat.le_succ n₀))
      obtain ⟨k, j, hk, hk', hj, hlen⟩ := hlong w N hhopw hwgeo (hcostj le_rfl)
        (C + 2) (by omega) (by omega)
      have hhopj := hhopw.iterate hGh j
      have hgeoj := tight_geod hd hG hhopj (hcostj hj)
      obtain ⟨x', y', hx', hy', hR⟩ := hL _ _ (hgeoj.2 k (by omega)) hlen
      have h1 := hgeoj.1 0 k N (by omega) (by omega) le_rfl
      have h2 := hgeoj.1 k (k + 1) N (by omega) (by omega) le_rfl
      have h3 := le_dist_tight hd hG hhopj (hcostj hj) (i := 0) (j := k) (by omega) (by omega)
      have h4 := le_dist_tight hd hG hhopj (hcostj hj) (i := k + 1) (j := N) (by omega) le_rfl
      simp only [tight_zero, tight_self, Function.comp_apply] at h1 h2 h3 h4
      have hy'' := hd.trans_right hx' hy'
      have h5 := hd.trans_left h2 hx'
      have h6 := hd.trans_right h1 h5.2
      have h7 := hd.trans_left h5.1 hy'
      refine ⟨j, hj, x', y', ⟨h6.2, h7.2, ?_, ?_⟩, hR⟩
      · have := h6.1; unfold Btw at this; omega
      · have := (hd.trans_left h2 hy''.2).1
        unfold Btw at this; omega
    choose! j hj hpiece using key
    -- One time serves many blocks.
    obtain ⟨j₀, hj₀, hcard⟩ : ∃ j₀ ≤ n₀, I.card ≤ (I.filter (j · = j₀)).card * (n₀ + 1) := by
      by_contra! H
      have h1 := Finset.card_eq_sum_card_fiberwise (s := I) (t := Finset.range (n₀ + 1)) (f := j)
        fun i hi ↦ by simpa [Nat.lt_succ_iff] using hj i hi
      have h2 := Finset.sum_lt_sum_of_nonempty (s := Finset.range (n₀ + 1)) (by simp)
        fun j hj ↦ H j (by simpa [Nat.lt_succ_iff] using hj)
      rw [← Finset.sum_mul, ← h1, Finset.sum_const, Finset.card_range, smul_eq_mul,
        mul_comm] at h2
      exact lt_irrefl _ h2
    refine ⟨j₀, by omega, _, ?_, hu0 ▸ hur ▸ (hugeo.hasPieces (I.filter (j · = j₀))
      (R := fun x y ↦ ∃ x' y', Inner d C (h^[j₀] x) (h^[j₀] y) x' y' ∧ R x' y')
      fun i hi ↦ ?_).map hd (hC j₀ hj₀) fun x y hxy ↦ hxy⟩
    · calc c ≤ (r + 1) * N := hcr.le
        _ ≤ (2 * I.card) * N := Nat.mul_le_mul_right _ (by omega)
        _ ≤ (2 * ((I.filter (j · = j₀)).card * (n₀ + 1))) * N := by gcongr
        _ = (I.filter (j · = j₀)).card * (2 * N * (n₀ + 1)) := by ring
        _ ≤ _ := by gcongr <;> omega
    · obtain ⟨hiI, hij⟩ := Finset.mem_filter.mp hi
      exact ⟨(Finset.mem_range.mp (Finset.mem_filter.mp hiI).1).trans (Nat.lt_succ_self r),
        hij ▸ hpiece i hiI⟩

end Gersten.Brinkmann
