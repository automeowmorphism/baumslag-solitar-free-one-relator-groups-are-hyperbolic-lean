module

public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Fintype.Card
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.BigOperators.Field
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.Archimedean.Real.Basic
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Data.Finset.Max
import Mathlib.Topology.Algebra.Monoid
import Mathlib.Topology.MetricSpace.ProperSpace.Real
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Weights for a matrix of natural numbers

We use positive weights `w` with `w N ≤ L w` in place of Perron–Frobenius eigenvectors.
-/

@[expose] public section

namespace Gersten.Brinkmann

variable {ι : Type*} [Fintype ι] {N : ι → ι → ℕ} {L : ℝ} {w : ι → ℝ}

/-- The matrix `N` multiplies the positive weights `w` by at most `L`. -/
def IsFactor (N : ι → ι → ℕ) (L : ℝ) (w : ι → ℝ) : Prop :=
  (∀ i, 0 < w i) ∧ ∀ j, ∑ i, w i * N i j ≤ L * w j

lemma IsFactor.mono (hw : IsFactor N L w) {L' : ℝ} (h : L ≤ L') : IsFactor N L' w :=
  ⟨hw.1, fun j ↦ (hw.2 j).trans (mul_le_mul_of_nonneg_right h (hw.1 j).le)⟩

lemma IsFactor.nonneg [Nonempty ι] (hw : IsFactor N L w) : 0 ≤ L := by
  obtain ⟨j⟩ := ‹Nonempty ι›
  have h1 : 0 ≤ ∑ i, w i * N i j :=
    Finset.sum_nonneg fun i _ ↦ mul_nonneg (hw.1 i).le (Nat.cast_nonneg _)
  exact nonneg_of_mul_nonneg_left (h1.trans (hw.2 j)) (hw.1 j)

lemma IsFactor.mul_le (hw : IsFactor N L w) (i j : ι) : w i * N i j ≤ L * w j :=
  (Finset.single_le_sum (f := fun i ↦ w i * (N i j : ℝ))
    (fun i _ ↦ mul_nonneg (hw.1 i).le (Nat.cast_nonneg _)) (Finset.mem_univ i)).trans (hw.2 j)

/-- Row weights give column weights, for every larger factor. -/
theorem IsFactor.exists_transpose [Nonempty ι] (hw : IsFactor N L w) {L' : ℝ} (hL : L < L') :
    ∃ x, IsFactor (fun i j ↦ N j i) L' x := by
  have hL0 := hw.nonneg
  have hL' : 0 < L' := hL0.trans_lt hL
  let f (m : ℕ) : ι → ℝ := Nat.rec (fun _ ↦ 1) (fun _ g i ↦ ∑ j, g j * N i j) m
  have hf0 (i : ι) : f 0 i = 1 := rfl
  have hf (m : ℕ) (i : ι) : f (m + 1) i = ∑ j, f m j * N i j := rfl
  have hpos (m : ℕ) (i : ι) : 0 ≤ f m i := by
    induction m generalizing i with
    | zero => rw [hf0]; exact zero_le_one
    | succ m ih => rw [hf]; exact Finset.sum_nonneg fun j _ ↦ mul_nonneg (ih j) (Nat.cast_nonneg _)
  have hsum (m : ℕ) : ∑ i, w i * f m i ≤ L ^ m * ∑ i, w i := by
    induction m with
    | zero => simp [hf0]
    | succ m ih =>
      calc ∑ i, w i * f (m + 1) i = ∑ j, f m j * ∑ i, w i * N i j := by
            simp only [hf, Finset.mul_sum]
            rw [Finset.sum_comm]
            exact Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun i _ ↦ by ring
        _ ≤ ∑ j, f m j * (L * w j) :=
            Finset.sum_le_sum fun j _ ↦ mul_le_mul_of_nonneg_left (hw.2 j) (hpos m j)
        _ = L * ∑ j, w j * f m j := by
            rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun j _ ↦ by ring
        _ ≤ L * (L ^ m * ∑ i, w i) := mul_le_mul_of_nonneg_left ih hL0
        _ = L ^ (m + 1) * ∑ i, w i := by ring
  have hS : 0 < ∑ i, w i := Finset.sum_pos (fun i _ ↦ hw.1 i) Finset.univ_nonempty
  obtain ⟨i₀, -, hi₀⟩ := Finset.exists_min_image Finset.univ w Finset.univ_nonempty
  have hr0 : 0 ≤ L / L' := div_nonneg hL0 hL'.le
  obtain ⟨M, hM⟩ := exists_pow_lt_of_lt_one (div_pos (hw.1 i₀) hS) ((div_lt_one hL').mpr hL)
  replace hM : (L / L') ^ (M + 1) < w i₀ / ∑ i, w i :=
    (pow_le_pow_of_le_one hr0 ((div_lt_one hL').mpr hL).le M.le_succ).trans_lt hM
  have hM' (i : ι) : f (M + 1) i ≤ L' ^ (M + 1) := by
    have h1 : w i₀ * f (M + 1) i ≤ L ^ (M + 1) * ∑ i, w i :=
      ((mul_le_mul_of_nonneg_right (hi₀ i (Finset.mem_univ i)) (hpos (M + 1) i)).trans
        (Finset.single_le_sum (f := fun i ↦ w i * f (M + 1) i)
          (fun i _ ↦ mul_nonneg (hw.1 i).le (hpos (M + 1) i)) (Finset.mem_univ i))).trans
        (hsum (M + 1))
    rw [div_pow, div_lt_div_iff₀ (pow_pos hL' (M + 1)) hS] at hM
    exact le_of_mul_le_mul_left (h1.trans hM.le) (hw.1 i₀)
  refine ⟨fun i ↦ ∑ m ∈ Finset.range (M + 1), f m i / L' ^ m, fun i ↦ ?_, fun i ↦ ?_⟩
  · refine Finset.sum_pos' (fun m _ ↦ div_nonneg (hpos m i) (pow_pos hL' m).le)
      ⟨0, by simp, by simp [hf0]⟩
  · have h1 : ∑ j, (∑ m ∈ Finset.range (M + 1), f m j / L' ^ m) * (N i j : ℝ) =
        ∑ m ∈ Finset.range (M + 1), f (m + 1) i / L' ^ m := by
      simp only [Finset.sum_mul, hf, Finset.sum_div]
      rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun m _ ↦ Finset.sum_congr rfl fun j _ ↦ by ring
    have h2 : ∑ m ∈ Finset.range (M + 1), f (m + 1) i / L' ^ m =
        L' * ∑ m ∈ Finset.range (M + 1), f (m + 1) i / L' ^ (m + 1) := by
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun m _ ↦ by rw [pow_succ]; field_simp
    have h3 := Finset.sum_range_succ' (fun m ↦ f m i / L' ^ m) (M + 1)
    have h4 := Finset.sum_range_succ (fun m ↦ f m i / L' ^ m) (M + 1)
    have h5 : f (M + 1) i / L' ^ (M + 1) ≤ 1 := (div_le_one (pow_pos hL' _)).mpr (hM' i)
    simp only [pow_zero, div_one, hf0] at h3
    rw [h1, h2]
    exact mul_le_mul_of_nonneg_left (by linarith) hL'.le

/-- The weights of an irreducible matrix are comparable. -/
theorem IsFactor.le_pow_mul (hw : IsFactor N L w)
    (hN : ∀ P : Finset ι, P.Nonempty → (∃ j, j ∉ P) → ∃ i ∈ P, ∃ j ∉ P, N i j ≠ 0) (i g : ι) :
    w i ≤ max L 1 ^ Fintype.card ι * w g := by
  classical
  set C := max L 1
  have hC : 1 ≤ C := le_max_right _ _
  let A (m : ℕ) : Finset ι := Finset.univ.filter fun f ↦ w f ≤ C ^ m * w g
  have hA (m : ℕ) (f : ι) : f ∈ A m ↔ w f ≤ C ^ m * w g := by simp [A]
  have hg (m : ℕ) : g ∈ A m := (hA _ _).mpr (le_mul_of_one_le_left (hw.1 g).le (one_le_pow₀ hC))
  have hsub (m : ℕ) : A m ⊆ A (m + 1) := fun f hf ↦ (hA _ _).mpr (((hA _ _).mp hf).trans
    (mul_le_mul_of_nonneg_right (pow_le_pow_right₀ hC m.le_succ) (hw.1 g).le))
  have key (m : ℕ) : m + 1 ≤ (A m).card ∨ A m = Finset.univ := by
    induction m with
    | zero => exact .inl (Finset.card_pos.mpr ⟨g, hg 0⟩)
    | succ m ih =>
      by_cases hu : A m = Finset.univ
      · exact .inr (Finset.eq_univ_of_forall fun f ↦ hsub m (hu ▸ Finset.mem_univ f))
      · have h1 := ih.resolve_right hu
        obtain ⟨f, hf⟩ : ∃ f, f ∉ A m := by
          by_contra! h; exact hu (Finset.eq_univ_of_forall h)
        obtain ⟨i, hi, j, hj, hij⟩ := hN (A m)ᶜ ⟨f, Finset.mem_compl.mpr hf⟩
          ⟨g, fun h ↦ Finset.mem_compl.mp h (hg m)⟩
        rw [Finset.mem_compl] at hi hj
        push Not at hj
        have h2 : i ∈ A (m + 1) := (hA _ _).mpr <| by
          have h3 : (1 : ℝ) ≤ N i j := by exact_mod_cast Nat.one_le_iff_ne_zero.mpr hij
          calc w i ≤ w i * N i j := le_mul_of_one_le_right (hw.1 i).le h3
            _ ≤ L * w j := hw.mul_le i j
            _ ≤ C * w j := mul_le_mul_of_nonneg_right (le_max_left _ _) (hw.1 j).le
            _ ≤ C * (C ^ m * w g) := mul_le_mul_of_nonneg_left ((hA _ _).mp hj) (by linarith)
            _ = C ^ (m + 1) * w g := by ring
        have h4 : (A m).card < (A (m + 1)).card :=
          Finset.card_lt_card ((Finset.ssubset_iff_of_subset (hsub m)).mpr ⟨i, h2, hi⟩)
        exact .inl (by omega)
  refine (hA _ _).mp (?_ : i ∈ A (Fintype.card ι))
  rcases key (Fintype.card ι) with h | h
  · have := Finset.card_le_univ (A (Fintype.card ι)); omega
  · rw [h]; exact Finset.mem_univ i

/-- The least factor is attained, if the weights stay in a compact set. -/
theorem exists_isFactor_of_forall_lt {c : ℝ} (hc : 0 < c)
    (h : ∀ L', L < L' → ∃ w, IsFactor N L' w ∧ ∀ i, c ≤ w i ∧ w i ≤ 1) :
    ∃ w, IsFactor N L w := by
  let K (m : ℕ) : Set (ι → ℝ) := (Set.univ.pi fun _ ↦ Set.Icc c 1) ∩
    {w | ∀ j, ∑ i, w i * N i j ≤ (L + 1 / (m + 1)) * w j}
  have hcl (m : ℕ) : IsClosed {w : ι → ℝ | ∀ j, ∑ i, w i * N i j ≤ (L + 1 / (m + 1)) * w j} := by
    simp only [Set.ofPred_forall]
    exact isClosed_iInter fun j ↦ isClosed_le
      (continuous_finsetSum _ fun i _ ↦ (continuous_apply i).mul continuous_const)
      (continuous_const.mul (continuous_apply j))
  have hcpt : IsCompact (Set.univ.pi fun _ : ι ↦ Set.Icc c 1) :=
    isCompact_univ_pi fun _ ↦ isCompact_Icc
  obtain ⟨w, hw⟩ := IsCompact.nonempty_iInter_of_sequence_nonempty_isCompact_isClosed K
    (fun m w ⟨h1, h2⟩ ↦ ⟨h1, fun j ↦ (h2 j).trans (mul_le_mul_of_nonneg_right (by
      push_cast
      gcongr
      linarith) (hc.le.trans (h1 j (Set.mem_univ j)).1))⟩)
    (fun m ↦ by
      obtain ⟨w, h1, h2⟩ := h (L + 1 / (m + 1)) (lt_add_of_pos_right _ (by positivity))
      exact ⟨w, fun i _ ↦ h2 i, h1.2⟩)
    (hcpt.inter_right (hcl 0)) (fun m ↦ hcpt.isClosed.inter (hcl m))
  rw [Set.mem_iInter] at hw
  refine ⟨w, fun i ↦ hc.trans_le ((hw 0).1 i (Set.mem_univ i)).1, fun j ↦ ?_⟩
  have hlim : Filter.Tendsto (fun m : ℕ ↦ (L + 1 / ((m : ℝ) + 1)) * w j) Filter.atTop
      (nhds ((L + 0) * w j)) :=
    (tendsto_const_nhds.add tendsto_one_div_add_atTop_nhds_zero_nat).mul_const _
  rw [add_zero] at hlim
  exact ge_of_tendsto' hlim fun m ↦ (hw m).2 j

/-- If one column is strict, then the factor can be lowered on a set of types that contains it. -/
theorem IsFactor.exists_lt (hw : IsFactor N L w) {t : ι} (ht : ∑ i, w i * N i t < L * w t) :
    ∃ G : Finset ι, t ∈ G ∧ (∀ i ∈ G, ∀ j ∉ G, N i j = 0) ∧ ∃ L' < L, ∃ w' : ι → ℝ,
      (∀ i, 0 < w' i) ∧ ∀ j ∈ G, ∑ i, w' i * N i j ≤ L' * w' j := by
  classical
  have : Nonempty ι := ⟨t⟩
  have hL : 0 < L := by
    have h1 : 0 ≤ ∑ i, w i * N i t :=
      Finset.sum_nonneg fun i _ ↦ mul_nonneg (hw.1 i).le (Nat.cast_nonneg _)
    exact pos_of_mul_pos_left (h1.trans_lt ht) (hw.1 t).le
  let X (G : Finset ι) : Prop := t ∈ G ∧ ∃ w, IsFactor N L w ∧ ∀ j ∈ G, ∑ i, w i * N i j < L * w j
  have hX : X {t} := ⟨Finset.mem_singleton_self t, w, hw, fun j hj ↦ by
    rwa [Finset.mem_singleton.mp hj]⟩
  obtain ⟨G, ⟨h1, w, hw, h2⟩, hmax⟩ : ∃ G, X G ∧ ∀ G', X G' → G'.card ≤ G.card := by
    obtain ⟨G, hG, hG'⟩ := Finset.exists_max_image (Finset.univ.filter X) Finset.card
      ⟨{t}, by simpa using hX⟩
    exact ⟨G, by simpa using hG, fun G' h ↦ hG' G' (by simpa using h)⟩
  have hclosed : ∀ i ∈ G, ∀ j ∉ G, N i j = 0 := by
    intro i hi j hj
    by_contra hij
    let u (j : ι) : ℝ := (∑ i, w i * N i j) / L
    have hu (j : ι) : L * u j = ∑ i, w i * N i j := mul_div_cancel₀ _ hL.ne'
    have hu0 (j : ι) : 0 ≤ u j := div_nonneg
      (Finset.sum_nonneg fun i _ ↦ mul_nonneg (hw.1 i).le (Nat.cast_nonneg _)) hL.le
    have hu1 (j : ι) : u j ≤ w j := (div_le_iff₀' hL).mpr (hw.2 j)
    have hsum (l : ι) : ∑ i, (w i + u i) * (N i l : ℝ) = L * u l + ∑ i, u i * N i l := by
      rw [hu, ← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun i _ ↦ add_mul _ _ _
    have hle (l : ι) : ∑ i, u i * (N i l : ℝ) ≤ L * u l := by
      rw [hu]
      exact Finset.sum_le_sum fun i _ ↦ mul_le_mul_of_nonneg_right (hu1 i) (Nat.cast_nonneg _)
    have hX' : X (insert j G) := by
      refine ⟨Finset.mem_insert_of_mem h1, fun i ↦ w i + u i,
        ⟨fun i ↦ add_pos_of_pos_of_nonneg (hw.1 i) (hu0 i), fun l ↦ ?_⟩, fun l hl ↦ ?_⟩
      · rw [hsum, mul_add]
        linarith [hle l, hu l, hw.2 l]
      · rw [hsum, mul_add]
        rcases Finset.mem_insert.mp hl with rfl | hl
        · have h3 : ∑ i, u i * (N i l : ℝ) < ∑ i, w i * N i l :=
            Finset.sum_lt_sum
              (fun i _ ↦ mul_le_mul_of_nonneg_right (hu1 i) (Nat.cast_nonneg _))
              ⟨i, Finset.mem_univ i, mul_lt_mul_of_pos_right ((div_lt_iff₀' hL).mpr (h2 i hi))
                (by exact_mod_cast Nat.pos_of_ne_zero hij)⟩
          linarith [hw.2 l]
        · linarith [hle l, hu l, h2 l hl]
    have := hmax _ hX'
    rw [Finset.card_insert_of_notMem hj] at this
    omega
  obtain ⟨j₀, hj₀, hj₀'⟩ := Finset.exists_max_image G (fun j ↦ (∑ i, w i * N i j) / w j) ⟨t, h1⟩
  exact ⟨G, h1, hclosed, (∑ i, w i * N i j₀) / w j₀, (div_lt_iff₀ (hw.1 j₀)).mpr (h2 j₀ hj₀), w,
    hw.1, fun j hj ↦ (div_le_iff₀ (hw.1 j)).mp (hj₀' j hj)⟩

end Gersten.Brinkmann
