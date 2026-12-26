module

public import Gersten.External.Brinkmann.NoTurn
public import Gersten.External.Brinkmann.Main
import Gersten.External.Brinkmann.Cayley
import Gersten.External.Brinkmann.Retract
import Gersten.External.Brinkmann.Weighted
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.Archimedean.Real.Basic
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Data.Finset.Max
import Mathlib.Data.Fintype.EquivFin
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# The top stratum exists

A tree with the least factor `L` and the least number of types is a top stratum.
-/

@[expose] public section

namespace Gersten.Brinkmann

section

variable {k : ℕ} {α : MulAut (FreeGroup (Fin k))}

lemma IsAtoroidal.two_le (hα : IsAtoroidal α) (hk : 1 ≤ k) : 2 ≤ k := by
  by_contra! hlt
  obtain rfl : k = 1 := by omega
  let g : FreeGroup (Fin 1) := FreeGroup.of 0
  have h1 (x : FreeGroup (Fin 1)) : ∃ z : ℤ, x = g ^ z := by
    induction x using FreeGroup.induction_on with
    | one => exact ⟨0, by simp⟩
    | of i => exact ⟨1, by simp [g, Subsingleton.elim i 0]⟩
    | inv_of i _ => exact ⟨-1, by simp [g, Subsingleton.elim i 0]⟩
    | mul x y hx hy =>
      obtain ⟨a, rfl⟩ := hx
      obtain ⟨b, rfl⟩ := hy
      exact ⟨a + b, (zpow_add g a b).symm⟩
  let ψ : FreeGroup (Fin 1) →* Multiplicative ℤ := FreeGroup.lift fun _ ↦ .ofAdd 1
  have h2 (z : ℤ) : (ψ (g ^ z)).toAdd = z := by simp [ψ, g]
  have hg : g ≠ 1 := fun h ↦ by have := h2 1; simp [h] at this
  obtain ⟨a, ha⟩ := h1 (α g)
  obtain ⟨b, hb⟩ := h1 (α⁻¹ g)
  have h3 : g ^ (a * b) = g ^ (1 : ℤ) := by
    rw [zpow_one, mul_comm, zpow_mul, ← hb, ← map_zpow, ← ha, MulAut.inv_apply_self]
  have h4 : a * b = 1 := by rw [← h2 (a * b), h3, h2]
  have h5 : a * a = 1 := by
    rcases Int.eq_one_or_neg_one_of_mul_eq_one h4 with rfl | rfl <;> rfl
  refine hα 2 (by norm_num) g hg 1 ?_
  rw [one_mul, inv_one, mul_one, pow_two, MulAut.mul_apply, ha, map_zpow, ha, ← zpow_mul, h5,
    zpow_one]

lemma exists_hasFactor (hk : 1 ≤ k) : ∃ L m, HasFactor α L m := by
  classical
  have hd : IsTreeDist (wordDist : FreeGroup (Fin k) → _ → ℕ) := isTreeDist_wordDist
  have hF := isTreeAction_wordDist (ι := Fin k)
  obtain ⟨ι, _, n, N, w, hR, hw, -⟩ := exists_isRep_of_weight (F := FreeGroup (Fin k)) (α := α)
    (h := α) (W := fun x y ↦ (wordDist x y : ℝ)) hd hF
    (fun a x b hx ↦ by beta_reduce; exact_mod_cast hx) (fun x ↦ by simp [hd.self])
    (fun x y ↦ by rw [hd.comm]) (fun γ x y ↦ by rw [hF.dist_smul]) (fun _ _ _ ↦ Nat.cast_nonneg _)
    (fun γ x ↦ by simp) (fun x y h1 h2 ↦ by simp [h1] at h2) fun v ↦
      ⟨FreeGroup.of ⟨0, hk⟩, fun h0 ↦ FreeGroup.of_ne_one (⟨0, hk⟩ : Fin k)
        (hF.free _ v ((hd.eq_zero_iff _ _).mp (by exact_mod_cast h0)).symm)⟩
  refine ⟨∑ j, ∑ i, (N i j : ℝ), _, hasFactor_of ⟨_, _, _, n, α, ⟨1⟩, hR⟩ (w := fun _ ↦ 1)
    ⟨fun _ ↦ one_pos, fun j ↦ ?_⟩⟩
  simp only [one_mul, mul_one]
  exact Finset.single_le_sum (f := fun j ↦ ∑ i, (N i j : ℝ))
    (fun j _ ↦ Finset.sum_nonneg fun i _ ↦ Nat.cast_nonneg _) (Finset.mem_univ j)

end

section

variable {F ι V A : Type*} [Group F] [MulAction F V] [MulAction F A] [Fintype ι] {α : MulAut F}
  {d : V → V → ℕ} {n : ι → V → V → ℕ} {N : ι → ι → ℕ} {h : V → V} {w : ι → ℝ} {L : ℝ} {org : A → V}
  {rev D : A → A}

lemma IsRep.one_le_factor (hR : IsRep α d n N h) (hw : ∀ i, 0 < w i) (hV : Nonempty V)
    (hN : ∀ j, ∑ i, w i * N i j = L * w j) : 1 ≤ L := by
  classical
  have hT := hR.isTight hw hN
  obtain ⟨x₀⟩ := hV
  obtain ⟨γ₀, i₀, -⟩ := hR.moves x₀
  obtain ⟨j, -, hj⟩ := Finset.exists_min_image Finset.univ w ⟨i₀, Finset.mem_univ i₀⟩
  by_cases h0 : ∃ i, N i j ≠ 0
  · obtain ⟨i, hi⟩ := h0
    have h1 : (1 : ℝ) ≤ N i j := by exact_mod_cast Nat.one_le_iff_ne_zero.mpr hi
    have h2 : w i * N i j ≤ L * w j := (Finset.single_le_sum (f := fun i ↦ w i * (N i j : ℝ))
      (fun i _ ↦ mul_nonneg (hw i).le (Nat.cast_nonneg _)) (Finset.mem_univ i)).trans_eq (hN j)
    have h3 := hj i (Finset.mem_univ i)
    refine le_of_mul_le_mul_right ?_ (hw j)
    calc 1 * w j ≤ w i := by rwa [one_mul]
      _ ≤ w i * N i j := le_mul_of_one_le_right (hw i).le h1
      _ ≤ L * w j := h2
  · push Not at h0
    have h1 : L * w j = 0 := by rw [← hN]; simp [h0]
    have hL : L = 0 := (mul_eq_zero.mp h1).resolve_right (hw j).ne'
    obtain ⟨γ, i, hi⟩ := hR.moves (h x₀)
    have h2 := hT.le_mul x₀ (α.symm γ • x₀)
    rw [hL, zero_mul, hT.smul, MulEquiv.apply_symm_apply] at h2
    exact absurd ((weight_eq_zero hw).mp (hT.eq_zero h2) i) hi

/-- If the factor is one, then the map keeps the number of edges. -/
theorem IsRep.sum_map_eq (hR : IsRep α d n N h) (hw : ∀ i, 0 < w i)
    (hN : ∀ j, ∑ i, w i * N i j = 1 * w j)
    (hirr : ∀ P : Finset ι, P.Nonempty → (∃ j, j ∉ P) → ∃ i ∈ P, ∃ j ∉ P, N i j ≠ 0)
    (hS : IsDirs α d (weight w n) h org rev D) (hinv : ∀ (γ : F) g, γ • g ≠ rev g) (x y : V) :
    ∑ i, n i (h x) (h y) = ∑ i, n i x y := by
  classical
  have hT := hR.isTight hw hN
  have hd := hT.dist
  by_cases hι : IsEmpty ι
  · simp
  obtain ⟨j₀⟩ := not_isEmpty_iff.mp hι
  have hle (i j : ι) (hij : N i j ≠ 0) : w i ≤ w j := by
    have h1 : (1 : ℝ) ≤ N i j := by exact_mod_cast Nat.one_le_iff_ne_zero.mpr hij
    have h2 := (Finset.single_le_sum (f := fun i ↦ w i * (N i j : ℝ))
      (fun i _ ↦ mul_nonneg (hw i).le (Nat.cast_nonneg _)) (Finset.mem_univ i)).trans_eq (hN j)
    exact (le_mul_of_one_le_right (hw i).le h1).trans (h2.trans_eq (one_mul _))
  -- All weights are equal.
  obtain ⟨c, hc⟩ : ∃ c, ∀ i, w i = c := by
    obtain ⟨j, -, hj⟩ := Finset.exists_min_image Finset.univ w ⟨j₀, Finset.mem_univ j₀⟩
    refine ⟨w j, fun i ↦ (not_lt.mp fun hi ↦ ?_).antisymm (hj i (Finset.mem_univ i))⟩
    obtain ⟨i', h1, j', h2, h3⟩ := hirr (Finset.univ.filter fun i ↦ w j < w i)
      ⟨i, by simpa using hi⟩ ⟨j, by simp⟩
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, not_lt] at h1 h2
    exact (h1.trans_le (hle i' j' h3)).not_ge h2
  have hc0 : 0 < c := hc j₀ ▸ hw j₀
  have hN1 (j : ι) : ∑ i, N i j = 1 := by
    have h1 := hN j
    simp only [hc, ← Finset.mul_sum, one_mul] at h1
    exact_mod_cast mul_left_cancel₀ hc0.ne' (h1.trans (mul_one c).symm)
  have hNuniq (i i' j : ι) (h1 : N i j ≠ 0) (h2 : N i' j ≠ 0) : i = i' := by
    by_contra hne
    have h3 := Finset.sum_le_univ_sum_of_nonneg (s := {i, i'}) (f := fun i ↦ N i j)
      fun _ ↦ Nat.zero_le _
    rw [Finset.sum_pair hne, hN1] at h3
    omega
  -- Two types have different images.
  have hex (j : ι) : ∃ i, N i j ≠ 0 := by
    by_contra! h1
    have := hN1 j
    simp [h1] at this
  choose φ hφ using hex
  have hφs : Function.Surjective φ := fun i ↦ by
    by_cases h1 : ∃ j, j ∉ ({i} : Finset ι)
    · obtain ⟨i', h2, j, -, h3⟩ := hirr {i} ⟨i, by simp⟩ h1
      rw [Finset.mem_singleton.mp h2] at h3
      exact ⟨j, hNuniq _ _ j (hφ j) h3⟩
    · push Not at h1
      exact ⟨i, Finset.mem_singleton.mp (h1 _)⟩
  have hφi := Finite.injective_iff_surjective.mpr hφs
  have htype (g : A) : ∃ i, n i (org g) (org (rev g)) ≠ 0 := by
    by_contra! h1; exact (hS.edge g).2 ((weight_eq_zero hw).mpr h1)
  have hlen (g : A) : IsDirs.len (weight w n) org rev g = c := by
    obtain ⟨i, hi⟩ := htype g
    exact (hR.weight_eq (hS.edge g).1 hi).1.trans (hc i)
  have hDtype (g : A) (a i : ι) (ha : n a (org (D g)) (org (rev (D g))) ≠ 0)
      (hi : n i (org g) (org (rev g)) ≠ 0) : a = φ i := by
    refine hNuniq _ _ i ?_ (hφ i)
    rw [← hR.matrix a i _ _ (hS.edge g).1 hi]
    have h1 := (hR.count a).add _ _ _ (hS.first g).2.1
    have h2 := (hR.count a).add _ _ _ (hS.first g).2.2
    omega
  have hDinj (t t' : A) (h1 : D t = D t') : t = t' := by
    obtain ⟨a, ha⟩ := htype (D t)
    obtain ⟨i, hi⟩ := htype t
    obtain ⟨i', hi'⟩ := htype t'
    obtain rfl : i = i' := hφi ((hDtype t a i ha hi).symm.trans (hDtype t' a i' (h1 ▸ ha) hi'))
    obtain ⟨γ, ⟨h2, h3⟩ | ⟨h2, h3⟩⟩ := hR.orbit i _ _ _ _ (hS.edge t).1 (hS.edge t').1 hi hi'
    · have h4 : γ • t = t' := hS.ext _ _ (by rw [hS.org_smul, h2])
        (by rw [hS.rev_smul, hS.org_smul, h3])
      have h5 := hS.free hT (α γ) (D t) (by rw [← hS.D_smul hT, h4, h1])
      rw [← h4, (map_eq_one_iff α α.injective).mp h5, one_smul]
    · have h4 : γ • t = rev t' := hS.ext _ _ (by rw [hS.org_smul, h2])
        (by rw [hS.rev_smul, hS.org_smul, h3, hS.rev_rev])
      rcases hS.D_eq_or hT t' with h5 | h5
      · rw [← h4, hS.D_smul hT, h1] at h5
        exact absurd (by rw [h5, hS.rev_rev, ← h5]) (hinv (α γ) (D t'))
      · rw [hlen, hlen, hlen] at h5; linarith
  have key : weight w n (h x) (h y) = weight w n x y := by
    by_contra hbad
    obtain ⟨z, z', hzz', h1, h2, h3, h4⟩ := hd.exists_change (x := x) (y := y)
      (P := fun z ↦ weight w n (h x) (h z) = weight w n x z) (by simp [hT.self]) hbad
    have h5 := hT.tight z z' hzz'
    have h6 := hT.additive x z z' (hd.trans_right h1 h2).1
    rw [one_mul] at h5
    have hlt : weight w n (h x) (h z') < weight w n (h x) (h z) + weight w n (h z) (h z') := by
      refine (hT.triangle _ _ _).lt_of_ne fun h7 ↦ h4 ?_
      rw [h7, h3, h5, h6]
    have hz' : weight w n z z' ≠ 0 := fun h0 ↦ by
      rw [h0] at h5
      have := hT.triangle (h x) (h z') (h z)
      have := hT.symm (h z) (h z')
      linarith
    have hxz : weight w n z x ≠ 0 := fun h0 ↦ by
      rw [hT.symm x z, h0] at h3
      have := hT.congr_left h3 (h z')
      linarith
    obtain ⟨t', rfl, rfl⟩ := hS.exists_dir z z' hzz' hz'
    obtain ⟨t, h7, h8⟩ := hS.exists_first hT hxz
    have h9 := hS.first_map hT h8 h7 (by rw [hT.symm, h3, hT.symm, one_mul])
    have h10 := hS.first t'
    obtain rfl := hDinj t t' (hS.first_eq_of_lt hT h9.2 h9.1 h10.2 h10.1 hlt)
    have h11 := h8.2
    have h12 := (hd.trans_right h1 h2).1
    have := hd.comm x (org t); have := hd.comm x (org (rev t))
    unfold Btw at h11 h12; omega
  simp only [weight, hc, ← Finset.mul_sum] at key
  exact_mod_cast mul_left_cancel₀ hc0.ne' key

/-- If no power of the map folds an edge, then images of edges are good. -/
lemma IsRep.topGood (hR : IsRep α d n N h) (hw : ∀ i, 0 < w i)
    (hN : ∀ j, ∑ i, w i * N i j = L * w j)
    (hpow : ∀ m x y, d x y = 1 → weight w n (h^[m] x) (h^[m] y) = L ^ m * weight w n x y)
    (hL : 0 ≤ L) {u v : V} (huv : d u v = 1) :
    TopGood d (fun x y ↦ ∑ i, n i x y) h (h u) (h v) := by
  intro m x y hx hy
  have hT := hR.isTight hw hN
  have h1 := hpow (m + 1) u v huv
  have h2 := hT.tight u v huv
  rw [Function.iterate_succ_apply, Function.iterate_succ_apply, pow_succ, mul_assoc, ← h2,
    ← hT.additive _ _ _ hx, ← hT.additive _ _ _ hy] at h1
  have h3 := hT.iterate_le hL m (h u) x
  have h4 := hT.iterate_le hL m x y
  have h5 := hT.iterate_le hL m y (h v)
  have h6 : ∑ i, w i * ((n i (h^[m] (h u)) (h^[m] x) + n i (h^[m] x) (h^[m] y) +
      n i (h^[m] y) (h^[m] (h v)) : ℕ) - n i (h^[m] (h u)) (h^[m] (h v)) : ℝ) ≤ 0 := by
    have h7 : ∑ i, w i * ((n i (h^[m] (h u)) (h^[m] x) + n i (h^[m] x) (h^[m] y) +
        n i (h^[m] y) (h^[m] (h v)) : ℕ) - n i (h^[m] (h u)) (h^[m] (h v)) : ℝ) =
        weight w n (h^[m] (h u)) (h^[m] x) + weight w n (h^[m] x) (h^[m] y) +
          weight w n (h^[m] y) (h^[m] (h v)) - weight w n (h^[m] (h u)) (h^[m] (h v)) := by
      unfold weight
      rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
      exact Finset.sum_congr rfl fun i _ ↦ by push_cast; ring
    rw [h7, h1]; linarith
  have h8 (i : ι) : n i (h^[m] (h u)) (h^[m] (h v)) ≤ n i (h^[m] (h u)) (h^[m] x) +
      n i (h^[m] x) (h^[m] y) + n i (h^[m] y) (h^[m] (h v)) := by
    have := (hR.count i).triangle hR.dist (h^[m] (h u)) (h^[m] x) (h^[m] (h v))
    have := (hR.count i).triangle hR.dist (h^[m] x) (h^[m] y) (h^[m] (h v))
    omega
  have h9 (i : ι) : 0 ≤ w i * ((n i (h^[m] (h u)) (h^[m] x) + n i (h^[m] x) (h^[m] y) +
      n i (h^[m] y) (h^[m] (h v)) : ℕ) - n i (h^[m] (h u)) (h^[m] (h v)) : ℝ) :=
    mul_nonneg (hw i).le (sub_nonneg.mpr (by exact_mod_cast h8 i))
  have h10 := (Finset.sum_eq_zero_iff_of_nonneg fun i _ ↦ h9 i).mp
    (h6.antisymm (Finset.sum_nonneg fun i _ ↦ h9 i))
  beta_reduce
  rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  have h11 := (mul_eq_zero.mp (h10 i (Finset.mem_univ i))).resolve_left (hw i).ne'
  exact_mod_cast sub_eq_zero.mp h11

lemma IsRep.exists_le_sum (hw : ∀ i, 0 < w i) (hL : 1 < L)
    (hpow : ∀ m x y, d x y = 1 → weight w n (h^[m] x) (h^[m] y) = L ^ m * weight w n x y)
    {u v : V} (huv : d u v = 1) (h0 : ∑ i, n i u v ≠ 0) (B : ℕ) :
    ∃ M, ∀ m, M ≤ m → B ≤ ∑ i, n i (h^[m] u) (h^[m] v) := by
  have h1 : 0 < weight w n u v :=
    (Finset.sum_nonneg fun i _ ↦ mul_nonneg (hw i).le (Nat.cast_nonneg _)).lt_of_ne fun h1 ↦
      h0 (Finset.sum_eq_zero fun i _ ↦ (weight_eq_zero hw).mp h1.symm i)
  let C := ∑ i, w i
  have hC (x y : V) : weight w n x y ≤ C * (∑ i, n i x y : ℕ) := by
    rw [Finset.sum_mul]
    refine Finset.sum_le_sum fun i _ ↦ mul_le_mul_of_nonneg_left ?_ (hw i).le
    exact_mod_cast Finset.single_le_sum (f := fun i ↦ n i x y) (fun _ _ ↦ Nat.zero_le _)
      (Finset.mem_univ i)
  have hC0 : 0 ≤ C := Finset.sum_nonneg fun i _ ↦ (hw i).le
  obtain ⟨M, hM⟩ := pow_unbounded_of_one_lt (C * B / weight w n u v) hL
  refine ⟨M, fun m hm ↦ ?_⟩
  by_contra! hlt
  have h2 := hC (h^[m] u) (h^[m] v)
  rw [hpow m u v huv] at h2
  rw [div_lt_iff₀ h1] at hM
  have h3 := mul_le_mul_of_nonneg_right (pow_le_pow_right₀ hL.le hm) h1.le
  have h4 : C * (∑ i, n i (h^[m] u) (h^[m] v) : ℕ) ≤ C * B :=
    mul_le_mul_of_nonneg_left (by exact_mod_cast hlt.le) hC0
  linarith

end

theorem topStratumExists : TopStratumExists := by
  classical
  intro k hk α hα
  have hk2 := hα.two_le hk
  obtain ⟨L₁, m₁, h₁⟩ := exists_hasFactor (α := α) hk
  obtain ⟨L, m₀, h₀, hmin⟩ := exists_least_hasFactor hk2 h₁
  have hex : ∃ m, HasFactor α L m := ⟨m₀, h₀⟩
  obtain ⟨N, w, ⟨V, _, d, n, h, hV, hR⟩, hw⟩ := Nat.find_spec hex
  obtain ⟨hess, hirr⟩ := hR.irreducible hV hw fun m hm ↦
    Nat.find_min hex (by simpa using hm)
  have hN (j) : ∑ i, w i * N i j = L * w j := hR.sum_eq hV hw hmin (hess j)
  have hL := hR.one_le_factor hw.1 hV hN
  have hT := hR.isTight hw.1 hN
  obtain ⟨A, _, org, rev, D, hS⟩ := hT.exists_isDirs (by linarith)
  refine ⟨V, _, d, fun x y ↦ ∑ i, n i x y, h, hV, hR.dist, hR.action, hR.isEdgeCount_sum, hR.smul,
    fun x y hxy h0 ↦ ?_, fun v ↦ ?_, ?_⟩
  · simp only [Finset.sum_eq_zero_iff, Finset.mem_univ, true_imp_iff] at h0 ⊢
    exact hR.zero x y hxy h0
  · obtain ⟨γ, i, hi⟩ := hR.moves v
    exact ⟨γ, fun h0 ↦ hi (Finset.sum_eq_zero_iff.mp h0 i (Finset.mem_univ i))⟩
  · rcases hL.eq_or_lt with rfl | hL
    · exact .inl fun x y ↦ hR.sum_map_eq hw.1 hN hirr hS (hS.smul_ne_rev hT) x y
    · have hpow := (hS.exists_turn hT (by linarith)).resolve_right fun ⟨g, t, t', j, ht, htt⟩ ↦
        hR.no_turn hw.1 hV hS hT hL hess hmin ht htt
      exact .inr ⟨fun u v huv ↦ hR.topGood hw.1 hN hpow (by linarith) huv,
        fun u v huv h0 B ↦ IsRep.exists_le_sum hw.1 hL hpow huv h0 B⟩

/-- Brinkmann: an atoroidal automorphism of a free group expands word length. -/
theorem _root_.Gersten.brinkmannExpansion : BrinkmannExpansion :=
  brinkmannExpansion_of_topStratum topStratumExists

end Gersten.Brinkmann
