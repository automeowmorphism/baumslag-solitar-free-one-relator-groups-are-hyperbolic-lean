module

public import Gersten.Annulus.Transition
public import Gersten.External
import Gersten.Annulus.Window
import Gersten.Pre.Quasiconvex

/-!
# The bilateral trajectory of currents

This file proves the parts of `ann:finite-types` and `ann:trajectory` that we use. If the HNN
extension is not hyperbolic, then there is a two-sided sequence of nonzero currents of bounded mass,
and consecutive currents are related by transitions of finitely many types.
-/

public section

open MeasureTheory Filter Topology
open scoped ENNReal NNReal Pointwise

namespace Gersten

variable {H : Type*} [Group H] {A B : Subgroup H} {ι : Type*} [Finite ι] [DecidableEq ι]

/-- A two-sided sequence of nonzero currents with bounded mass. Consecutive currents are related by
an essential transition whose bridge `d s` lies in the finite set `D`, and the bridge is `1` unless
the edge groups meet in a cyclic group. -/
structure IsTrajectory (φ : A ≃* B) (e : FreeGroup ι ≃* A) (D : Finset H) (C : ℝ≥0)
    (μ : ℤ → Current ι) (ε : ℤ → Bool) (d : ℤ → H) : Prop where
  mass_ne_zero s : (μ s).mass ≠ 0
  mass_le s : (μ s).mass ≤ C
  mem s : d s ∈ D
  essential s : IsEssential φ e (ε s) (ε (s + 1)) (d s)
  eq_one_or_isCyclic s : d s = 1 ∨
    IsCyclic ↥((edge φ e (ε s)).range ⊓ MulAut.conj (d s) • (edge φ e (!ε (s + 1))).range)
  transition s : IsTransition φ e (ε s) (ε (s + 1)) (d s) (μ s) (μ (s + 1))

omit [Finite ι] [DecidableEq ι] in
/-- Part of `ann:finite-types`. Up to the double coset, only finitely many bridges are needed. -/
private lemma exists_types {φ : A ≃* B} (e : FreeGroup ι ≃* A) (h : IsRestricted A B φ) :
    ∃ D : Finset H, ∀ ε δ a, IsEssential φ e ε δ a →
      (edge φ e ε).range ⊓ MulAut.conj a • (edge φ e (!δ)).range ≠ ⊥ →
        ∃ d ∈ D, IsEssential φ e ε δ d ∧
          (d = 1 ∨ IsCyclic ↥((edge φ e ε).range ⊓ MulAut.conj d • (edge φ e (!δ)).range)) ∧
            ∃ p q, a = edge φ e ε p * d * edge φ e (!δ) q := by
  classical
  have hrange x : (edge φ e x).range ∈ ({A, B} : Set (Subgroup H)) := by
    cases x
    · exact .inr (range_edge_false φ e)
    · exact .inl (range_edge_true φ e)
  have hqc x : (edge φ e x).range.IsWordQuasiconvex := by
    rcases hrange x with h' | h' <;> rw [h']
    · exact h.quasiconvex_left
    · exact h.quasiconvex_right
  choose D hD using fun x y ↦ exists_finset_doubleCoset h.hyperbolic (hqc x) (hqc y)
  refine ⟨insert 1 (Finset.univ.biUnion fun x : Bool × Bool ↦ D x.1 x.2), fun ε δ a ha hne ↦ ?_⟩
  rcases h.isCyclic_or_mem _ (hrange ε) _ (hrange (!δ)) a with hcyc | hmem
  · obtain ⟨⟨c, hc⟩, hc1⟩ := Subgroup.ne_bot_iff_exists_ne_one.mp hne
    replace hc1 : c ≠ 1 := fun h' ↦ hc1 (Subtype.ext h')
    obtain ⟨-, ⟨p, rfl⟩, d, hd, -, ⟨q, rfl⟩, rfl⟩ :=
      hD ε (!δ) a ⟨c, hc, fun hfin ↦ hc1 (h.torsionFree _ hfin)⟩
    refine ⟨d, Finset.mem_insert_of_mem (Finset.mem_biUnion.mpr ⟨(ε, !δ), by simp, hd⟩),
      fun hεδ hdM ↦ ha hεδ ?_, .inr ?_, p, q, rfl⟩
    · obtain rfl : ε = !δ := by revert hεδ; cases ε <;> cases δ <;> simp
      exact mul_mem (mul_mem ⟨p, rfl⟩ hdM) ⟨q, rfl⟩
    · set M := (edge φ e ε).range
      set N := (edge φ e (!δ)).range
      have hM : MulAut.conj (edge φ e ε p) • M = M := Subgroup.conj_smul_eq_self_of_mem ⟨p, rfl⟩
      have hN : MulAut.conj (edge φ e (!δ) q) • N = N :=
        Subgroup.conj_smul_eq_self_of_mem ⟨q, rfl⟩
      have heq : M ⊓ MulAut.conj (edge φ e ε p * d * edge φ e (!δ) q) • N =
          MulAut.conj (edge φ e ε p) • (M ⊓ MulAut.conj d • N) := by
        rw [Subgroup.smul_inf, hM, map_mul, map_mul, mul_smul, mul_smul, hN]
      rw [heq] at hcyc
      let k := Subgroup.equivSMul (MulAut.conj (edge φ e ε p)) (M ⊓ MulAut.conj d • N)
      exact isCyclic_of_surjective k.symm k.symm.surjective
  · obtain ⟨-, ⟨p, rfl⟩, -, ⟨q, rfl⟩, rfl⟩ := hmem
    refine ⟨1, Finset.mem_insert_self _ _, fun hεδ _ ↦ ha hεδ ?_, .inl rfl, p, q, by simp⟩
    obtain rfl : ε = !δ := by revert hεδ; cases ε <;> cases δ <;> simp
    exact mul_mem ⟨p, rfl⟩ ⟨q, rfl⟩

/-- The conditions of a trajectory at one place `s`. -/
private structure IsStep (φ : A ≃* B) (e : FreeGroup ι ≃* A) (D : Finset H) (C : ℝ≥0)
    (μ : ℤ → Current ι) (ε : ℤ → Bool) (d : ℤ → H) (s : ℤ) : Prop where
  mass_le : (μ s).mass ≤ C
  mem : d s ∈ D
  essential : IsEssential φ e (ε s) (ε (s + 1)) (d s)
  eq_one_or_isCyclic : d s = 1 ∨
    IsCyclic ↥((edge φ e (ε s)).range ⊓ MulAut.conj (d s) • (edge φ e (!ε (s + 1))).range)
  transition : IsTransition φ e (ε s) (ε (s + 1)) (d s) (μ s) (μ (s + 1))

/-- One norm comparison for all transitions with bridges in a finite set. -/
private lemma exists_mass_le_of_mem (φ : A ≃* B) (e : FreeGroup ι ≃* A) (D : Finset H) :
    ∃ C : ℝ≥0, 1 ≤ C ∧ ∀ ε δ, ∀ d ∈ D, ∀ μ μ', IsTransition φ e ε δ d μ μ' →
      μ'.mass ≤ C * μ.mass ∧ μ.mass ≤ C * μ'.mass := by
  classical
  choose C hC using exists_mass_le φ e
  refine ⟨1 + ∑ x : Bool × Bool, ∑ d ∈ D, C x.1 x.2 d, le_self_add, fun ε δ d hd μ μ' h ↦ ?_⟩
  have hle : C ε δ d ≤ 1 + ∑ x : Bool × Bool, ∑ d ∈ D, C x.1 x.2 d :=
    (Finset.single_le_sum (f := fun d ↦ C ε δ d) (fun _ _ ↦ zero_le) hd).trans
      ((Finset.single_le_sum (f := fun x : Bool × Bool ↦ ∑ d ∈ D, C x.1 x.2 d)
        (fun _ _ ↦ zero_le) (Finset.mem_univ (ε, δ))).trans le_add_self)
  constructor
  · exact (hC ε δ d μ μ' h).1.trans (by gcongr)
  · exact (hC ε δ d μ μ' h).2.trans (by gcongr)

/-- Longer and longer finite trajectories have a limit. -/
private lemma exists_limit {φ : A ≃* B} {e : FreeGroup ι ≃* A} {D : Finset H} {C : ℝ≥0}
    {u : Ultrafilter ℕ} {μ : ℕ → ℤ → Current ι} {ε : ℕ → ℤ → Bool} {d : ℕ → ℤ → H}
    (h : ∀ s, ∀ᶠ n in u, IsStep φ e D C (μ n) (ε n) (d n) s) (h0 : ∀ᶠ n in u, 1 ≤ (μ n 0).mass) :
    ∃ μ ε d, IsTrajectory φ e D C μ ε d := by
  choose μ' hμ' using fun s ↦ Current.exists_tendsTo u (μ · s) ((h s).mono fun _ h ↦ h.mass_le)
  have hε s : ∃ q, ∀ᶠ n in u, ε n s = q :=
    (exists_eventually_eq u (ε · s) Set.univ Set.finite_univ (by simp)).imp fun _ h ↦ h.2
  have hd s : ∃ q ∈ D, ∀ᶠ n in u, d n s = q :=
    exists_eventually_eq u (d · s) D D.finite_toSet ((h s).mono fun _ h ↦ h.mem)
  choose ε' hε' using hε
  choose d' hdD hd' using hd
  have hstep s : IsEssential φ e (ε' s) (ε' (s + 1)) (d' s) ∧ (d' s = 1 ∨ IsCyclic
      ↥((edge φ e (ε' s)).range ⊓ MulAut.conj (d' s) • (edge φ e (!ε' (s + 1))).range)) ∧
        ∀ᶠ n in u, IsTransition φ e (ε' s) (ε' (s + 1)) (d' s) (μ n s) (μ n (s + 1)) := by
    have key : ∀ᶠ n in u, IsEssential φ e (ε' s) (ε' (s + 1)) (d' s) ∧ (d' s = 1 ∨ IsCyclic
        ↥((edge φ e (ε' s)).range ⊓ MulAut.conj (d' s) • (edge φ e (!ε' (s + 1))).range)) ∧
          IsTransition φ e (ε' s) (ε' (s + 1)) (d' s) (μ n s) (μ n (s + 1)) := by
      filter_upwards [h s, hε' s, hε' (s + 1), hd' s] with n h1 h2 h3 h4
      rw [← h2, ← h3, ← h4]
      exact ⟨h1.essential, h1.eq_one_or_isCyclic, h1.transition⟩
    obtain ⟨n, hn⟩ := key.exists
    exact ⟨hn.1, hn.2.1, key.mono fun _ h ↦ h.2.2⟩
  have htrans s : IsTransition φ e (ε' s) (ε' (s + 1)) (d' s) (μ' s) (μ' (s + 1)) :=
    .of_tendsTo (hstep s).2.2 (hμ' s) (hμ' (s + 1))
      ((hμ' s).isLine ((h s).mono fun _ h ↦ h.transition.isLine.1))
  obtain ⟨E, -, hE⟩ := exists_mass_le_of_mem φ e D
  have hiff s : (μ' s).mass = 0 ↔ (μ' (s + 1)).mass = 0 := by
    have := hE _ _ _ (hdD s) _ _ (htrans s)
    constructor
    · intro h0
      simpa [h0] using this.1
    · intro h0
      simpa [h0] using this.2
  have h0' : (μ' 0).mass ≠ 0 :=
    (zero_lt_one.trans_le (ge_of_tendsto (hμ' 0).mass h0)).ne'
  refine ⟨μ', ε', d', fun s ↦ ?_, fun s ↦ ?_, hdD, fun s ↦ (hstep s).1, fun s ↦ (hstep s).2.1,
    htrans⟩
  · induction s using Int.induction_on with
    | zero => exact h0'
    | succ s ih => rwa [Ne, ← hiff]
    | pred s ih => rwa [Ne, hiff, sub_add_cancel]
  · exact le_of_tendsto (hμ' s).mass ((h s).mono fun _ h ↦ h.mass_le)

/-- Part of `ann:trajectory`. The normalization of the first current, the uniform bounds for one
transition and the exponential lower bound are not stated. -/
theorem exists_isTrajectory (hflare : AnnularFlaring) {H : Type} [Group H] {A B : Subgroup H}
    {φ : A ≃* B} {ι : Type} [Finite ι] [DecidableEq ι] (e : FreeGroup ι ≃* A)
    (h : IsRestricted A B φ) (hG : ¬IsHyperbolic (HNNExtension H A B φ)) :
    ∃ D C μ ε d, IsTrajectory φ e D C μ ε d := by
  obtain ⟨D, hD⟩ := exists_types e h
  obtain ⟨E, hE1, hE⟩ := exists_mass_le_of_mem φ e D
  -- finite trajectories with bridges in `D`
  have hw (n : ℕ) : ∃ (μ : ℤ → Current ι) (ε : ℤ → Bool) (d : ℤ → H),
      (μ 0).mass = 2 ∧ (μ (-(n + 1 : ℕ))).mass ≤ 4 ∧ (μ (n + 1 : ℕ)).mass ≤ 4 ∧
        ∀ s ∈ Set.Ico (-(n + 1 : ℕ) : ℤ) (n + 1 : ℕ), ∀ C : ℝ≥0, (μ s).mass ≤ C →
          IsStep φ e D C μ ε d s := by
    obtain ⟨μ, ε, a, h0, h1, h2, hs⟩ := exists_window hflare e h.hyperbolic h.quasiconvex_left
      h.quasiconvex_right hG (Nat.le_add_left 1 n)
    have hd s : ∃ d, s ∈ Set.Ico (-(n + 1 : ℕ) : ℤ) (n + 1 : ℕ) →
        d ∈ D ∧ IsEssential φ e (ε s) (ε (s + 1)) d ∧ (d = 1 ∨ IsCyclic
          ↥((edge φ e (ε s)).range ⊓ MulAut.conj d • (edge φ e (!ε (s + 1))).range)) ∧
            IsTransition φ e (ε s) (ε (s + 1)) d (μ s) (μ (s + 1)) := by
      by_cases h' : s ∈ Set.Ico (-(n + 1 : ℕ) : ℤ) (n + 1 : ℕ)
      · obtain ⟨h1, h2, h3⟩ := hs s h'
        obtain ⟨d, hd, hess, hcyc, p, q, ha⟩ := hD _ _ _ h1 h3
        rw [ha] at h2
        exact ⟨d, fun _ ↦ ⟨hd, hess, hcyc, h2.of_mul p q⟩⟩
      · exact ⟨1, fun h ↦ (h' h).elim⟩
    choose d hd using hd
    exact ⟨μ, ε, d, h0, h1, h2, fun s hs C hC ↦
      ⟨hC, (hd s hs).1, (hd s hs).2.1, (hd s hs).2.2.1, (hd s hs).2.2.2⟩⟩
  choose μ ε d h0 hneg hpos hstep using hw
  -- the row of largest mass
  have hj (n : ℕ) : ∃ j ∈ Set.Icc (-(n + 1 : ℕ) : ℤ) (n + 1 : ℕ),
      ∀ s ∈ Set.Icc (-(n + 1 : ℕ) : ℤ) (n + 1 : ℕ), (μ n s).mass ≤ (μ n j).mass :=
    Set.exists_max_image _ _ (Set.finite_Icc _ _) ⟨0, by simp; omega⟩
  choose j hjm hmax using hj
  let u : Ultrafilter ℕ := hyperfilter ℕ
  have hu (k : ℕ) : ∀ᶠ n in u, k ≤ n :=
    (eventually_ge_atTop k).filter_mono Nat.hyperfilter_le_atTop
  by_cases hbdd : ∃ K : ℝ≥0, ∀ᶠ n in u, (μ n (j n)).mass ≤ K
  · obtain ⟨K, hK⟩ := hbdd
    refine ⟨D, K, exists_limit (u := u) (μ := μ) (ε := ε) (d := d) (fun s ↦ ?_) ?_⟩
    · filter_upwards [hK, hu s.natAbs] with n h1 h2
      have hs : s ∈ Set.Ico (-(n + 1 : ℕ) : ℤ) (n + 1 : ℕ) := ⟨by omega, by omega⟩
      exact hstep n s hs K ((hmax n s (Set.Ico_subset_Icc_self hs)).trans h1)
    · exact .of_forall fun n ↦ by rw [h0]; exact one_le_two
  · -- recenter at the row of largest mass, which moves away from both ends
    push Not at hbdd
    replace hbdd (K : ℝ≥0) : ∀ᶠ n in u, (K : ℝ≥0∞) < (μ n (j n)).mass := by
      simpa using hbdd K
    have hchain n (k : ℕ) : ∀ s : ℤ, -(n + 1 : ℕ) ≤ s → s + k ≤ (n + 1 : ℕ) →
        (μ n s).mass ≤ E ^ k * (μ n (s + k)).mass ∧ (μ n (s + k)).mass ≤ E ^ k * (μ n s).mass := by
      induction k with
      | zero => simp
      | succ k ih =>
        intro s h1 h2
        push_cast at h2
        obtain ⟨h3, h4⟩ := ih s h1 (by omega)
        have hs : s + k ∈ Set.Ico (-(n + 1 : ℕ) : ℤ) (n + 1 : ℕ) := ⟨by omega, by push_cast; omega⟩
        have hst := hstep n _ hs (μ n (s + k)).mass.toNNReal
          (ENNReal.coe_toNNReal (μ n (s + k)).mass_lt_top.ne).ge
        have h5 := hE _ _ _ hst.mem _ _ hst.transition
        rw [Nat.cast_succ, ← add_assoc, pow_succ]
        constructor
        · calc _ ≤ _ := h3
            _ ≤ _ := by rw [mul_assoc]; gcongr; exact h5.2
        · calc _ ≤ _ := h5.1
            _ ≤ E * (E ^ k * (μ n s).mass) := by gcongr
            _ = _ := by ring
    have hfar (S : ℕ) : ∀ᶠ n in u, -(n + 1 : ℕ) + S < j n ∧ j n + S < (n + 1 : ℕ) := by
      filter_upwards [hbdd (E ^ S * 4)] with n hn
      have hpow {k : ℕ} (hk : k ≤ S) : ((E : ℝ≥0∞) ^ k * 4) ≤ E ^ S * 4 := by
        gcongr
        exact_mod_cast hE1
      push_cast at hn
      obtain ⟨hj1, hj2⟩ := hjm n
      constructor
      · by_contra! hlt
        obtain ⟨k, hk⟩ := Int.eq_ofNat_of_zero_le (sub_nonneg.mpr hj1)
        have h1 := (hchain n k (-(n + 1 : ℕ)) le_rfl (by omega)).2
        rw [show (-(n + 1 : ℕ) : ℤ) + k = j n by omega] at h1
        exact absurd hn (not_lt.mpr (h1.trans ((mul_le_mul_right (hneg n) _).trans
          (hpow (by omega)))))
      · by_contra! hlt
        obtain ⟨k, hk⟩ := Int.eq_ofNat_of_zero_le (sub_nonneg.mpr hj2)
        have h1 := (hchain n k (j n) hj1 (by omega)).1
        rw [show j n + k = (n + 1 : ℕ) by omega] at h1
        exact absurd hn (not_lt.mpr (h1.trans ((mul_le_mul_right (hpos n) _).trans
          (hpow (by omega)))))
    let r (n : ℕ) : ℝ≥0 := (μ n (j n)).mass.toNNReal⁻¹
    have hr n : (r n : ℝ≥0∞) * (μ n (j n)).mass = 1 := by
      have h1 : (2 : ℝ≥0∞) ≤ (μ n (j n)).mass := by
        rw [← h0 n]; exact hmax n 0 (by simp; omega)
      have h2 : (μ n (j n)).mass.toNNReal ≠ 0 := by
        rw [Ne, ENNReal.toNNReal_eq_zero_iff, not_or]
        exact ⟨(two_pos.trans_le h1).ne', (μ n (j n)).mass_lt_top.ne⟩
      conv_lhs => rw [← ENNReal.coe_toNNReal (μ n (j n)).mass_lt_top.ne]
      rw [← ENNReal.coe_mul, inv_mul_cancel₀ h2, ENNReal.coe_one]
    refine ⟨D, 1, exists_limit (u := u) (μ := fun n s ↦ (μ n (j n + s)).smul (r n))
      (ε := fun n s ↦ ε n (j n + s)) (d := fun n s ↦ d n (j n + s)) (fun s ↦ ?_)
        (.of_forall fun n ↦ ?_)⟩
    · filter_upwards [hfar (s.natAbs + 1)] with n hn
      have hs : j n + s ∈ Set.Ico (-(n + 1 : ℕ) : ℤ) (n + 1 : ℕ) := ⟨by omega, by omega⟩
      have hst := hstep n _ hs (μ n (j n + s)).mass.toNNReal
        (ENNReal.coe_toNNReal (μ n (j n + s)).mass_lt_top.ne).ge
      refine ⟨?_, hst.mem, ?_, ?_, ?_⟩
      · rw [Current.mass_smul, ENNReal.coe_one, ← hr n]
        gcongr
        exact hmax n _ (Set.Ico_subset_Icc_self hs)
      · simpa only [add_assoc] using hst.essential
      · rw [← add_assoc]
        exact hst.eq_one_or_isCyclic
      · simpa only [add_assoc] using hst.transition.smul (r n)
    · simp only [add_zero, Current.mass_smul, hr, le_refl]

end Gersten
