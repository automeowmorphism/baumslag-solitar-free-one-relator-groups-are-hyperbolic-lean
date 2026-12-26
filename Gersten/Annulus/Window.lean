module

public import Gersten.Annulus.Transition
public import Gersten.External
import Mathlib.Order.Filter.Ultrafilter.Basic
import Mathlib.Analysis.SpecificLimits.Basic
import Gersten.Pre.Quasiconvex

/-!
# A finite window of currents

If the HNN extension is not hyperbolic, then flaring fails, and there are annuli of any length whose
central row grows while the end rows stay at most twice as long. This file takes the limit of the
rows of such annuli, normalized by the length of the central row. It proves
`ann:finite-current-window`. The annuli of `ann:counterannuli` are found inside the proof and have
no separate statement. The currents of words are carried by finite segments, so we do not need
`ann:capping`.
-/

public section

open MeasureTheory Filter Topology
open scoped ENNReal NNReal Pointwise

namespace Gersten

variable {ι : Type*} [Finite ι] [DecidableEq ι]

private lemma mass_normalized (x : FreeGroup ι) (L : ℕ) :
    ((Current.ofWord x).smul (L : ℝ≥0)⁻¹).mass = ((2 * (len 1 x + 1) / L : ℝ≥0) : ℝ≥0∞) := by
  rw [Current.mass_smul, Current.mass_ofWord, div_eq_inv_mul, ENNReal.coe_mul]
  push_cast
  rfl

/-- The normalized currents of longer and longer words converge to a current carried by lines. -/
private lemma exists_tendsTo_ofWord {u : Ultrafilter ℕ} {x : ℕ → FreeGroup ι} {L : ℕ → ℕ}
    (hL : Tendsto L u atTop) {C : ℕ} (hx : ∀ᶠ n in u, len 1 (x n) ≤ C * L n) :
    ∃ ν : Current ι, Current.TendsTo (fun n ↦ (Current.ofWord (x n)).smul (L n : ℝ≥0)⁻¹) u ν ∧
      ν.IsLine := by
  obtain ⟨ν, hν⟩ := Current.exists_tendsTo u
    (fun n ↦ (Current.ofWord (x n)).smul (L n : ℝ≥0)⁻¹) (C := 2 * (C + 1)) (by
      filter_upwards [hx, hL.eventually_ge_atTop 1] with n h1 h2
      rw [mass_normalized, ENNReal.coe_le_coe, div_le_iff₀ (by exact_mod_cast h2), mul_assoc]
      gcongr
      have : len 1 (x n) + 1 ≤ (C + 1) * L n := by nlinarith
      exact_mod_cast this)
  refine ⟨ν, hν, ν.isLine_iff.mpr ?_⟩
  have hK : IsClopen {p : Flow ι × Flow ι | p.1 1 = none} :=
    (Flow.isClopen_setOf_apply 1 {none}).preimage continuous_fst
  refine tendsto_nhds_unique (hν 1 _ hK fun p hp ↦ .inl hp) ?_
  have h (n : ℕ) : ((Current.ofWord (x n)).smul (L n : ℝ≥0)⁻¹).toMeasure {p | p.1 1 = none} =
      (((L n : ℝ≥0)⁻¹ * 2 : ℝ≥0) : ℝ≥0∞) := by
    rw [Current.smul, smul_apply, Current.ofWord_apply_start, ENNReal.smul_def,
      smul_eq_mul, ENNReal.coe_mul]
    rfl
  simp only [h]
  rw [← ENNReal.coe_zero, ENNReal.tendsto_coe]
  simpa using ((tendsto_inv_atTop_zero.comp tendsto_natCast_atTop_atTop).comp hL).mul_const
    (2 : ℝ≥0)

/-- A value taken in a finite set is constant along an ultrafilter. -/
lemma exists_eventually_eq {α β : Type*} (u : Ultrafilter α) (f : α → β) (Q : Set β)
    (hQ : Q.Finite) (hf : ∀ᶠ n in u, f n ∈ Q) : ∃ q ∈ Q, ∀ᶠ n in u, f n = q := by
  have : (⋃ q ∈ Q, {n | f n = q}) ∈ u := by
    filter_upwards [hf] with n hn
    simpa using hn
  exact (Ultrafilter.finite_biUnion_mem_iff hQ).mp this

variable {H : Type*} [Group H] {A B : Subgroup H} {φ : A ≃* B} {e : FreeGroup ι ≃* A}
  {ε δ : Bool} {a : H}

/-- Matched elements have comparable lengths. -/
private lemma IsMatching.exists_len_le {k : ℕ} {θ₀ θ₁ : FreeGroup (Fin k) →* FreeGroup ι}
    (hθ : IsMatching φ e ε δ a θ₀ θ₁) : ∃ C : ℕ, ∀ x,
      len 1 x ≤ C * len 1 (θ₀ x) ∧ len 1 (θ₀ x) ≤ C * len 1 (θ₁ x) ∧
        len 1 (θ₁ x) ≤ C * len 1 (θ₀ x) := by
  obtain ⟨A₀, hA₀⟩ := exists_len_le_mul_len_map hθ.injective_left
  obtain ⟨A₁, hA₁⟩ := exists_len_le_mul_len_map hθ.injective_right
  obtain ⟨R₀, hR₀⟩ := exists_len_map_le θ₀
  obtain ⟨R₁, hR₁⟩ := exists_len_map_le θ₁
  refine ⟨A₀ + R₀ * A₁ + R₁ * A₀, fun x ↦ ?_⟩
  have h0 := hA₀ 1 x
  have h1 := hA₁ 1 x
  have h2 := hR₀ 1 x
  have h3 := hR₁ 1 x
  rw [map_one] at h0 h1 h2 h3
  refine ⟨h0.trans (by gcongr; omega), (h2.trans (Nat.mul_le_mul_left R₀ h1)).trans ?_,
    (h3.trans (Nat.mul_le_mul_left R₁ h0)).trans ?_⟩
  · rw [← mul_assoc]; gcongr; omega
  · rw [← mul_assoc]; gcongr; omega

/-- `ann:finite-current-window`. The mass is twice the norm in the paper. -/
theorem exists_window (hflare : AnnularFlaring) {H : Type} [Group H] {A B : Subgroup H}
    {φ : A ≃* B} {ι : Type} [Finite ι] [DecidableEq ι] (e : FreeGroup ι ≃* A)
    (hH : IsHyperbolic H) (hA : A.IsWordQuasiconvex) (hB : B.IsWordQuasiconvex)
    (hG : ¬IsHyperbolic (HNNExtension H A B φ)) {m : ℕ} (hm : 1 ≤ m) :
    ∃ (μ : ℤ → Current ι) (ε : ℤ → Bool) (a : ℤ → H),
      (μ 0).mass = 2 ∧ (μ (-m)).mass ≤ 4 ∧ (μ m).mass ≤ 4 ∧ ∀ s ∈ Set.Ico (-m : ℤ) m,
        IsEssential φ e (ε s) (ε (s + 1)) (a s) ∧
        IsTransition φ e (ε s) (ε (s + 1)) (a s) (μ s) (μ (s + 1)) ∧
        (edge φ e (ε s)).range ⊓ MulAut.conj (a s) • (edge φ e (!ε (s + 1))).range ≠ ⊥ := by
  classical
  -- annuli that violate flaring, with bridges in a finite set `Q`
  obtain ⟨Q, hQ⟩ : ∃ Q : Finset H, ∀ h : ℕ, ∃ ε a c, IsAnnulus φ e m ε a c ∧
      (∀ s ∈ Set.Ico (-m : ℤ) m, a s ∈ Q) ∧ h ≤ len 1 (c 0) ∧
      len 1 (c (-m)) < 2 * len 1 (c 0) ∧ len 1 (c m) < 2 * len 1 (c 0) := by
    by_contra! hc
    refine hG (hflare H A B φ ι e hH hA hB ⟨2, one_lt_two, m, hm, fun Q ↦ ?_⟩)
    obtain ⟨h, hh⟩ := hc Q
    refine ⟨h, fun ε a c h1 h2 h3 ↦ ?_⟩
    rw [le_max_iff]
    by_contra! hlt
    exact absurd (hh ε a c h1 h2 h3 (by exact_mod_cast hlt.1)) (not_le.mpr (by exact_mod_cast hlt.2))
  choose ε' a' c han hbr hlen hneg hpos using hQ
  -- fix the signs and the bridges along an ultrafilter
  let u : Ultrafilter ℕ := hyperfilter ℕ
  have hL : Tendsto (fun n ↦ len 1 (c n 0)) u atTop :=
    (tendsto_atTop_mono hlen tendsto_id).mono_left
      (Nat.hyperfilter_le_atTop)
  have hsign s : ∃ q, ∀ᶠ n in u, ε' n s = q :=
    (exists_eventually_eq u (ε' · s) Set.univ Set.finite_univ (by simp)).imp fun _ h ↦ h.2
  choose ε hε using hsign
  have ha s : ∃ q, s ∈ Set.Ico (-m : ℤ) m → ∀ᶠ n in u, a' n s = q := by
    by_cases hs : s ∈ Set.Ico (-m : ℤ) m
    · obtain ⟨q, -, hq⟩ := exists_eventually_eq u (a' · s) Q Q.finite_toSet
        (.of_forall fun n ↦ hbr n s hs)
      exact ⟨q, fun _ ↦ hq⟩
    · exact ⟨1, fun h ↦ (hs h).elim⟩
  choose a ha using ha
  have hrow s (hs : s ∈ Set.Ico (-m : ℤ) m) : ∀ᶠ n in u,
      edge φ e (ε s) (c n s) = a s * edge φ e (!ε (s + 1)) (c n (s + 1)) * (a s)⁻¹ := by
    filter_upwards [hε s, hε (s + 1), ha s hs] with n h1 h2 h3
    rw [← h1, ← h2, ← h3]
    exact (han n).row s hs
  have hθ s (hs : s ∈ Set.Ico (-m : ℤ) m) : ∃ (k : ℕ) (θ₀ θ₁ : FreeGroup (Fin k) →* FreeGroup ι),
      IsMatching φ e (ε s) (ε (s + 1)) (a s) θ₀ θ₁ := by
    refine exists_isMatching (fg_inf_conj hH ?_ ?_ _)
    · cases ε s
      · rwa [range_edge_false]
      · rwa [range_edge_true]
    · cases !ε (s + 1)
      · rwa [range_edge_false]
      · rwa [range_edge_true]
  -- the lengths of all rows are comparable with the length of the central row
  have hbound : ∀ s ∈ Set.Icc (-m : ℤ) m, ∃ C : ℕ, ∀ᶠ n in u, len 1 (c n s) ≤ C * len 1 (c n 0) := by
    have hstep s (hs : s ∈ Set.Ico (-m : ℤ) m) : ∃ C : ℕ, ∀ᶠ n in u,
        len 1 (c n s) ≤ C * len 1 (c n (s + 1)) ∧ len 1 (c n (s + 1)) ≤ C * len 1 (c n s) := by
      obtain ⟨k, θ₀, θ₁, hθ⟩ := hθ s hs
      obtain ⟨C, hC⟩ := hθ.exists_len_le
      refine ⟨C, (hrow s hs).mono fun n hn ↦ ?_⟩
      obtain ⟨x, hx₀, hx₁⟩ := hθ.exists_eq hn
      rw [← hx₀, ← hx₁]
      exact (hC x).2
    have key (k : ℕ) (hk : k ≤ m) : (∃ C : ℕ, ∀ᶠ n in u, len 1 (c n k) ≤ C * len 1 (c n 0)) ∧
        ∃ C : ℕ, ∀ᶠ n in u, len 1 (c n (-k)) ≤ C * len 1 (c n 0) := by
      induction k with
      | zero => exact ⟨⟨1, by simp⟩, ⟨1, by simp⟩⟩
      | succ k ih =>
        obtain ⟨⟨C, hC⟩, C', hC'⟩ := ih (by omega)
        obtain ⟨E, hE⟩ := hstep k ⟨by omega, by omega⟩
        obtain ⟨E', hE'⟩ := hstep (-(k + 1 : ℕ)) ⟨by omega, by omega⟩
        rw [show -((k + 1 : ℕ) : ℤ) + 1 = -k by push_cast; ring] at hE'
        refine ⟨⟨E * C, ?_⟩, E' * C', ?_⟩
        · filter_upwards [hC, hE] with n h1 h2
          rw [mul_assoc]
          exact h2.2.trans (Nat.mul_le_mul_left E h1)
        · filter_upwards [hC', hE'] with n h1 h2
          rw [mul_assoc]
          exact h2.1.trans (Nat.mul_le_mul_left E' h1)
    intro s hs
    rcases Int.eq_nat_or_neg s with ⟨k, rfl | rfl⟩
    · exact (key k (by have := hs.2; omega)).1
    · exact (key k (by have := hs.1; omega)).2
  have hμ s : ∃ μ : Current ι, s ∈ Set.Icc (-m : ℤ) m →
      Current.TendsTo (fun n ↦ (Current.ofWord (c n s)).smul (len 1 (c n 0) : ℝ≥0)⁻¹) u μ ∧
        μ.IsLine := by
    by_cases hs : s ∈ Set.Icc (-m : ℤ) m
    · obtain ⟨C, hC⟩ := hbound s hs
      exact (exists_tendsTo_ofWord hL hC).imp fun _ h _ ↦ h
    · exact ⟨.ofWord 1, fun h ↦ (hs h).elim⟩
  choose μ hμ using hμ
  have hmass s (hs : s ∈ Set.Icc (-m : ℤ) m) : Tendsto
      (fun n ↦ ((2 * (len 1 (c n s) + 1) / len 1 (c n 0) : ℝ≥0) : ℝ≥0∞)) u (𝓝 (μ s).mass) := by
    simpa only [mass_normalized] using (hμ s hs).1.mass
  have hend s (hs : s ∈ Set.Icc (-m : ℤ) m) (h : ∀ n, len 1 (c n s) < 2 * len 1 (c n 0)) :
      (μ s).mass ≤ 4 := by
    refine le_of_tendsto (hmass s hs) ?_
    filter_upwards [hL.eventually_ge_atTop 1] with n hn
    rw [← ENNReal.coe_ofNat, ENNReal.coe_le_coe, div_le_iff₀ (by exact_mod_cast hn)]
    have : 2 * (len 1 (c n s) + 1) ≤ 4 * len 1 (c n 0) := by have := h n; omega
    exact_mod_cast this
  refine ⟨μ, ε, a, ?_, ?_, ?_, fun s hs ↦ ⟨fun hne ↦ ?_, ?_, fun hbot ↦ ?_⟩⟩
  · refine tendsto_nhds_unique (hmass 0 ⟨by omega, by omega⟩) ?_
    rw [← ENNReal.coe_ofNat, ENNReal.tendsto_coe]
    have h : Tendsto (fun n ↦ (2 : ℝ≥0) + 2 * (len 1 (c n 0) : ℝ≥0)⁻¹) u (𝓝 (2 + 2 * 0)) :=
      (((tendsto_inv_atTop_zero.comp tendsto_natCast_atTop_atTop).comp hL).const_mul 2).const_add 2
    rw [mul_zero, add_zero] at h
    refine h.congr' ?_
    filter_upwards [hL.eventually_ge_atTop 1] with n hn
    have : (len 1 (c n 0) : ℝ≥0) ≠ 0 := by exact_mod_cast (by omega : len 1 (c n 0) ≠ 0)
    field_simp
  · exact hend _ ⟨by omega, by omega⟩ hneg
  · exact hend _ ⟨by omega, by omega⟩ hpos
  · obtain ⟨n, h1, h2, h3⟩ := ((hε s).and ((hε (s + 1)).and (ha s hs))).exists
    have := (han n).essential s hs
    rw [h1, h2, h3] at this
    exact this hne
  · obtain ⟨k, θ₀, θ₁, hθ⟩ := hθ s hs
    obtain ⟨C, hC⟩ := hθ.exists_len_le
    obtain ⟨C', hC'⟩ := hbound s (Set.Ico_subset_Icc_self hs)
    have hx n : ∃ x, edge φ e (ε s) (c n s) = a s * edge φ e (!ε (s + 1)) (c n (s + 1)) * (a s)⁻¹ →
        θ₀ x = c n s ∧ θ₁ x = c n (s + 1) := by
      by_cases h : edge φ e (ε s) (c n s) = a s * edge φ e (!ε (s + 1)) (c n (s + 1)) * (a s)⁻¹
      · exact (hθ.exists_eq h).imp fun _ h _ ↦ h
      · exact ⟨1, fun h' ↦ (h h').elim⟩
    choose x hx using hx
    replace hx : ∀ᶠ n in u, θ₀ (x n) = c n s ∧ θ₁ (x n) = c n (s + 1) :=
      (hrow s hs).mono fun n ↦ hx n
    obtain ⟨ν, hν, hνl⟩ := exists_tendsTo_ofWord (C := C * C') hL (x := x) (by
      filter_upwards [hx, hC'] with n h1 h2
      calc _ ≤ C * len 1 (θ₀ (x n)) := (hC _).1
        _ ≤ C * (C' * len 1 (c n 0)) := by rw [h1.1]; gcongr
        _ = _ := by ring)
    refine ⟨k, θ₀, θ₁, hθ, ν, hνl, ?_, ?_⟩
    · refine ((hν.map hθ.injective_left).congr (hx.mono fun n hn ↦ ?_)).unique
        (hμ s (Set.Ico_subset_Icc_self hs)).1
      rw [Current.map_smul', Current.map_ofWord, hn.1]
    · refine ((hν.map hθ.injective_right).congr (hx.mono fun n hn ↦ ?_)).unique
        (hμ (s + 1) ⟨by have := hs.1; omega, by have := hs.2; omega⟩).1
      rw [Current.map_smul', Current.map_ofWord, hn.2]
  · obtain ⟨n, h1, h2⟩ := ((hrow s hs).and (hε s)).exists
    have hmem : edge φ e (ε s) (c n s) ∈
        (edge φ e (ε s)).range ⊓ MulAut.conj (a s) • (edge φ e (!ε (s + 1))).range :=
      ⟨⟨_, rfl⟩, _, ⟨_, rfl⟩, h1.symm⟩
    rw [hbot, Subgroup.mem_bot] at hmem
    exact (han n).ne_one s (Set.Ico_subset_Icc_self hs)
      ((map_eq_one_iff _ (edge_injective φ e _)).mp hmem)

end Gersten
