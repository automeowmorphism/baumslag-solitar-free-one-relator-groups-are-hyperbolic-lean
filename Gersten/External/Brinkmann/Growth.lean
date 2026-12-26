module

public import Gersten.External.Brinkmann.Dichotomy
import Mathlib.Algebra.Order.Archimedean.Basic
import Mathlib.Algebra.Order.Archimedean.Real.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-!
# Exponential growth

If long good segments contain pieces that grow under powers of `h` or of a coarse inverse of `h`,
then a power of `α` or its inverse moves the base point much further than a given element does.
-/

@[expose] public section

namespace Gersten.Brinkmann

variable {F V : Type*} [Group F] [MulAction F V] {d : V → V → ℕ} {Good : V → V → Prop}
  {α : MulAut F} {h h' : V → V} {L : ℕ}

section Cost

variable (hd : IsTreeDist d) (hG : IsGood d Good)

include hd hG

/-- The cost is almost additive along a segment. -/
lemma cost_add_le {a b c : V} (hb : Btw d a b c) :
    cost Good a b + cost Good b c ≤ cost Good a c + 1 := by
  obtain ⟨v, rfl, hc, hv, hgeo⟩ := exists_geod hd hG a c
  set n := cost Good (v 0) c with hn
  -- Find the step that contains `b`.
  obtain ⟨i, hi, hib, hib'⟩ : ∃ i ≤ n, Btw d (v 0) (v i) b ∧
      (i = n ∨ Btw d (v i) b (v (i + 1))) := by
    by_contra! H
    have key (i : ℕ) (hi : i ≤ n) : Btw d (v 0) (v i) b := by
      induction i with
      | zero => exact hd.left _ _
      | succ i ih =>
        have h1 := (H i (by omega) (ih (by omega))).2
        have h2 := hgeo 0 (i + 1) n (by omega) hi le_rfl
        rw [hc] at h2
        refine hd.btw_of_le h2 hb ?_
        by_contra! hlt
        exact h1 (hd.trans_right (ih (by omega)) (hd.right _ _) |> fun _ ↦
          (hd.trans_left (hd.btw_of_le hb h2 hlt.le) (ih (by omega))).1)
    exact (H n le_rfl (key n le_rfl)).1 rfl
  have h1 : cost Good (v 0) (v i) ≤ i := cost_le fun k hk ↦ hv k (by omega)
  rcases hib' with rfl | hib'
  · have hbc : b = c := (hd.eq_zero_iff b c).mp (by
      rw [hc] at hib
      have := hd.comm b c
      unfold Btw at *; omega)
    subst hbc
    rw [cost_self]; omega
  · by_cases hin : i = n
    · subst hin
      have hbc : b = c := (hd.eq_zero_iff b c).mp (by
        rw [hc] at hib
        have := hd.comm b c
        unfold Btw at *; omega)
      subst hbc
      rw [cost_self]; omega
    · have h2 := hv i (by omega)
      have h3 := cost_le_one (hG.sub _ _ _ _ h2 (hd.left _ _) hib')
      have h4 := cost_le_one (hG.sub _ _ _ _ h2 hib' (hd.right _ _))
      have h5 : cost Good (v (i + 1)) c ≤ n - (i + 1) := by
        have := cost_le (Good := Good) (v := fun k ↦ v (i + 1 + k)) (n := n - (i + 1))
          fun k hk ↦ hv (i + 1 + k) (by omega)
        simpa [show i + 1 + (n - (i + 1)) = n by omega, hc] using this
      have h6 := cost_triangle hd hG (v 0) (v i) b
      have h7 := cost_triangle hd hG b (v (i + 1)) c
      omega

lemma good_of_cost_le_one {a b : V} (h : cost Good a b ≤ 1) : Good a b := by
  obtain ⟨v, h0, hn, hv⟩ := exists_isHop_cost hd hG a b
  rcases Nat.eq_zero_or_pos (cost Good a b) with hc | hc
  · rw [hc, h0] at hn
    exact hn ▸ hG.of_le _ _ (by rw [hd.self]; omega)
  · have h1 : cost Good a b = 1 := by omega
    rw [h1] at hn hv
    simpa [h0, hn] using hv 0 (by omega)

/-- A segment contains many long good segments, or its cost is high. -/
lemma exists_start (hL : 1 ≤ L) (a b : V) (hab : L ≤ d a b) :
    (∃ r, d a b ≤ 4 * L * r ∧ HasPieces d (fun x y ↦ Good x y ∧ L ≤ d x y) a b r) ∨
      d a b ≤ 4 * L * cost Good a b := by
  classical
  set q := d a b / L with hq
  have hq1 : 1 ≤ q := (Nat.one_le_div_iff hL).mpr hab
  have hqL : q * L ≤ d a b := Nat.div_mul_le_self _ _
  have hqL' : d a b < (q + 1) * L := by rw [mul_comm]; exact Nat.lt_mul_div_succ _ hL
  choose u hu hu' using fun i : ℕ ↦ hd.exists_dist_eq (a := a) (b := b) (min (i * L) (d a b))
    (min_le_right _ _)
  have hu0 : u 0 = a := ((hd.eq_zero_iff _ _).mp (by simpa using hu' 0)).symm
  have hub : u (q + 1) = b := by
    have h1 := hu (q + 1); have h2 := hu' (q + 1)
    rw [min_eq_right hqL'.le] at h2
    exact (hd.eq_zero_iff _ _).mp (by unfold Btw at h1; omega)
  have hgeo : Geod d u (q + 1) := fun i j k hij hjk _ ↦ by
    have h1 := hd.btw_of_le (hu i) (hu j) (by
      rw [hu', hu']; exact min_le_min_right _ (Nat.mul_le_mul_right _ hij))
    have h2 := hd.btw_of_le (hu j) (hu k) (by
      rw [hu', hu']; exact min_le_min_right _ (Nat.mul_le_mul_right _ hjk))
    exact (hd.trans_left h2 h1).1
  have hlen (i : ℕ) (hi : i < q) : d (u i) (u (i + 1)) = L := by
    have h1 := hgeo 0 i (i + 1) (by omega) (by omega) (by omega)
    have h2 : (i + 1) * L ≤ q * L := Nat.mul_le_mul_right _ hi
    rw [add_mul, one_mul] at h2
    unfold Btw at h1
    rw [hu0, hu', hu', add_mul, one_mul, min_eq_left (by omega), min_eq_left (by omega)] at h1
    omega
  set I := (Finset.range q).filter fun i ↦ Good (u i) (u (i + 1)) with hI
  by_cases hIq : q ≤ 2 * I.card
  · left
    refine ⟨I.card, ?_, hu0 ▸ hub ▸ hgeo.hasPieces I fun i hi ↦ ?_⟩
    · calc d a b ≤ (q + 1) * L := hqL'.le
        _ ≤ (2 * (2 * I.card)) * L := Nat.mul_le_mul_right _ (by omega)
        _ = _ := by ring
    · obtain ⟨h1, h2⟩ := Finset.mem_filter.mp hi
      have h1 := Finset.mem_range.mp h1
      exact ⟨by omega, h2, (hlen i h1).ge⟩
  · right
    push Not at hIq
    have hone {x y : V} (hxy : x ≠ y) : 1 ≤ cost Good x y := by
      by_contra! h
      obtain ⟨v, h0, hn, -⟩ := exists_isHop_cost hd hG x y
      rw [Nat.lt_one_iff.mp h, h0] at hn
      exact hxy hn
    have key (i : ℕ) (hi : i ≤ q) :
        ((Finset.range i).filter fun i ↦ ¬Good (u i) (u (i + 1))).card ≤ cost Good a (u i) := by
      induction i with
      | zero => simp
      | succ i ih =>
        have h1 := cost_add_le hd hG (hu0 ▸ hgeo 0 i (i + 1) (by omega) (by omega) (by omega))
        have h2 : 1 ≤ cost Good (u i) (u (i + 1)) := hone fun h ↦ by
          have := hlen i hi; rw [h, hd.self] at this; omega
        have h3 := ih (by omega)
        rw [Finset.range_add_one, Finset.filter_insert]
        split_ifs with hg
        · omega
        · rw [Finset.card_insert_of_notMem (by simp)]
          have : ¬cost Good (u i) (u (i + 1)) ≤ 1 := fun h ↦ hg (good_of_cost_le_one hd hG h)
          omega
    have h1 : I.card + _ = q :=
      (Finset.card_filter_add_card_filter_not _).trans (Finset.card_range q)
    have h2 := key q le_rfl
    have h3 : cost Good a (u q) ≤ cost Good a b := by
      by_cases hqb : u q = b
      · rw [hqb]
      · have := cost_add_le hd hG (hu q)
        have := hone hqb
        omega
    calc d a b ≤ (q + 1) * L := hqL'.le
      _ ≤ (4 * cost Good a b) * L := Nat.mul_le_mul_right _ (by omega)
      _ = _ := by ring

end Cost

section Length

variable (hd : IsTreeDist d) (hF : IsTreeAction F d) {β : MulAut F} {φ : V → V}
  (hφ : ∀ (γ : F) x, φ (γ • x) = β γ • φ x)

include hd hF hφ

/-- The displacement of the base point under `β w` and the length of the image segment. -/
lemma dist_smul_le (o : V) (w : F) :
    d o (β w • o) ≤ d (φ o) (φ (w • o)) + 2 * d o (φ o) ∧
      d (φ o) (φ (w • o)) ≤ d o (β w • o) + 2 * d o (φ o) := by
  rw [hφ]
  have h1 := hF.dist_smul (β w) o (φ o)
  have := hd.triangle o (φ o) (β w • o)
  have := hd.triangle (φ o) (β w • φ o) (β w • o)
  have := hd.triangle (φ o) o (β w • φ o)
  have := hd.triangle o (β w • o) (β w • φ o)
  have := hd.comm (φ o) o
  have := hd.comm (β w • φ o) (β w • o)
  omega

end Length

/-- Bounded powers of `α` change the displacement by a bounded factor. -/
lemma exists_dist_pow_le (hd : IsTreeDist d) (hF : IsTreeAction F d)
    (hh : ∀ (γ : F) x, h (γ • x) = α γ • h x) (o : V) (m : ℕ) :
    ∃ K, ∀ δ ≤ m, ∀ w : F, d o ((α ^ δ) w • o) ≤ K * d o (w • o) + K := by
  choose K hK using fun δ ↦ exists_lipschitz hd hF (iterate_smul hh δ)
  refine ⟨∑ δ ∈ Finset.range (m + 1), (K δ + 2 * d o (h^[δ] o)), fun δ hδ w ↦ ?_⟩
  set S := ∑ δ ∈ Finset.range (m + 1), (K δ + 2 * d o (h^[δ] o))
  have h1 : K δ + 2 * d o (h^[δ] o) ≤ S :=
    Finset.single_le_sum (f := fun δ ↦ K δ + 2 * d o (h^[δ] o))
      (fun _ _ ↦ Nat.zero_le _) (Finset.mem_range.mpr (Nat.lt_succ_of_le hδ))
  have h2 := (dist_smul_le hd hF (iterate_smul hh δ) o w).1
  have h3 := hK δ o (w • o)
  have h4 := Nat.mul_le_mul_right (d o (w • o)) ((Nat.le_add_right (K δ) _).trans h1)
  omega

/-- The growth theorem. -/
theorem exists_growth (hd : IsTreeDist d) (hF : IsTreeAction F d) (hG : IsGood d Good)
    (hα : IsAtoroidal α) (hh : ∀ (γ : F) x, h (γ • x) = α γ • h x)
    (hh' : ∀ (γ : F) x, h' (γ • x) = α⁻¹ γ • h' x)
    (hGh : ∀ a b, Good a b → Good (h a) (h b)) {m C C' : ℕ} (hm : 1 ≤ m)
    {P Q : ℕ → V → V → Prop} (hC : Cancels d h^[m] C) (hC' : Cancels d h'^[m] C')
    (hP : Grows d h^[m] C P) (hQ : Grows d h'^[m] C' Q) (hL1 : 1 ≤ L)
    (hL : ∀ x y, Good x y → L ≤ d x y →
      ∃ x' y', Btw d x x' y ∧ Btw d x' y' y ∧ (P 0 x' y' ∨ Q 0 x' y')) (o : V) (A : ℕ) :
    ∃ M, 1 ≤ M ∧ ∃ D₀, ∀ w : F, D₀ ≤ d o (w • o) →
      A * d o (w • o) ≤ max (d o ((α ^ M) w • o)) (d o ((α ^ M)⁻¹ w • o)) := by
  obtain ⟨n, N, hn, hN, hdich⟩ := exists_dichotomy (R := fun x y ↦ P 0 x y ∨ Q 0 x y)
    hd hF hG hα hh hh' hGh hL
  obtain ⟨K₁, hK₁⟩ := exists_dist_pow_le hd hF hh o m
  obtain ⟨K₂, hK₂⟩ := exists_dist_pow_le hd hF hh' o m
  set K := K₁ + K₂ + 1 with hK
  set Q₀ := 4 * N * (n + 1) with hQ₀
  have hQ₀1 : 1 ≤ Q₀ := Nat.mul_pos (by omega) (by omega)
  set ρ : ℝ := (8 * N + 1) / (8 * N) with hρ
  have hNR : (1 : ℝ) ≤ N := by exact_mod_cast hN
  have hρ1 : 1 < ρ := by rw [hρ, lt_div_iff₀ (by positivity)]; linarith
  have hρ2 : ρ ≤ 2 := by rw [hρ, div_le_iff₀ (by positivity)]; linarith
  obtain ⟨z, hz⟩ := pow_unbounded_of_one_lt ((32 * L * Q₀ * (K * A + 1) + 4 * L * A : ℕ) : ℝ) hρ1
  have hz' := hz.le.trans (pow_le_pow_right₀ hρ1.le (Nat.le_succ z))
  clear hz
  set z' := z + 1 with hz'1
  set M := n * (2 * m * z') with hM
  have hMn : n ≤ M := Nat.le_mul_of_pos_right n (by positivity)
  set κ := d o (h^[n] o) with hκ
  set κ₂ := ∑ s ∈ Finset.range (3 * M + 1), ∑ j ∈ Finset.range (n + 1),
    (2 * d o ((h^[m])^[s] (h^[j] o)) + 2 * d o ((h'^[m])^[s] (h^[j] o))) with hκ₂
  have hκ₂' (s j : ℕ) (hs : s ≤ 3 * M) (hj : j ≤ n) :
      2 * d o ((h^[m])^[s] (h^[j] o)) + 2 * d o ((h'^[m])^[s] (h^[j] o)) ≤ κ₂ :=
    (Finset.single_le_sum (f := fun j ↦ 2 * d o ((h^[m])^[s] (h^[j] o)) +
      2 * d o ((h'^[m])^[s] (h^[j] o))) (fun _ _ ↦ Nat.zero_le _)
        (Finset.mem_range.mpr (Nat.lt_succ_of_le hj))).trans
      (Finset.single_le_sum (f := fun s ↦ ∑ j ∈ Finset.range (n + 1),
        (2 * d o ((h^[m])^[s] (h^[j] o)) + 2 * d o ((h'^[m])^[s] (h^[j] o))))
        (fun _ _ ↦ Nat.zero_le _) (Finset.mem_range.mpr (Nat.lt_succ_of_le hs)))
  refine ⟨M, hn.trans hMn, 4 * L * (N + 16 * N * κ) + L + K + κ₂, fun w hw ↦ ?_⟩
  set D := d o (w • o) with hD
  set W := fun t ↦ (α⁻¹ ^ (n * t)) w with hW
  -- Follow the images under negative powers until strong pieces appear.
  have claim (t : ℕ) : (∃ s ≤ t, ∃ j ≤ n, j ≤ n * s ∧ ∃ r, HasPieces d (fun x y ↦ P 0 x y ∨ Q 0 x y)
      (h^[j] o) (h^[j] (W s • o)) r ∧ ρ ^ s * D ≤ 16 * L * Q₀ * r) ∨
        ρ ^ t * D ≤ 4 * L * cost Good o (W t • o) := by
    induction t with
    | zero =>
      have hW0 : W 0 = w := by rw [hW]; simp only [mul_zero, pow_zero, MulAut.one_apply]
      rw [hW0]
      rcases exists_start hd hG hL1 o (w • o) (by omega) with ⟨r, hr, hr'⟩ | h1
      · left
        refine ⟨0, le_rfl, 0, Nat.zero_le _, Nat.zero_le _, r, ?_, ?_⟩
        · rw [hW0]
          exact hr'.map' hd fun x y hxy ↦ hL x y hxy.1 hxy.2
        · have : D ≤ 16 * L * Q₀ * r := hr.trans (Nat.mul_le_mul_right _
            ((Nat.mul_le_mul_right L (by omega)).trans (Nat.le_mul_of_pos_right _ hQ₀1)))
          rw [pow_zero, one_mul]
          exact_mod_cast this
      · right
        rw [pow_zero, one_mul]
        exact_mod_cast h1
    | succ t ih =>
      rcases ih with ⟨s, hs, h1⟩ | ih
      · exact .inl ⟨s, by omega, h1⟩
      set c := cost Good o (W t • o) with hc
      set c₁ := cost Good o (W (t + 1) • o) with hc₁
      -- The cost is still high.
      have hcB : N + 16 * N * κ ≤ c := by
        have h1 : (D : ℝ) ≤ 4 * L * c := (le_mul_of_one_le_left (Nat.cast_nonneg D)
          (one_le_pow₀ hρ1.le)).trans ih
        have h2 : D ≤ 4 * L * c := by exact_mod_cast h1
        exact Nat.le_of_mul_le_mul_left (by omega : 4 * L * (N + 16 * N * κ) ≤ 4 * L * c)
          (by omega)
      have hWs : h^[n] (W (t + 1) • o) = W t • h^[n] o := by
        rw [iterate_smul hh, hW]
        simp only
        rw [mul_add, mul_one, add_comm, pow_add, MulAut.mul_apply, ← MulAut.mul_apply, inv_pow,
          mul_inv_cancel, MulAut.one_apply]
      set c' := cost Good (h^[n] o) (h^[n] (W (t + 1) • o)) with hc'
      have h1 : c ≤ c' + 2 * κ := by
        have h2 := cost_triangle hd hG o (h^[n] o) (W t • o)
        have h3 := cost_triangle hd hG (h^[n] o) (W t • h^[n] o) (W t • o)
        have h4 := cost_le_dist hd hG o (h^[n] o)
        have h5 := cost_le_dist hd hG (W t • h^[n] o) (W t • o)
        rw [hF.dist_smul, hd.comm] at h5
        rw [hc', hWs]
        omega
      have h2 : c' ≤ c₁ := cost_iterate_le hd hG hGh n _ _
      have hκN : κ ≤ N * κ := Nat.le_mul_of_pos_left _ hN
      have hcB' : N + 16 * (N * κ) ≤ c := by rw [← mul_assoc]; exact hcB
      have hpow : ρ ^ (t + 1) * D = ρ * (ρ ^ t * D) := by ring
      rcases hdich o (W (t + 1) • o) (by omega) with h3 | ⟨j, hj, r, hr, hr'⟩
      · right
        rw [hpow]
        have h4 : ((c : ℝ) - 2 * κ) * (4 * N) ≤ c₁ * (4 * N - 1) := by
          have h5 : ((c' * (4 * N) : ℕ) : ℝ) ≤ ((c₁ * (4 * N - 1) : ℕ) : ℝ) := by exact_mod_cast h3
          rw [Nat.cast_mul, Nat.cast_mul c₁, Nat.cast_sub (by omega)] at h5
          push_cast at h5
          refine le_trans (mul_le_mul_of_nonneg_right ?_ (by positivity)) h5
          have : (c : ℝ) ≤ c' + 2 * κ := by exact_mod_cast h1
          linarith
        have h5 : (16 * (N * κ) : ℝ) ≤ c := by
          have : 16 * (N * κ) ≤ c := by omega
          exact_mod_cast this
        have h6 : ρ * c ≤ c₁ := by
          rw [hρ, div_mul_eq_mul_div, div_le_iff₀ (by positivity)]
          by_contra! h7
          have h8 := mul_lt_mul_of_pos_right h7 (by linarith : (0 : ℝ) < 4 * N - 1)
          have h9 := mul_le_mul_of_nonneg_right h4 (by positivity : (0 : ℝ) ≤ 8 * N)
          have h10 := mul_le_mul_of_nonneg_right h5 (by positivity : (0 : ℝ) ≤ 4 * N)
          have h11 : (0 : ℝ) ≤ c := Nat.cast_nonneg c
          nlinarith
        calc ρ * (ρ ^ t * D) ≤ ρ * (4 * L * c) := by gcongr
          _ = 4 * L * (ρ * c) := by ring
          _ ≤ _ := by gcongr
      · left
        refine ⟨t + 1, le_rfl, j, hj, hj.trans (Nat.le_mul_of_pos_right _ (by omega)), r, hr', ?_⟩
        have h4 : c ≤ 2 * (r * Q₀) := by omega
        have h4' : (c : ℝ) ≤ 2 * (r * Q₀) := by exact_mod_cast h4
        rw [hpow]
        calc ρ * (ρ ^ t * D) ≤ 2 * (4 * L * c) := by gcongr
          _ ≤ 2 * (4 * L * (2 * (r * Q₀))) := by gcongr
          _ = _ := by ring
  have hDK : K + κ₂ ≤ D := by omega
  rcases claim (2 * m * z') with ⟨t, ht, j, hj, hjt, r, hpieces, hr⟩ | h1
  · obtain ⟨r', hr', hor⟩ := hpieces.or
    have hnt : n * t ≤ M := Nat.mul_le_mul_left n ht
    -- It is enough that a power close to `M` or `-M` expands enough.
    have final {ℓ s : ℕ} (hs : t < z' → z' ≤ s) (h1 : r' * 2 ^ s ≤ K * ℓ + K + κ₂) :
        A * D ≤ ℓ := by
      have h2 : ρ ^ z' ≤ ρ ^ t * 2 ^ s := by
        rcases lt_or_ge t z' with h | h
        · calc ρ ^ z' ≤ 2 ^ z' := pow_le_pow_left₀ (by positivity) hρ2 _
            _ ≤ 2 ^ s := pow_le_pow_right₀ one_le_two (hs h)
            _ ≤ _ := le_mul_of_one_le_left (by positivity) (one_le_pow₀ hρ1.le)
        · calc ρ ^ z' ≤ ρ ^ t := pow_le_pow_right₀ hρ1.le h
            _ ≤ _ := le_mul_of_one_le_right (by positivity) (one_le_pow₀ one_le_two)
      have h3 : ((32 * L * Q₀ * (K * A + 1) : ℕ) : ℝ) ≤ ρ ^ t * 2 ^ s :=
        le_trans (by exact_mod_cast Nat.le_add_right _ _) (hz'.trans h2)
      have hr'' : (r : ℝ) ≤ 2 * r' := by exact_mod_cast hr'
      have h4 : ((32 * L * Q₀ * ((K * A + 1) * D) : ℕ) : ℝ) ≤
          ((32 * L * Q₀ * (K * ℓ + K + κ₂) : ℕ) : ℝ) := by
        calc ((32 * L * Q₀ * ((K * A + 1) * D) : ℕ) : ℝ)
            = ((32 * L * Q₀ * (K * A + 1) : ℕ) : ℝ) * D := by push_cast; ring
          _ ≤ ρ ^ t * 2 ^ s * D := by gcongr
          _ = ρ ^ t * D * 2 ^ s := by ring
          _ ≤ 16 * L * Q₀ * r * 2 ^ s := by gcongr
          _ ≤ 16 * L * Q₀ * (2 * r') * 2 ^ s := by gcongr
          _ = 32 * L * Q₀ * ((r' * 2 ^ s : ℕ) : ℝ) := by push_cast; ring
          _ ≤ 32 * L * Q₀ * ((K * ℓ + K + κ₂ : ℕ) : ℝ) := by gcongr
          _ = _ := by push_cast; ring
      have h5 := Nat.le_of_mul_le_mul_left (by exact_mod_cast h4 :
        32 * L * Q₀ * ((K * A + 1) * D) ≤ 32 * L * Q₀ * (K * ℓ + K + κ₂)) (by positivity)
      refine Nat.le_of_mul_le_mul_left (c := K) ?_ (by omega)
      rw [add_mul, one_mul, mul_assoc] at h5
      omega
    have hlarge (e : ℕ) (he : M - n * t ≤ e) (ht : t < z') : z' ≤ e / m := by
      rw [Nat.le_div_iff_mul_le hm]
      refine le_trans ?_ he
      have h1 : n * t ≤ n * z' := Nat.mul_le_mul_left n ht.le
      have h2 : n * z' ≤ n * (m * z') := Nat.mul_le_mul_left n (Nat.le_mul_of_pos_left _ hm)
      have h3 : m * z' ≤ n * (m * z') := Nat.le_mul_of_pos_left _ hn
      have h4 : M = 2 * (n * (m * z')) := by rw [hM]; ring
      rw [mul_comm z']; omega
    rcases hor with hor | hor
    · refine le_max_of_le_left (final (hlarge (M + n * t - j) (by omega)) ?_)
      set e := M + n * t - j with he
      have h1 := hor.pow_le hd hC hP (e / m)
      have h2 := (dist_smul_le hd hF (φ := (h^[m])^[e / m] ∘ h^[j])
        (β := α ^ (m * (e / m)) * α ^ j) (fun γ x ↦ by
          rw [Function.comp_apply, iterate_smul hh, ← Function.iterate_mul, iterate_smul hh]
          rfl) o (W t)).2
      have h3 := hκ₂' (e / m) j ((Nat.div_le_self _ _).trans (by omega)) hj
      have h4 := hK₂ (e % m) (Nat.mod_lt _ hm).le ((α ^ M) w)
      have h5 : (α ^ (m * (e / m)) * α ^ j) (W t) = (α⁻¹ ^ (e % m)) ((α ^ M) w) := by
        have h6 := Nat.div_add_mod e m
        rw [hW, ← MulAut.mul_apply, ← MulAut.mul_apply]
        congr 1
        simp only [← zpow_natCast, inv_zpow', ← zpow_add]
        congr 1
        omega
      rw [h5] at h2
      simp only [Function.comp_apply] at h2
      have h6 : K₂ * d o ((α ^ M) w • o) ≤ K * d o ((α ^ M) w • o) :=
        Nat.mul_le_mul_right _ (by omega)
      omega
    · refine le_max_of_le_right (final (hlarge (M - n * t + j) (by omega)) ?_)
      set e := M - n * t + j with he
      have h1 := hor.pow_le hd hC' hQ (e / m)
      have h2 := (dist_smul_le hd hF (φ := (h'^[m])^[e / m] ∘ h^[j])
        (β := α⁻¹ ^ (m * (e / m)) * α ^ j) (fun γ x ↦ by
          rw [Function.comp_apply, iterate_smul hh, ← Function.iterate_mul, iterate_smul hh']
          rfl) o (W t)).2
      have h3 := hκ₂' (e / m) j ((Nat.div_le_self _ _).trans (by omega)) hj
      have h4 := hK₁ (e % m) (Nat.mod_lt _ hm).le ((α ^ M)⁻¹ w)
      have h5 : (α⁻¹ ^ (m * (e / m)) * α ^ j) (W t) = (α ^ (e % m)) ((α ^ M)⁻¹ w) := by
        have h6 := Nat.div_add_mod e m
        rw [hW, ← MulAut.mul_apply, ← MulAut.mul_apply]
        congr 1
        simp only [← zpow_natCast, inv_zpow', ← zpow_neg, ← zpow_add]
        congr 1
        omega
      rw [h5] at h2
      simp only [Function.comp_apply] at h2
      have h6 : K₁ * d o ((α ^ M)⁻¹ w • o) ≤ K * d o ((α ^ M)⁻¹ w • o) :=
        Nat.mul_le_mul_right _ (by omega)
      omega
  · refine le_max_of_le_right ?_
    have h2 : W (2 * m * z') = (α ^ M)⁻¹ w := by simp only [hW, hM, inv_pow]
    rw [h2] at h1
    have h3 : ((4 * L * A : ℕ) : ℝ) ≤ ρ ^ (2 * m * z') :=
      le_trans (by exact_mod_cast Nat.le_add_left _ _) (hz'.trans (pow_le_pow_right₀ hρ1.le
        (Nat.le_mul_of_pos_left _ (by omega))))
    have h4 : ((4 * L * (A * D) : ℕ) : ℝ) ≤ ((4 * L * d o ((α ^ M)⁻¹ w • o) : ℕ) : ℝ) := by
      calc ((4 * L * (A * D) : ℕ) : ℝ) = ((4 * L * A : ℕ) : ℝ) * D := by push_cast; ring
        _ ≤ ρ ^ (2 * m * z') * D := by gcongr
        _ ≤ _ := h1
        _ ≤ 4 * L * d o ((α ^ M)⁻¹ w • o) := by
          gcongr
          exact cost_le_dist hd hG _ _
        _ = _ := by push_cast; ring
    exact Nat.le_of_mul_le_mul_left (by exact_mod_cast h4) (by omega : 0 < 4 * L)

end Gersten.Brinkmann
