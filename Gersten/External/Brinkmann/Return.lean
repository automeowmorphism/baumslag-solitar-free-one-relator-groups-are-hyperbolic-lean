module

public import Gersten.External.Brinkmann.Hop
public import Mathlib.Algebra.Group.End
public import Mathlib.Algebra.Group.Action.Defs
public import Mathlib.Data.Set.Card

/-!
# Paths of good segments get long steps

An automorphism `α` of a group `F` without periodic conjugacy classes acts on a tree by an
equivariant map `h`. If the images of a path of good segments never need fewer steps, then one of
the steps gets long after a bounded time.
-/

@[expose] public section

namespace Gersten.Brinkmann

variable {F V : Type*} [Group F] [MulAction F V] {d : V → V → ℕ} {Good : V → V → Prop}
  {α : MulAut F} {h : V → V}

/-- A free action by isometries with finitely many orbits, on a locally finite tree. -/
structure IsTreeAction (F : Type*) {V : Type*} [Group F] [MulAction F V] (d : V → V → ℕ) :
    Prop where
  dist_smul (γ : F) x y : d (γ • x) (γ • y) = d x y
  free (γ : F) (x : V) : γ • x = x → γ = 1
  finite_ball x n : {y | d x y ≤ n}.Finite
  exists_finite : ∃ S : Set V, S.Finite ∧ ∀ x, ∃ γ : F, γ • x ∈ S

/-- No power of `α` sends a nontrivial element to a conjugate. -/
def IsAtoroidal (α : MulAut F) : Prop :=
  ∀ n : ℕ, 1 ≤ n → ∀ w, w ≠ 1 → ∀ u, (α ^ n) w ≠ u * w * u⁻¹

lemma exists_lt_map_eq {β : Type*} {T : Set β} (hT : T.Finite) (f : ℕ → β)
    (hf : ∀ k ≤ T.ncard, f k ∈ T) : ∃ k k', k < k' ∧ k' ≤ T.ncard ∧ f k = f k' := by
  classical
  obtain ⟨k, hk, k', hk', hne, h⟩ := Finset.exists_ne_map_eq_of_card_lt_of_maps_to
    (s := Finset.range (T.ncard + 1)) (t := hT.toFinset) (f := f)
    (by rw [Finset.card_range, ← Set.ncard_eq_toFinset_card T hT]; omega)
    fun k hk ↦ by
      have : k < T.ncard + 1 := by simpa using hk
      simpa using hf k (by omega)
  simp only [Finset.mem_range] at hk hk'
  rcases hne.lt_or_gt with hlt | hlt
  · exact ⟨k, k', hlt, by omega, h⟩
  · exact ⟨k', k, hlt, by omega, h.symm⟩

lemma iterate_smul (hh : ∀ (γ : F) x, h (γ • x) = α γ • h x) (j : ℕ) (γ : F) (x : V) :
    h^[j] (γ • x) = (α ^ j) γ • h^[j] x := by
  induction j with
  | zero => simp
  | succ j ih => rw [Function.iterate_succ_apply', ih, hh, Function.iterate_succ_apply',
      ← MulAut.mul_apply, ← pow_succ']

section

variable (hd : IsTreeDist d) (hF : IsTreeAction F d)

include hF

lemma med_smul (γ : F) (a b c : V) :
    hd.med (γ • a) (γ • b) (γ • c) = γ • hd.med a b c := by
  obtain ⟨h1, h2, h3⟩ := (hd.exists_median a b c).choose_spec
  obtain ⟨h1', h2', h3'⟩ := (hd.exists_median (γ • a) (γ • b) (γ • c)).choose_spec
  refine hd.median_unique h1' h2' h3' ?_ ?_ ?_ <;>
    simpa only [Btw, hF.dist_smul, IsTreeDist.med]

include hd in
/-- Finitely many triples with bounded steps, up to translation. -/
lemma exists_finite_triples (L : ℕ) : ∃ T : Set (V × V × V), T.Finite ∧
    ∀ x y z, d x y ≤ L → d y z ≤ L → ∃ γ : F, (γ • x, γ • y, γ • z) ∈ T := by
  obtain ⟨S, hS, hS'⟩ := hF.exists_finite
  refine ⟨⋃ y ∈ S, {x | d y x ≤ L} ×ˢ {y} ×ˢ {z | d y z ≤ L}, hS.biUnion fun y _ ↦
    (hF.finite_ball y L).prod ((Set.finite_singleton y).prod (hF.finite_ball y L)),
    fun x y z hxy hyz ↦ ?_⟩
  obtain ⟨γ, hγ⟩ := hS' y
  refine ⟨γ, Set.mem_biUnion hγ ?_⟩
  simp only [Set.mem_prod, Set.mem_ofPred_eq, Set.mem_singleton_iff, hF.dist_smul, true_and]
  exact ⟨hd.comm y x ▸ hxy, hyz⟩

end

lemma tight_of_geod (hd : IsTreeDist d) {v : ℕ → V} {N : ℕ} (hv : Geod d v N) (i : ℕ) :
    tight hd v N i = v i := by
  unfold tight
  split_ifs with h
  · obtain ⟨h1, h2, h3⟩ := (hd.exists_median (v (i - 1)) (v i) (v (i + 1))).choose_spec
    exact hd.median_unique h1 h2 h3 (hd.right _ _) (hd.left _ _)
      (hv _ _ _ (by omega) (by omega) (by omega))
  · rfl

lemma IsHop.iterate (hGh : ∀ a b, Good a b → Good (h a) (h b)) {v : ℕ → V} {N : ℕ}
    (hv : IsHop Good v N) (j : ℕ) : IsHop Good (h^[j] ∘ v) N := by
  induction j with
  | zero => exact hv
  | succ j ih =>
    intro i hi
    simpa only [Function.comp_apply, Function.iterate_succ_apply'] using hGh _ _ (ih i hi)

lemma cost_iterate_le (hd : IsTreeDist d) (hG : IsGood d Good)
    (hGh : ∀ a b, Good a b → Good (h a) (h b)) (j : ℕ) (a b : V) :
    cost Good (h^[j] a) (h^[j] b) ≤ cost Good a b := by
  induction j generalizing a b with
  | zero => exact le_rfl
  | succ j ih =>
    obtain ⟨w, m, h0, hm, -, hw⟩ := exists_isHop hd hG a b
    exact (ih _ _).trans (cost_map_le hGh ⟨w, m, h0, hm, hw⟩)

/-- If the cost has not dropped after `n` steps, then it has not dropped before. -/
lemma cost_iterate_eq (hd : IsTreeDist d) (hG : IsGood d Good)
    (hGh : ∀ a b, Good a b → Good (h a) (h b)) {v : ℕ → V} {N n : ℕ} (hv : IsHop Good v N)
    (hN : cost Good (h^[n] (v 0)) (h^[n] (v N)) = N) {j : ℕ} (hj : j ≤ n) :
    cost Good (h^[j] (v 0)) (h^[j] (v N)) = N := by
  refine le_antisymm (cost_le (hv.iterate hGh j)) ?_
  have := cost_iterate_le hd hG hGh (n - j) (h^[j] (v 0)) (h^[j] (v N))
  rwa [← Function.iterate_add_apply, ← Function.iterate_add_apply, Nat.sub_add_cancel hj,
    hN] at this

/-- The key lemma: if the cost of a path does not drop, then one of its steps gets long. -/
theorem exists_long_step (hd : IsTreeDist d) (hF : IsTreeAction F d) (hG : IsGood d Good)
    (hα : IsAtoroidal α) (hh : ∀ (γ : F) x, h (γ • x) = α γ • h x)
    (hGh : ∀ a b, Good a b → Good (h a) (h b)) (L : ℕ) :
    ∃ N₀ n, ∀ (v : ℕ → V) N, IsHop Good v N → Geod d v N →
      cost Good (h^[n] (v 0)) (h^[n] (v N)) = N → ∀ s, 1 ≤ s → s + N₀ + 1 ≤ N →
        ∃ i j, s ≤ i ∧ i < s + N₀ ∧ j ≤ n ∧
          L ≤ d (tight hd (h^[j] ∘ v) N i) (tight hd (h^[j] ∘ v) N (i + 1)) := by
  obtain ⟨T, hT, hT'⟩ := exists_finite_triples hd hF L
  set N₀ := T.ncard + 2 with hN₀
  obtain ⟨T₂, hT₂, hT₂'⟩ := exists_finite_triples hd hF (N₀ * L)
  refine ⟨N₀, T₂.ncard, fun v N hv hgeo hN s hs hsN ↦ ?_⟩
  by_contra! H
  have hhop := hv.iterate hGh
  have hcost (j : ℕ) (hj : j ≤ T₂.ncard) :
      cost Good ((h^[j] ∘ v) 0) ((h^[j] ∘ v) N) = N := cost_iterate_eq hd hG hGh hv hN hj
  set m := fun j ↦ tight hd (h^[j] ∘ v) N with hm
  have hm0 (i : ℕ) : m 0 i = v i := tight_of_geod hd hgeo i
  -- Two triples of consecutive points are translates of each other.
  have hstep (i : ℕ) (hi : s ≤ i) (hi' : i < s + N₀) : d (v i) (v (i + 1)) ≤ L := by
    have := (H i 0 hi hi' (Nat.zero_le _)).le
    change d (m 0 i) (m 0 (i + 1)) ≤ L at this
    rwa [hm0, hm0] at this
  choose γ hγ using fun k : Fin (T.ncard + 1) ↦ hT' (v (s + k)) (v (s + k + 1)) (v (s + k + 2))
    (hstep _ (by omega) (by omega)) (hstep _ (by omega) (by omega))
  obtain ⟨k, k', hkk', hk', hk⟩ := exists_lt_map_eq hT
    (fun k ↦ if hk : k < T.ncard + 1 then (γ ⟨k, hk⟩ • v (s + k), γ ⟨k, hk⟩ • v (s + k + 1),
      γ ⟨k, hk⟩ • v (s + k + 2)) else (v 0, v 0, v 0))
    fun k hk ↦ by simpa [Nat.lt_succ_of_le hk] using hγ ⟨k, Nat.lt_succ_of_le hk⟩
  simp only [show k < T.ncard + 1 by omega, show k' < T.ncard + 1 by omega, dite_true,
    Prod.mk.injEq] at hk
  set y := (γ ⟨k', by omega⟩)⁻¹ * γ ⟨k, by omega⟩ with hy
  have hy' {x x' : V} (hx : γ ⟨k, by omega⟩ • x = γ ⟨k', by omega⟩ • x') : x' = y • x := by
    rw [hy, mul_smul, hx, inv_smul_smul]
  have h1 := hy' hk.1
  have h2 := hy' hk.2.1
  have h3 := hy' hk.2.2
  have hm' (j : ℕ) : m j (s + k' + 1) = (α ^ j) y • m j (s + k + 1) := by
    simp only [hm, tight, show 0 < s + k' + 1 ∧ s + k' + 1 < N by omega,
      show 0 < s + k + 1 ∧ s + k + 1 < N by omega, and_self, ite_true, Nat.add_sub_cancel,
      Function.comp_apply]
    rw [← med_smul hd hF, ← iterate_smul hh, ← iterate_smul hh, ← iterate_smul hh, ← h1, ← h2,
      ← h3]
  have hy1 : y ≠ 1 := by
    intro h
    have h4 := le_dist_tight hd hG (hhop 0) (hcost 0 (Nat.zero_le _)) (i := s + k + 1)
      (j := s + k' + 1) (by omega) (by omega)
    have h5 := hm' 0
    simp only [h, map_one, one_smul] at h5
    change _ ≤ d (m 0 _) (m 0 _) at h4
    rw [h5, hd.self] at h4
    omega
  -- The two points stay at bounded distance, so their position repeats.
  have hdist (j : ℕ) (hj : j ≤ T₂.ncard) :
      d (m j (s + k + 1)) (m j (s + k' + 1)) ≤ N₀ * L := by
    have key (r : ℕ) (hr : k + r ≤ k') :
        d (m j (s + k + 1)) (m j (s + k + 1 + r)) ≤ r * L := by
      induction r with
      | zero => simp [hd.self]
      | succ r ih =>
        have h4 := ih (by omega)
        have h5 := H (s + k + 1 + r) j (by omega) (by omega) hj
        have h6 := hd.triangle (m j (s + k + 1)) (m j (s + k + 1 + r)) (m j (s + k + 1 + (r + 1)))
        rw [add_mul, one_mul]
        change d (m j _) (m j _) < L at h5
        rw [add_assoc _ r 1] at h5
        omega
    have h4 := key (k' - k) (by omega)
    rw [show s + k + 1 + (k' - k) = s + k' + 1 by omega] at h4
    exact h4.trans (Nat.mul_le_mul_right _ (by omega))
  choose δ hδ using fun j : Fin (T₂.ncard + 1) ↦ hT₂' (m j (s + k + 1)) (m j (s + k' + 1))
    (m j (s + k' + 1)) (hdist _ (by omega)) (by simp [hd.self])
  obtain ⟨j, j', hjj', hj', hj⟩ := exists_lt_map_eq hT₂
    (fun j ↦ if hj : j < T₂.ncard + 1 then (δ ⟨j, hj⟩ • m j (s + k + 1),
      δ ⟨j, hj⟩ • m j (s + k' + 1), δ ⟨j, hj⟩ • m j (s + k' + 1)) else (v 0, v 0, v 0))
    fun j hj ↦ by simpa [Nat.lt_succ_of_le hj] using hδ ⟨j, Nat.lt_succ_of_le hj⟩
  simp only [show j < T₂.ncard + 1 by omega, show j' < T₂.ncard + 1 by omega, dite_true,
    Prod.mk.injEq] at hj
  set β := (δ ⟨j', by omega⟩)⁻¹ * δ ⟨j, by omega⟩ with hβ
  have hβ' {x x' : V} (hx : δ ⟨j, by omega⟩ • x = δ ⟨j', by omega⟩ • x') : x' = β • x := by
    rw [hβ, mul_smul, hx, inv_smul_smul]
  have h4 := hβ' hj.1
  have h5 := hβ' hj.2.1
  rw [hm', hm', h4, ← mul_smul, ← mul_smul] at h5
  have h6 : (α ^ j') y * β = β * (α ^ j) y := by
    have := hF.free ((β * (α ^ j) y)⁻¹ * ((α ^ j') y * β)) (m j (s + k + 1))
      (by rw [mul_smul, h5, inv_smul_smul])
    exact (inv_mul_eq_one.mp this).symm
  refine hα (j' - j) (by omega) ((α ^ j) y) ?_ β ?_
  · rwa [Ne, EmbeddingLike.map_eq_one_iff]
  · rw [← MulAut.mul_apply, ← pow_add, show j' - j + j = j' by omega, ← h6, mul_inv_cancel_right]

end Gersten.Brinkmann
