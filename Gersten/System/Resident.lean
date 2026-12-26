module

public import Gersten.System.Support
import Gersten.System.PathGroup

/-!
# Trajectories of periodic lines

This file contains Step 1 of the proof of `exp:no-periodic`. The trajectory of a periodic line is
the only possible one at all but finitely many of its edges, and therefore a power of the
translation of the line fixes the whole trajectory.
-/

@[expose] public section

open scoped Pointwise

namespace Gersten

variable {ι G : Type*} [Finite ι] [DecidableEq ι] [Group G] {f : FreeGroup ι →* G} {t : G}
  {height : G →* Multiplicative ℤ} {μ : Current ι} {E : ℤ → G ⧸ f.range} {p : Flow ι × Flow ι}

/-- The line `p` can follow the window `E`: the window has a noncyclic stabilizer, whose limit set
contains both ends of `p`. -/
structure IsWindowOf (t : G) (l r : ℕ) (E : ℤ → G ⧸ f.range) (p : Flow ι × Flow ι) : Prop where
  isWindow : IsWindow f t l r E
  not_isCyclic : ¬IsCyclic (windowStab l r E)
  fst_mem : p.1 ∈ Flow.limitSet (windowStab l r E)
  snd_mem : p.2 ∈ Flow.limitSet (windowStab l r E)

/-- The line `p` can follow another window of shape `(l, r)` besides the window of `E`. -/
def IsExceptional (t : G) (l r : ℕ) (E : ℤ → G ⧸ f.range) (p : Flow ι × Flow ι) : Prop :=
  ∃ E', IsWindowOf t l r E' p ∧ ∃ s ∈ Set.Icc (-l : ℤ) r, E' s ≠ E s

lemma IsWindowOf.smul {l r : ℕ} (hE : IsWindowOf t l r E p) (x : FreeGroup ι) :
    IsWindowOf t l r (f x • E) (x • p) := by
  have hst := windowStab_smul x l r E
  refine ⟨⟨?_, fun s hs ↦ ?_⟩, ?_, ?_, ?_⟩
  · rw [Pi.smul_apply, hE.isWindow.zero, MulAction.Quotient.smul_mk, QuotientGroup.eq]
    simp
  · obtain ⟨h, q, h1, h2⟩ := hE.isWindow.step s hs
    exact ⟨f x * h, q, by rw [Pi.smul_apply, h1]; rfl,
      by rw [Pi.smul_apply, h2, mul_assoc, mul_assoc, mul_assoc]; rfl⟩
  · rw [hst]
    exact fun hc ↦ hE.not_isCyclic ((Subgroup.equivSMul (MulAut.conj x) _).isCyclic.mpr hc)
  · rw [hst]
    exact Flow.smul_mem_limitSet_conj x hE.fst_mem
  · rw [hst]
    exact Flow.smul_mem_limitSet_conj x hE.snd_mem

private lemma IsExceptional.smul {l r : ℕ} (h : IsExceptional t l r E p) (x : FreeGroup ι) :
    IsExceptional t l r (f x • E) (x • p) := by
  obtain ⟨E', hE', s, hs, hne⟩ := h
  exact ⟨f x • E', hE'.smul x, s, hs, fun h ↦ hne (MulAction.injective (f x) h)⟩

private lemma IsTrajectoryOf.isWindowOf (hE : IsTrajectoryOf t μ E p) (l r : ℕ) :
    IsWindowOf t l r E p := by
  have hle : windowStab (max l r) (max l r) E ≤ windowStab l r E :=
    windowStab_anti (le_max_left l r) (le_max_right l r)
  refine ⟨⟨(hE.isPath 0).zero, fun s hs ↦ (hE.isPath (max l r)).step s ?_⟩,
    fun hc ↦ hE.not_isCyclic _ (Subgroup.isCyclic_of_le hle),
    Flow.limitSet_mono hle (hE.mem_limitSet _).1, Flow.limitSet_mono hle (hE.mem_limitSet _).2⟩
  simp only [Set.mem_Ico] at hs ⊢
  omega

private lemma finite_limitSet (K : Subgroup (FreeGroup ι)) [IsCyclic K] :
    (Flow.limitSet K).Finite := by
  obtain ⟨g, rfl⟩ := K.isCyclic_iff_exists_zpowers_eq.mp ‹_›
  obtain rfl | hg := eq_or_ne g 1
  · simp [Flow.limitSet_bot]
  · rw [← Flow.setOf_smul_eq hg]
    exact Set.finite_of_ncard_ne_zero (by simp [Flow.ncard_setOf_smul_eq hg])

/-- Only finitely many lines through `1` can follow two different windows. -/
private lemma IsSystem.finite_setOf_isExceptional (hS : IsSystem f t height) (l r : ℕ) :
    {p | p ∈ Flow.through 1 ∧ ∃ E : ℤ → G ⧸ f.range, IsWindowOf t l r E p ∧
      IsExceptional t l r E p}.Finite := by
  obtain ⟨T, hT⟩ := hS.exists_finset_window l r 1
  let K (e : (ℤ → G ⧸ f.range) × (ℤ → G ⧸ f.range)) := windowStab l r e.1 ⊓ windowStab l r e.2
  refine ((T ×ˢ T).finite_toSet.inter_of_left {e | IsCyclic (K e)} |>.biUnion fun e he ↦
    have : IsCyclic (K e) := he.2
    (finite_limitSet (K e)).prod (finite_limitSet (K e))).subset ?_
  rintro p ⟨hp, E, hE, E', hE', s, hs, hne⟩
  obtain ⟨D, hD, hED⟩ := hT E hE.isWindow hE.not_isCyclic ⟨_, hE.fst_mem, _, hE.snd_mem, hp⟩
  obtain ⟨D', hD', hED'⟩ := hT E' hE'.isWindow hE'.not_isCyclic ⟨_, hE'.fst_mem, _, hE'.snd_mem, hp⟩
  have hst {E D : ℤ → G ⧸ f.range} (h : ∀ s ∈ Set.Icc (-l : ℤ) r, E s = D s) :
      windowStab l r D = windowStab l r E :=
    Subgroup.ext fun x ↦ forall₂_congr fun j hj ↦ by rw [h j hj]
  have hK : K (D, D') = windowStab l r E ⊓ windowStab l r E' := by
    simp only [K, hst hED, hst hED']
  have hlim : Flow.limitSet (K (D, D')) = _ := hK ▸ Flow.limitSet_inf
    (hS.fg_windowStab hE.isWindow) (hS.fg_windowStab hE'.isWindow)
  refine Set.mem_biUnion (x := (D, D')) ⟨by simp [hD, hD'], ?_⟩ ?_
  · rw [Set.mem_ofPred_eq, hK]
    exact hS.isCyclic_inf hE.isWindow hE'.isWindow ⟨s, hs, hne.symm⟩
  · rw [hlim]
    exact ⟨⟨hE.fst_mem, hE'.fst_mem⟩, hE.snd_mem, hE'.snd_mem⟩

/-- An element that fixes an edge is conjugated into the edge group by the frame. If it fixes an
end, then its conjugate fixes the transferred end. -/
private lemma IsSystem.exists_conj (hS : IsSystem f t height) {h : G} {x : FreeGroup ι}
    (hx : f x • (h : G ⧸ f.range) = h) : ∃ y, f x = h * f y * h⁻¹ ∧
      ∀ ξ ξ', Transfer f h ξ ξ' → x • ξ = ξ → y • ξ' = ξ' := by
  obtain ⟨y, hy⟩ := QuotientGroup.eq.mp hx.symm
  have hxy : f x = h * f y * h⁻¹ := by simp [hy, mul_assoc]
  exact ⟨y, hxy, fun ξ ξ' hT hξ ↦ Transfer.unique hS.injective (hξ ▸ hT.smul hxy) hT⟩

private lemma IsSystem.exists_pow_mem_windowStab (hS : IsSystem f t height)
    (hE : IsTrajectoryOf t μ E p) {g : FreeGroup ι} (hg : g ≠ 1) (hgp : g • p = p) (n : ℕ) :
    ∃ k ≥ 1, g ^ k ∈ windowStab n n E ∧ g ^ k ≠ 1 ∧ g ^ k • p = p := by
  obtain ⟨k, hk, h⟩ := Flow.exists_pow_mem (hS.fg_windowStab (hE.isPath n)) (hE.mem_limitSet n).1 hg
    (congrArg Prod.fst hgp)
  exact ⟨k, hk, h, (pow_eq_one_iff_left (by omega)).not.mpr hg,
    MulAction.mem_stabilizer_iff.mp (pow_mem (MulAction.mem_stabilizer_iff.mpr hgp) k)⟩

/-- A periodic line can follow a second window at only finitely many places of its trajectory. -/
theorem IsSystem.finite_isExceptional (hS : IsSystem f t height) (hE : IsTrajectoryOf t μ E p)
    {g : FreeGroup ι} (hg : g ≠ 1) (hgp : g • p = p) (l r : ℕ) :
    {s : ℤ | ∃ (h : G) (p' : Flow ι × Flow ι), E s = h ∧ Transfer f h p.1 p'.1 ∧
      Transfer f h p.2 p'.2 ∧ IsExceptional t l r (shiftPath h s E) p'}.Finite := by
  by_contra hinf
  set A := {s : ℤ | _}
  -- Choose the frames so that the transferred lines pass through `1`.
  have hframe : ∀ s ∈ A, ∃ (h : G) (q : Flow ι × Flow ι), E s = h ∧ Transfer f h p.1 q.1 ∧
      q ∈ {p | p ∈ Flow.through 1 ∧ ∃ E : ℤ → G ⧸ f.range, IsWindowOf t l r E p ∧
        IsExceptional t l r E p} := by
    rintro s ⟨h, p', hs, h₁, h₂, hex⟩
    obtain ⟨-, v, hv⟩ := hE.transfer_mem hs h₁ h₂
    refine ⟨h * f v, v⁻¹ • p', ?_, h₁.trans (.apply f v h₁.isEnd.2), ?_, _,
      ((hE.shiftPath hS hs h₁ h₂).isWindowOf l r).smul v⁻¹, hex.smul v⁻¹⟩
    · rw [hs, QuotientGroup.eq]
      simp
    · exact Flow.mem_hull_smul.mpr (by rwa [inv_inv, mul_one])
  have : Nonempty (Flow ι × Flow ι) := ⟨p⟩
  choose! h q hs hT hq using hframe
  obtain ⟨s, hsS, s', hsS', hne, heq⟩ :=
    Set.Infinite.exists_ne_map_eq_of_mapsTo hinf hq (hS.finite_setOf_isExceptional l r)
  -- A power of `g` gives two nontrivial elements that fix the same end.
  obtain ⟨k, -, hk, hk1, hkp⟩ :=
    hS.exists_pow_mem_windowStab hE hg hgp (max s.natAbs s'.natAbs)
  obtain ⟨c, hc, hcq⟩ := hS.exists_conj (hs s hsS ▸ hk s ⟨by omega, by omega⟩)
  obtain ⟨c', hc', hcq'⟩ := hS.exists_conj (hs s' hsS' ▸ hk s' ⟨by omega, by omega⟩)
  have h1 := hcq _ _ (hT s hsS) (congrArg Prod.fst hkp)
  have h2 := hcq' _ _ (hT s' hsS') (congrArg Prod.fst hkp)
  have ne_one {h : G} {c : FreeGroup ι} (hc : f (g ^ k) = h * f c * h⁻¹) : c ≠ 1 := by
    rintro rfl
    exact hk1 (hS.injective (by simpa using hc))
  have hend := (hT s' hsS').isEnd.2
  rw [heq] at h1
  obtain ⟨a, ha, b, hb⟩ := Flow.exists_pow_mem (E := .zpowers c') (inferInstanceAs (IsMulFG _))
    (Flow.mem_limitSet_zpowers hend (ne_one hc') h2) (ne_one hc) h1
  have hca : c ^ a ≠ 1 := (pow_eq_one_iff_left (by omega)).not.mpr (ne_one hc)
  refine hS.not_commensurates (ne_one hc) (v := (h s')⁻¹ * h s) (m := b) (n := a) ?_ ?_
    (by omega) ?_
  · rw [map_mul, map_inv, hS.height_eq hE.isPath s' _ (hs s' hsS'),
      hS.height_eq hE.isPath s _ (hs s hsS), ← ofAdd_neg, ← ofAdd_add]
    intro h
    have : -s' + s = 0 := h
    omega
  · rintro rfl
    exact hca (by simpa using hb.symm)
  · have hcc : (h s')⁻¹ * h s * f c * ((h s')⁻¹ * h s)⁻¹ = f c' := by
      rw [← mul_right_inj (h s'), ← mul_left_inj (h s')⁻¹, ← hc', hc]
      group
    rw [← conj_zpow, hcc, zpow_natCast, ← map_pow, ← hb, map_zpow]

/-- Some power of the translation of a periodic line fixes the whole trajectory. -/
theorem IsSystem.exists_pow_mem_pathStab (hS : IsSystem f t height) (hE : IsTrajectoryOf t μ E p)
    {g : FreeGroup ι} (hg : g ≠ 1) (hgp : g • p = p) : ∃ n ≥ 1, g ^ n ∈ pathStab E := by
  obtain ⟨N, hN⟩ := ((hS.finite_isExceptional hE hg hgp 1 1).image Int.natAbs).bddAbove
  obtain ⟨k, hk1, hk, -, hkp⟩ := hS.exists_pow_mem_windowStab hE hg hgp (N + 1)
  -- Beyond `N` an element that fixes an edge and the line fixes the neighbouring edges.
  have key {s : ℤ} (hsN : N < s.natAbs) (hs : f (g ^ k) • E s = E s) :
      ∀ j ∈ Set.Icc (-1 : ℤ) 1, f (g ^ k) • E (s + j) = E (s + j) := by
    obtain ⟨h, hh⟩ := QuotientGroup.mk_surjective (E s)
    have hsI : s ∈ Set.Icc (-(s.natAbs : ℤ)) s.natAbs := ⟨by omega, by omega⟩
    obtain ⟨ξ, hξ⟩ := hS.exists_transfer (hE.isPath _) hsI hh.symm (hE.mem_limitSet _).1
    obtain ⟨ζ, hζ⟩ := hS.exists_transfer (hE.isPath _) hsI hh.symm (hE.mem_limitSet _).2
    obtain ⟨c, hc, hcq⟩ := hS.exists_conj (hh ▸ hs)
    have hw := ((hE.shiftPath hS (p' := (ξ, ζ)) hh.symm hξ hζ).isWindowOf 1 1).smul c
    rw [show c • (ξ, ζ) = (ξ, ζ) from Prod.ext (hcq _ _ hξ (congrArg Prod.fst hkp))
      (hcq _ _ hζ (congrArg Prod.snd hkp))] at hw
    by_contra! hne
    obtain ⟨j, hj, hne⟩ := hne
    refine hsN.not_ge (hN ⟨s, ⟨h, (ξ, ζ), hh.symm, hξ, hζ, _, hw, j, hj, fun h' ↦ hne ?_⟩, rfl⟩)
    rw [hc, mul_smul, mul_smul]
    exact (congrArg (h • ·) h').trans (smul_inv_smul h _)
  have hall (m : ℕ) : g ^ k ∈ windowStab (N + 1 + m) (N + 1 + m) E := by
    induction m with
    | zero => exact hk
    | succ m ih =>
      intro s hs
      simp only [Set.mem_Icc] at hs
      by_cases h : s.natAbs ≤ N + 1 + m
      · exact ih s ⟨by omega, by omega⟩
      · obtain ⟨j, hj, hj', hjs⟩ : ∃ j ∈ Set.Icc (-1 : ℤ) 1, N < (s - j).natAbs ∧
            (s - j).natAbs ≤ N + 1 + m := by
          rcases le_total 0 s with h0 | h0
          exacts [⟨1, by simp, by omega, by omega⟩, ⟨-1, by simp, by omega, by omega⟩]
        simpa using key hj' (ih (s - j) ⟨by omega, by omega⟩) j hj
  exact ⟨k, hk1, fun s ↦ hall s.natAbs s ⟨by omega, by omega⟩⟩

end Gersten
