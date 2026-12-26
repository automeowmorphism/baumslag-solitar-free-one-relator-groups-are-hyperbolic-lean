module

public import Gersten.External.Collins.Crossing
import Gersten.Relator
import Mathlib.Order.WellFounded

/-!
# The second theorem of Collins

If `⟨S⟩` and `⟨T⟩` omit different letters and `g ∉ ⟨S⟩⟨T⟩`, then `⟨S⟩ ∩ g⟨T⟩g⁻¹` is cyclic.
-/

public section

open scoped Pointwise

namespace Gersten.Collins

variable {ι : Type} [DecidableEq ι] {ρ : FreeGroup ι} {q : ℕ} {P : Set (PresentedGroup {ρ ^ q})}
  {S T : Set ι}

lemma exists_hasPeaks (hP : IsSelection ρ q P) (hST : OmitDistinct ρ S T) :
    ∃ a c x y, a ∉ S ∧ c ∉ T ∧ HasPeaks P c a x y := by
  obtain ⟨i, hi, j, hj, -, hiS, hjT⟩ := hST
  obtain ⟨τ, hτ⟩ := exists_peak hP
  refine ⟨i.1, j.1, τ j.1, τ i.1, hiS, hjT, fun Z hZ w hw hne ↦ ?_⟩
  obtain ⟨k, hk⟩ := hτ Z hZ 1 w hw hne
  exact ⟨k, hk j hj, hk i hi⟩

lemma isCyclicallyReduced_relator (hρ : FreeGroup.IsCyclicallyReduced ρ.toWord) (q : ℕ) :
    FreeGroup.IsCyclicallyReduced (ρ ^ q).toWord := by
  rw [toWord_pow hρ]
  exact hρ.flatten_replicate q

lemma OmitDistinct.omits (hST : OmitDistinct ρ S T) (hq : q ≠ 0)
    (hρ : FreeGroup.IsCyclicallyReduced ρ.toWord) : Omits S (ρ ^ q) := by
  obtain ⟨i, hi, -, -, -, hiS, -⟩ := hST
  refine ⟨i.1, List.mem_map_of_mem ?_, hiS⟩
  simp [toWord_pow hρ, hq, hi]

/-- The case that `g` is represented by a word of minimal length in the double coset. -/
lemma isCyclic_of_forall_norm_le (hq : q ≠ 0) (hρ : FreeGroup.IsCyclicallyReduced ρ.toWord)
    (hP : IsSelection ρ q P) (hST : OmitDistinct ρ S T) (hred : IsReducing ρ q P S T)
    {κ : FreeGroup ι} (hκ : PresentedGroup.mk {ρ ^ q} κ ∉
      (letterSubgroup (ρ ^ q) S : Set (PresentedGroup {ρ ^ q})) * letterSubgroup (ρ ^ q) T)
    (hmin : ∀ w : FreeGroup ι, (∃ u ∈ letterSubgroup (ρ ^ q) S, ∃ v ∈ letterSubgroup (ρ ^ q) T,
      PresentedGroup.mk {ρ ^ q} w = u * PresentedGroup.mk {ρ ^ q} κ * v) → κ.norm ≤ w.norm) :
    IsCyclic ↥(letterSubgroup (ρ ^ q) S ⊓
      MulAut.conj (PresentedGroup.mk {ρ ^ q} κ) • letterSubgroup (ρ ^ q) T) := by
  by_contra hnc
  set H := letterSubgroup (ρ ^ q) S ⊓
    MulAut.conj (PresentedGroup.mk {ρ ^ q} κ) • letterSubgroup (ρ ^ q) T
  have hdisj : ∀ u ∈ letterSubgroup (ρ ^ q) S, ∀ v ∈ letterSubgroup (ρ ^ q) T,
      u ≠ PresentedGroup.mk {ρ ^ q} κ * v := fun u hu v hv h ↦
    hκ (Set.mem_mul.mpr ⟨u, hu, v⁻¹, inv_mem hv, by simp [h]⟩)
  obtain ⟨h₀, h₀H, hne, hh⟩ : ∃ h₀ ∈ H, h₀ ≠ 1 ∧ ∀ n : ℤ, n ≠ 0 → ∀ k, k⁻¹ * h₀ ^ n * k ∉ P := by
    by_contra! h
    exact hκ (hred _ H le_rfl hnc h).1
  obtain ⟨a, c, x, y, ha, hc, hpeak⟩ := exists_hasPeaks hP hST
  obtain ⟨hhS, hhT⟩ := mem_inf_conj.mp h₀H
  obtain ⟨hcS, haT, k₀, hx, hy, s₀, hs₀, hs₀', hs₀c⟩ :=
    exists_crossing hpeak hP.one_notMem ha hc hdisj hhS hhT hne hh
  have hpeak' : HasPeaks P c a (k₀ * x) (k₀ * y) := fun Z hZ w hw hne ↦ by
    obtain ⟨k, hk⟩ := hpeak Z hZ w hw hne
    exact ⟨k * k₀⁻¹, by simpa [mul_assoc] using hk⟩
  refine hnc (isCyclic_of_cut inf_le_left h₀H (fun h hh h1h ↦ ?_) hs₀ hs₀' hs₀c)
  by_contra hne
  obtain ⟨hhS, hhT⟩ := mem_inf_conj.mp hh
  obtain ⟨n, hn⟩ := exists_zpow hpeak' hP.one_notMem ha hc hdisj hmin hcS haT hx hy hhS hhT
    (zpow_injective (isCyclicallyReduced_relator hρ q) (hST.omits hq hρ) hhS hne)
  have hrel : Rel S H (k₀ * x) c 1 (h ^ n) := by
    have := (zpow_mem (mem_stab.mpr ⟨hh, by simpa using h1h⟩ : h ∈ stab S H (k₀ * x) c 1) n).2
    simpa using this
  obtain ⟨s, hs, hsn, hsc⟩ := hrel.exists_chain ⊥
  obtain ⟨k, hkx, hky, hks⟩ := hn s hs (by simpa using hsn.symm)
  obtain ⟨u, b, -, -, hcut, he⟩ := hsc _ hks
  rw [Prod.ext_iff, mk_eq_mk_iff, Subgroup.mem_bot, mul_inv_eq_one] at he
  obtain ⟨rfl, rfl⟩ := he
  refine hcut ⟨rfl, mem_inf_conj.mpr ⟨mul_mem hkx (inv_mem hx), ?_⟩⟩
  simpa [mul_assoc] using mul_mem hky (inv_mem hy)

/-- The second theorem of Collins, under the hypotheses of the induction. -/
theorem isCyclic_inf_conj (hq : q ≠ 0) (hρ : FreeGroup.IsCyclicallyReduced ρ.toWord)
    (hP : IsSelection ρ q P) (hST : OmitDistinct ρ S T) (hred : IsReducing ρ q P S T)
    {g : PresentedGroup {ρ ^ q}}
    (hg : g ∉ (letterSubgroup (ρ ^ q) S : Set (PresentedGroup {ρ ^ q})) *
      letterSubgroup (ρ ^ q) T) :
    IsCyclic ↥(letterSubgroup (ρ ^ q) S ⊓ MulAut.conj g • letterSubgroup (ρ ^ q) T) := by
  let W : Set (FreeGroup ι) := {w | ∃ u ∈ letterSubgroup (ρ ^ q) S,
    ∃ v ∈ letterSubgroup (ρ ^ q) T, PresentedGroup.mk {ρ ^ q} w = u * g * v}
  have hW : W.Nonempty := by
    obtain ⟨w, hw⟩ := PresentedGroup.mk_surjective {ρ ^ q} g
    exact ⟨w, 1, one_mem _, 1, one_mem _, by simpa using hw⟩
  obtain ⟨κ, ⟨u, hu, v, hv, hκ⟩, hmin⟩ := exists_minimalFor_of_wellFoundedLT (· ∈ W)
    FreeGroup.norm hW
  have hcyc := isCyclic_of_forall_norm_le hq hρ hP hST hred (κ := κ) (fun h ↦ ?_) fun w hw ↦ ?_
  · obtain ⟨z, hz⟩ := (Subgroup.isCyclic_iff_exists_zpowers_eq _).mp hcyc
    refine Subgroup.isCyclic_of_le (H' := .zpowers (u⁻¹ * z * u)) fun h hh ↦ ?_
    obtain ⟨hhS, hhT⟩ := mem_inf_conj.mp hh
    have : u * h * u⁻¹ ∈ Subgroup.zpowers z := by
      rw [hz, mem_inf_conj, hκ]
      refine ⟨mul_mem (mul_mem hu hhS) (inv_mem hu), ?_⟩
      simpa [mul_assoc] using mul_mem (mul_mem (inv_mem hv) hhT) hv
    simpa [mul_assoc] using mem_zpowers_conj
      (g := u) (Subgroup.mem_zpowers (u⁻¹ * z * u)) this
  · obtain ⟨u', hu', v', hv', h⟩ := Set.mem_mul.mp h
    refine hg (Set.mem_mul.mpr ⟨u⁻¹ * u', mul_mem (inv_mem hu) hu', v' * v⁻¹,
      mul_mem hv' (inv_mem hv), ?_⟩)
    rw [mul_assoc, ← mul_assoc u', h, hκ]
    simp [mul_assoc]
  · obtain ⟨u', hu', v', hv', h⟩ := hw
    have hwW : w ∈ W := ⟨u' * u, mul_mem hu' hu, v * v', mul_mem hv hv', by
      rw [h, hκ]
      simp [mul_assoc]⟩
    exact (le_total _ _).elim id (hmin hwW)

end Gersten.Collins
