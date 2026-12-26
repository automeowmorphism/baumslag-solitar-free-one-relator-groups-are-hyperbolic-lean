module

public import Gersten
import Gersten.Pre.Commensurator
import Mathlib.GroupTheory.HNNExtension

/-!
# Subgroups of Baumslag–Solitar groups

For nonzero `m` and `n`, the group `BS(m, n)` contains some `BS(1, k)` with `k ≠ 0`. If `m` or `n` is
`±1`, then `BS(m, n)` is such a group itself. Otherwise `aⁿ` commutes with the commutator `c` of `a` and
`t a t⁻¹`. By Britton's lemma no nontrivial power of `c` is a power of `a`, so `aⁿ` and `c` generate
`BS(1, 1)`.
-/

public section

open HNNExtension Multiplicative

namespace Gersten

/-- `G` has a subgroup isomorphic to `K` if and only if there is an injective homomorphism from `K` to
`G`. -/
theorem exists_subgroup_iff {G K : Type*} [Group G] [Group K] :
    (∃ H : Subgroup G, Nonempty (H ≃* K)) ↔ ∃ f : K →* G, Function.Injective f :=
  ⟨fun ⟨H, ⟨e⟩⟩ ↦ ⟨H.subtype.comp e.symm.toMonoidHom, H.subtype_injective.comp e.symm.injective⟩,
    fun ⟨f, hf⟩ ↦ ⟨f.range, ⟨(MonoidHom.ofInjective hf).symm⟩⟩⟩

variable {m n : ℤ}

private lemma zpow_injective (hm : m ≠ 0) :
    Function.Injective (zpowGroupHom m : Multiplicative ℤ →* Multiplicative ℤ) :=
  zpow_left_injective hm

/-- `BS(m, n)` as an HNN extension of `ℤ`. -/
private abbrev HNN (hm : m ≠ 0) (hn : n ≠ 0) : Type :=
  HNNExtension (Multiplicative ℤ) _ _
    ((MonoidHom.ofInjective (zpow_injective hm)).symm.trans (MonoidHom.ofInjective (zpow_injective hn)))

private lemma t_conj (hm : m ≠ 0) (hn : n ≠ 0) (x : Multiplicative ℤ) :
    (t : HNN hm hn) * of x ^ m * t⁻¹ = of x ^ n := by
  have h := equiv_eq_conj (φ := (MonoidHom.ofInjective (zpow_injective hm)).symm.trans
    (MonoidHom.ofInjective (zpow_injective hn))) (MonoidHom.ofInjective (zpow_injective hm) x)
  rw [MulEquiv.trans_apply, MulEquiv.symm_apply_apply] at h
  rw [← map_zpow, ← map_zpow]
  exact h.symm

/-- The map from `BS(m, n)` to the HNN extension. -/
private lemma exists_hom (hm : m ≠ 0) (hn : n ≠ 0) :
    ∃ f : BaumslagSolitar m n →* HNN hm hn, f (.of 0) = of (ofAdd 1) ∧ f (.of 1) = t := by
  have h : ∀ r ∈ ({.of 1 * .of 0 ^ m * (.of 1)⁻¹ * (.of 0 ^ n)⁻¹} : Set (FreeGroup (Fin 2))),
      FreeGroup.lift ![(of (ofAdd 1) : HNN hm hn), t] r = 1 := by
    rintro _ rfl
    simpa [mul_inv_eq_one] using t_conj hm hn (ofAdd 1)
  exact ⟨PresentedGroup.toGroup h, by simp, by simp⟩

private lemma notMem_range (hm : ¬IsUnit m) (x : Multiplicative ℤ) (hx : IsUnit x.toAdd) :
    x ∉ (zpowGroupHom m : Multiplicative ℤ →* Multiplicative ℤ).range := by
  rintro ⟨y, rfl⟩
  rw [zpowGroupHom_apply, toAdd_zpow, smul_eq_mul] at hx
  exact hm (isUnit_of_mul_isUnit_left hx)

/-- No nontrivial power of the commutator of `a` and `t a t⁻¹` lies in `⟨a⟩`. -/
private lemma pow_notMem_range (hm : m ≠ 0) (hn : n ≠ 0) (hm' : ¬IsUnit m) (hn' : ¬IsUnit n) {a c : HNN hm hn}
    (ha : a = of (ofAdd 1)) (hc : c = a * (t * a * t⁻¹) * a⁻¹ * (t * a * t⁻¹)⁻¹) {j : ℕ} (hj : j ≠ 0) :
    c ^ j ∉ (of : _ →* HNN hm hn).range := by
  intro h
  let L : List (ℤˣ × Multiplicative ℤ) :=
    [(1, ofAdd 1), (-1, ofAdd (-1)), (1, ofAdd (-1)), (-1, ofAdd 1)]
  have hL : ∀ p ∈ (List.replicate j L).flatten, p.2 ∉ toSubgroup
      (zpowGroupHom m : Multiplicative ℤ →* Multiplicative ℤ).range (zpowGroupHom n).range p.1 := by
    intro p hp
    obtain ⟨l, hl, hp⟩ := List.mem_flatten.mp hp
    obtain rfl := List.eq_of_mem_replicate hl
    simp only [L, List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with rfl | rfl | rfl | rfl
    · exact notMem_range hm' _ (by simp)
    · exact notMem_range hn' _ (by simp)
    · exact notMem_range hm' _ (by simp)
    · exact notMem_range hn' _ (by simp)
  let w : NormalWord.ReducedWord (Multiplicative ℤ) (zpowGroupHom m).range (zpowGroupHom n).range :=
    { head := ofAdd 1
      toList := (List.replicate j L).flatten
      chain := (List.pairwise_of_forall_mem_list fun p hp _ _ h ↦ (hL p hp h).elim).isChain }
  have hw : w.prod _ = c ^ j * a := by
    have h1 : (L.map fun x ↦ (t : HNN hm hn) ^ (x.1 : ℤ) * of x.2).prod = a⁻¹ * c * a := by
      simp only [L, hc, ha, List.map_cons, List.map_nil, List.prod_cons, List.prod_nil, ofAdd_neg, map_inv]
      simp [mul_assoc]
    rw [NormalWord.ReducedWord.prod, List.map_flatten, List.map_replicate, List.prod_flatten, List.map_replicate,
      List.prod_replicate, h1, ← ha]
    have := conj_pow (i := j) (a := a⁻¹) (b := c)
    rw [inv_inv] at this
    rw [this]
    group
  have ha' : a ∈ (of : _ →* HNN hm hn).range := ⟨_, ha.symm⟩
  have := HNNExtension.ReducedWord.toList_eq_nil_of_mem_of_range _ w (hw ▸ mul_mem h ha')
  simp [w, L, hj] at this

/-- For nonzero `m` and `n`, some `BS(1, k)` with `k ≠ 0` embeds in `BS(m, n)`. -/
theorem exists_baumslagSolitar_one (hm : m ≠ 0) (hn : n ≠ 0) :
    ∃ k : ℤ, k ≠ 0 ∧ ∃ f : BaumslagSolitar 1 k →* BaumslagSolitar m n, Function.Injective f := by
  obtain ⟨f, hfa, hft⟩ := exists_hom hm hn
  set a : BaumslagSolitar m n := .of 0
  set s : BaumslagSolitar m n := .of 1
  have hrel : s * a ^ m * s⁻¹ = a ^ n := by
    have := PresentedGroup.one_of_mem (Set.mem_singleton
      (.of 1 * .of 0 ^ m * (.of 1)⁻¹ * (.of 0 ^ n)⁻¹ : FreeGroup (Fin 2)))
    simpa [mul_inv_eq_one, a, s, PresentedGroup.of] using this
  have ha (k : ℤ) (h : a ^ k = 1) : k = 0 := by
    have := congrArg f h
    rw [map_zpow, hfa, ← map_zpow of, map_one f, ← map_one of] at this
    simpa using congrArg toAdd (of_injective _ this)
  have hs (j k : ℤ) (h : s ^ j = a ^ k) : j = 0 := by
    let g : BaumslagSolitar m n →* Multiplicative ℤ :=
      PresentedGroup.toGroup (f := ![1, ofAdd 1]) (by rintro _ rfl; simp)
    simpa [g, a, s] using congrArg g h
  by_cases hm' : IsUnit m
  · refine ⟨m * n, mul_ne_zero hm hn, exists_baumslagSolitar ha hs ?_⟩
    rw [mul_comm, zpow_mul, ← hrel, conj_zpow, ← zpow_mul, Int.isUnit_mul_self hm', zpow_one]
  by_cases hn' : IsUnit n
  · refine ⟨n * m, mul_ne_zero hn hm, exists_baumslagSolitar (t := s⁻¹) ha
      (fun j k h ↦ neg_eq_zero.mp (hs (-j) k (by rw [← h]; simp))) ?_⟩
    have h : s⁻¹ * a ^ n * s⁻¹⁻¹ = a ^ m := by rw [← hrel]; group
    rw [mul_comm, zpow_mul, ← h, conj_zpow, ← zpow_mul, Int.isUnit_mul_self hn', zpow_one]
  let b := s * a * s⁻¹
  let c := a * b * a⁻¹ * b⁻¹
  have hb : a ^ n = b ^ m := by rw [← hrel, conj_zpow]
  have hc : Commute c (a ^ n) := by
    have h1 : Commute a (a ^ n) := (Commute.refl a).zpow_right n
    have h2 : Commute b (a ^ n) := hb ▸ (Commute.refl b).zpow_right m
    exact ((h1.mul_left h2).mul_left h1.inv_left).mul_left h2.inv_left
  have hfc : f c = f a * (t * f a * t⁻¹) * (f a)⁻¹ * (t * f a * t⁻¹)⁻¹ := by
    simp only [c, b, map_mul, map_inv, hft]
  refine ⟨1, one_ne_zero, exists_baumslagSolitar (x := a ^ n) (t := c) (fun k h ↦ ?_) (fun j k h ↦ ?_)
    (by rw [hc.eq, mul_inv_cancel_right, zpow_one])⟩
  · exact (mul_eq_zero.mp (ha _ (by rw [zpow_mul, h]))).resolve_left hn
  · by_contra hj
    refine pow_notMem_range hm hn hm' hn' hfa hfc (Int.natAbs_ne_zero.mpr hj) ?_
    have h1 : f c ^ j ∈ (of : _ →* HNN hm hn).range := by
      rw [← map_zpow, h, map_zpow, map_zpow, hfa, ← map_zpow, ← map_zpow]
      exact ⟨_, rfl⟩
    rw [← zpow_natCast]
    obtain h2 | h2 := Int.natAbs_eq j
    · rwa [← h2]
    · rw [← inv_mem_iff, ← zpow_neg, ← h2]
      exact h1

end Gersten
