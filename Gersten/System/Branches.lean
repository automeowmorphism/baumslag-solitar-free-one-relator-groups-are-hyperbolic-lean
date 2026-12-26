module

public import Gersten.System.Basic
import Mathlib.GroupTheory.FreeGroup.NielsenSchreier
import Mathlib.GroupTheory.FreeGroup.CyclicallyReduced

/-!
# Branch points of the hull of a limit set
-/

public section

open scoped Pointwise

namespace Gersten

variable {ι : Type*} [Finite ι] [DecidableEq ι] {K : Subgroup (FreeGroup ι)}
  {x y z : FreeGroup ι} {a : Letter ι}

omit [Finite ι] in
lemma branches_mono : Monotone (branches (ι := ι)) := fun _ _ h _ ⟨ξ, hξ, ha⟩ ↦
  ⟨ξ, Flow.limitSet_mono h hξ, ha⟩

/-- Conjugating the subgroup moves the vertex at which we look. -/
lemma mem_branches_conj : a ∈ branches (MulAut.conj x⁻¹ • K) ↔
    ∃ ξ ∈ Flow.limitSet K, ξ x = some a := by
  have : Flow.limitSet (MulAut.conj x⁻¹ • K) = x⁻¹ • Flow.limitSet K := Flow.limitSet_conj _ _
  simp only [branches, this, Set.mem_ofPred_eq]
  refine ⟨?_, fun ⟨ξ, hξ, h⟩ ↦ ⟨x⁻¹ • ξ, Set.smul_mem_smul_set hξ, by simpa using h⟩⟩
  rintro ⟨_, ⟨ξ, hξ, rfl⟩, h⟩
  exact ⟨ξ, hξ, by simpa using h⟩

/-- Seen from any other vertex, a branch point lies in the direction of a limit point. -/
lemma mem_branches_conj_of_dir (hx : 3 ≤ (branches (MulAut.conj x⁻¹ • K)).ncard)
    (h : dir z x = some a) : a ∈ branches (MulAut.conj z⁻¹ • K) := by
  obtain ⟨b, hb, hbz⟩ : ∃ b ∈ branches (MulAut.conj x⁻¹ • K), dir x z ≠ some b := by
    by_contra! hc
    have : (branches (MulAut.conj x⁻¹ • K)).Subsingleton := fun b hb c hc' ↦
      Option.some_injective _ ((hc b hb).symm.trans (hc c hc'))
    have := Set.ncard_le_one_iff_subsingleton.mpr this
    omega
  obtain ⟨ξ, hξ, hξb⟩ := mem_branches_conj.mp hb
  refine mem_branches_conj.mpr ⟨ξ, hξ, ?_⟩
  rw [Flow.apply_eq_dir (x := z) (v := x) ?_ (by rwa [hξb]), h]
  rintro rfl
  simp at h

omit [DecidableEq ι] in
lemma three_le_ncard {S : Set (Letter ι)} {a b c : Letter ι} (ha : a ∈ S) (hb : b ∈ S)
    (hc : c ∈ S) (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c) : 3 ≤ S.ncard := by
  rw [← Set.ncard_eq_three.mpr ⟨a, b, c, hab, hac, hbc, rfl⟩]
  exact Set.ncard_le_ncard (by grind) S.toFinite

omit [Finite ι] [DecidableEq ι] in
/-- A subgroup of a free group in which every element shares a power with `c` is cyclic. -/
private lemma isCyclic_of_pow {c : FreeGroup ι}
    (h : ∀ x ∈ K, ∃ (n : ℕ) (m : ℤ), n ≠ 0 ∧ x ^ n = c ^ m) : IsCyclic K := by
  have root {n : ℕ} (hn : n ≠ 0) {x y : FreeGroup ι} (hc : Commute (x ^ n) y) : Commute x y := by
    have : (y⁻¹ * x * y) ^ n = x ^ n := by
      rw [show y⁻¹ * x * y = y⁻¹ * x * y⁻¹⁻¹ by simp, conj_pow, mul_assoc, inv_inv, hc.eq]; simp
    have := pow_left_injective hn this
    exact (by nth_rw 2 [← this]; simp [mul_assoc] : x * y = y * x)
  have comm (x y : K) : Commute x y := by
    obtain ⟨n, m, hn, h₁⟩ := h x x.2
    obtain ⟨n', m', hn', h₂⟩ := h y y.2
    refine Subtype.ext (root hn (root hn' ?_).symm)
    rw [h₁, h₂]
    exact (Commute.refl c).zpow_zpow _ _
  have : Subsingleton (IsFreeGroup.Generators K) := by
    classical
    refine ⟨fun a b ↦ ?_⟩
    by_contra hab
    have := (comm (IsFreeGroup.of a) (IsFreeGroup.of b)).map (IsFreeGroup.toFreeGroup K)
    have := congrArg FreeGroup.toWord this.eq
    simp [IsFreeGroup.toFreeGroup, IsFreeGroup.of, FreeGroup.toWord_mul, FreeGroup.reduce.cons,
      hab, Ne.symm hab] at this
  exact isCyclic_of_surjective (IsFreeGroup.toFreeGroup K).symm
    (IsFreeGroup.toFreeGroup K).symm.surjective

/-- The limit set of a noncyclic subgroup contains an end that `c` does not fix. -/
lemma exists_smul_ne (hK : ¬IsCyclic K) {c : FreeGroup ι} (hc : c ≠ 1) (hcK : c ∈ K) :
    ∃ ξ ∈ Flow.limitSet K, c • ξ ≠ ξ := by
  by_contra! hfix
  refine hK (isCyclic_of_pow (c := c) fun x hx ↦ ?_)
  by_cases hx1 : x = 1
  · exact ⟨1, 0, one_ne_zero, by simp [hx1]⟩
  obtain ⟨p, q, hpq, hS⟩ := Set.ncard_eq_two.mp (Flow.ncard_setOf_smul_eq hc)
  have hsub : ∀ ξ ∈ Flow.limitSet K, ξ = p ∨ ξ = q := fun ξ hξ ↦ by
    have : ξ ∈ ({p, q} : Set (Flow ι)) := hS ▸ ⟨hξ.1, hfix ξ hξ⟩
    simpa using this
  have hmem : ∀ ξ ∈ ({p, q} : Set (Flow ι)), ξ ∈ Flow.limitSet K := fun ξ hξ ↦ by
    rw [← hS] at hξ
    exact Flow.limitSet_mono (by simpa using hcK) (Flow.mem_limitSet_zpowers hξ.1 hc hξ.2)
  have hp := hmem p (by simp)
  have hq := hmem q (by simp)
  have h2 : x ^ 2 • p = p := by
    rw [pow_two, mul_smul]
    rcases hsub _ (Flow.smul_mem_limitSet hx hp) with h | h
    · rw [h, h]
    · rw [h]
      refine (hsub _ (Flow.smul_mem_limitSet hx hq)).resolve_right fun h' ↦ hpq ?_
      exact smul_left_cancel x (h.trans h'.symm)
  have hx2 : x ^ 2 ≠ 1 := fun h ↦ hx1 (pow_left_injective two_ne_zero (by simpa using h))
  obtain ⟨n, hn, ⟨m, hm⟩⟩ := Flow.exists_pow_mem (E := .zpowers c) (inferInstanceAs (IsMulFG _))
    (Flow.mem_limitSet_zpowers hp.1 hc (hfix p hp)) hx2 h2
  exact ⟨2 * n, m, by omega, by rw [pow_mul]; exact hm.symm⟩

omit [Finite ι] in
/-- If three ends have no median vertex and `r` starts like `p` at a vertex between `p` and `q`,
then `r = p`. -/
private lemma eq_of_no_median {p q r : Flow ι} (hr : r.IsEnd)
    (hc : ∀ v, p v ≠ q v → p v ≠ r v → q v ≠ r v → False) {v : FreeGroup ι} (hv : p v ≠ q v)
    (hpr : p v = r v) : p = r := by
  have key n : p.ray v n = r.ray v n ∧ p (r.ray v n) = r (r.ray v n) ∧
      p (r.ray v n) ≠ q (r.ray v n) := by
    induction n with
    | zero => exact ⟨rfl, hpr, hv⟩
    | succ n ih =>
      obtain ⟨h1, h2, h3⟩ := ih
      set w := r.ray v n
      obtain ⟨a, ha⟩ := Option.ne_none_iff_exists'.mp (hr w)
      have hw : r.ray v (n + 1) = w * gen a := by rw [Flow.ray_succ, Flow.step, ha]; rfl
      have hq : q (w * gen a) = some a.bar := by
        by_contra h
        exact h3 (by rw [h2, ha, q.eq_some_iff.mpr h])
      have hp := p.eq_some_iff.mp (h2.trans ha)
      have hr' := r.eq_some_iff.mp ha
      rw [hw]
      refine ⟨by rw [Flow.ray_succ, h1, Flow.step, h2, ha]; rfl, ?_, hq ▸ hp⟩
      by_contra h
      exact hc _ (hq ▸ hp) h (hq ▸ hr'.symm)
  refine tendsto_nhds_unique (Flow.tendsto_ray p v) ?_
  simp only [(key _).1]
  exact Flow.tendsto_ray r v

omit [Finite ι] in
/-- Three different ends have a median vertex. -/
private lemma exists_median {p q r : Flow ι} (hr : r.IsEnd) (hpq : p ≠ q)
    (hpr : p ≠ r) (hqr : q ≠ r) : ∃ v, p v ≠ q v ∧ p v ≠ r v ∧ q v ≠ r v := by
  obtain ⟨v, hv⟩ : ∃ v, p v ≠ q v := by
    by_contra! h
    exact hpq (Flow.ext' h)
  by_contra hc
  push Not at hc
  by_cases h : p v = r v
  · exact hpr (eq_of_no_median hr (fun v h1 h2 h3 ↦ h3 (hc v h1 h2)) hv h)
  · exact hqr (eq_of_no_median hr (fun v h1 h2 h3 ↦ h2 (hc v h1.symm h3)) hv.symm (hc v hv h))

/-- The hull of a noncyclic subgroup `K` branches on the axis of each `c` in `K`, within a bounded
distance of `1` up to translation by powers of `c`. The bound depends only on `c`. -/
lemma exists_branches_near {c : FreeGroup ι} (hc : c ≠ 1) :
    ∃ D : ℕ, ∀ K : Subgroup (FreeGroup ι), ¬IsCyclic K → c ∈ K →
      ∃ x : FreeGroup ι, len 1 x ≤ D ∧ 3 ≤ (branches (MulAut.conj x⁻¹ • K)).ncard := by
  obtain ⟨D, hD⟩ := Flow.exists_len_le_of_mem_hull (E := .zpowers c) (inferInstanceAs (IsMulFG _))
  refine ⟨D, fun K hK hcK ↦ ?_⟩
  obtain ⟨p, q, hpq, hS⟩ := Set.ncard_eq_two.mp (Flow.ncard_setOf_smul_eq hc)
  have hmem : ∀ ξ ∈ ({p, q} : Set (Flow ι)), ξ ∈ Flow.limitSet (.zpowers c) := fun ξ hξ ↦ by
    rw [← hS] at hξ
    exact Flow.mem_limitSet_zpowers hξ.1 hc hξ.2
  have hp := hmem p (by simp)
  have hq := hmem q (by simp)
  have hle : Subgroup.zpowers c ≤ K := by simpa using hcK
  obtain ⟨ξ, hξ, hξc⟩ := exists_smul_ne hK hc hcK
  have hξS : ξ ∉ ({p, q} : Set (Flow ι)) := fun h ↦ hξc (hS ▸ h : ξ ∈ {ξ : Flow ι | _}).2
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff, not_or] at hξS
  obtain ⟨v, h1, h2, h3⟩ := exists_median hξ.1 hpq (Ne.symm hξS.1) (Ne.symm hξS.2)
  obtain ⟨e, he, hve⟩ := hD p (.inl hp) q (.inl hq) v (.inr h1)
  have heK := hle he
  refine ⟨e⁻¹ * v, by rwa [len_comm, ← len_mul_left e, mul_inv_cancel_left, mul_one], ?_⟩
  have hconj : MulAut.conj (e⁻¹ * v)⁻¹ • K = MulAut.conj v⁻¹ • K := by
    rw [mul_inv_rev, inv_inv, map_mul, mul_smul, Subgroup.conj_smul_eq_self_of_mem heK]
  rw [hconj]
  obtain ⟨a, ha⟩ := Option.ne_none_iff_exists'.mp (hp.1 v)
  obtain ⟨b, hb⟩ := Option.ne_none_iff_exists'.mp (hq.1 v)
  obtain ⟨d, hd⟩ := Option.ne_none_iff_exists'.mp (hξ.1 v)
  rw [ha, hb] at h1
  rw [ha, hd] at h2
  rw [hb, hd] at h3
  exact three_le_ncard (mem_branches_conj.mpr ⟨p, Flow.limitSet_mono hle hp, ha⟩)
    (mem_branches_conj.mpr ⟨q, Flow.limitSet_mono hle hq, hb⟩) (mem_branches_conj.mpr ⟨ξ, hξ, hd⟩)
    (by simpa using h1) (by simpa using h2) (by simpa using h3)

end Gersten
