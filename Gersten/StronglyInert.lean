module

public import Mathlib.GroupTheory.Rank
public import Mathlib.GroupTheory.DoubleCoset
public import Mathlib.Algebra.Group.Subgroup.Pointwise

/-!
# Reduced rank and strong inertia

This is Definition `pre:strong-inertia-definition` of the paper.
-/

@[expose] public section

open scoped Pointwise

namespace Gersten

open Classical in
/-- The reduced rank `max (rk G - 1) 0` of a finitely generated group. If `G` is not finitely
generated, the value is `0`. -/
noncomputable def reducedRank (G : Type*) [Group G] : ℕ :=
  if _ : Group.FG G then Group.rank G - 1 else 0

/-- A finitely generated subgroup `E` is strongly inert if, for every finitely generated `S`, the
reduced ranks of the intersections `E ∩ p⁻¹Sp`, one for each double coset `SpE`, add up to at most
the reduced rank of `S`. We bound every finite partial sum, so an infinite sum cannot pass as `0`. -/
def IsStronglyInert {P : Type*} [Group P] (E : Subgroup P) : Prop :=
  E.FG ∧ ∀ S : Subgroup P, S.FG → ∀ T : Finset P, Set.InjOn (DoubleCoset.mk S E) T →
    ∑ p ∈ T, reducedRank ↥(E ⊓ MulAut.conj p⁻¹ • S) ≤ reducedRank S

lemma reducedRank_congr {G H : Type*} [Group G] [Group H] (e : G ≃* H) :
    reducedRank G = reducedRank H := by
  unfold reducedRank
  by_cases h : Group.FG G
  · have h' : Group.FG H := IsMulFG.of_surjective e e.surjective
    simp [h, h', Group.rank_congr e]
  · have h' : ¬Group.FG H := fun _ ↦ h (IsMulFG.of_surjective e.symm e.symm.surjective)
    simp [h, h']

private lemma map_conj_smul {P Q : Type*} [Group P] [Group Q] (e : P ≃* Q) (S : Subgroup P)
    (p : P) : (MulAut.conj p • S).map e.toMonoidHom =
      MulAut.conj (e p) • S.map e.toMonoidHom := by
  ext x
  obtain ⟨x, rfl⟩ := e.surjective x
  simp [Subgroup.mem_pointwise_smul_iff_inv_smul_mem, ← map_inv, ← map_mul]

/-- Strong inertia passes through an isomorphism. -/
lemma IsStronglyInert.comap {P Q : Type*} [Group P] [Group Q] {E : Subgroup Q}
    (h : IsStronglyInert E) (e : P ≃* Q) : IsStronglyInert (E.comap e.toMonoidHom) := by
  classical
  have hE : (E.comap e.toMonoidHom).map e.toMonoidHom = E :=
    Subgroup.map_comap_eq_self_of_surjective e.surjective E
  refine ⟨?_, fun S _ T hT ↦ ?_⟩
  · have := h.1
    let f := ((Subgroup.equivMapOfInjective _ e.toMonoidHom e.injective).trans
      (MulEquiv.subgroupCongr hE)).symm
    exact IsMulFG.of_surjective f f.surjective
  · have key := h.2 (S.map e.toMonoidHom) inferInstance (T.image e) ?_
    · rw [Finset.sum_image e.injective.injOn] at key
      rw [reducedRank_congr (S.equivMapOfInjective e.toMonoidHom e.injective)]
      refine (Finset.sum_congr rfl fun p _ ↦ ?_).trans_le key
      refine reducedRank_congr ((Subgroup.equivMapOfInjective _ e.toMonoidHom e.injective).trans
        (MulEquiv.subgroupCongr ?_))
      rw [Subgroup.map_inf _ _ _ e.injective, map_conj_smul, map_inv, hE]
    · simp only [Finset.coe_image]
      rintro _ ⟨p, hp, rfl⟩ _ ⟨q, hq, rfl⟩ hpq
      obtain ⟨_, ⟨a, ha, rfl⟩, b, hb, hab⟩ := DoubleCoset.eq.mp hpq
      refine congrArg e (hT hp hq (DoubleCoset.eq.mpr ⟨a, ha, e.symm b, by simpa using hb, ?_⟩))
      apply e.injective
      simpa using hab

end Gersten
