module

public import Gersten.External.Collins.Chain
public import Mathlib.Algebra.BigOperators.Finsupp.Basic
import Mathlib.LinearAlgebra.Finsupp.LinearCombination
import Mathlib.Order.WellFoundedSet

/-!
# Highest edges

A closed path bounds a combination of translates of `ρ`. The highest edges of a maximal translate do
not cancel, so the path passes them. Howie and Short use highest edges of discs in pictures in the
same way.
-/

public section

open QuotientGroup

namespace Gersten.Collins

variable {ι : Type} {r : FreeGroup ι} (Z : Subgroup (PresentedGroup {r}))

/-- The edges of the Cayley graph modulo `Z`. -/
abbrev Edge : Type := Quotient (rightRel Z) × ι

/-- The edge from `u` to `ua`. -/
abbrev edge (u : PresentedGroup {r}) (a : ι) : Edge Z := (⟦u⟧, a)

/-- The signed number of times that the path of `s` from `v` passes each edge. -/
@[expose] noncomputable def chain (v : PresentedGroup {r}) (s : FreeGroup ι) : Edge Z →₀ ℤ :=
  (hol (fun u a ↦ Multiplicative.ofAdd (Finsupp.single (edge Z u a) (1 : ℤ))) v s).toAdd

variable {Z} {v : PresentedGroup {r}}

lemma mk_eq_mk_iff {u w : PresentedGroup {r}} :
    (⟦u⟧ : Quotient (rightRel Z)) = ⟦w⟧ ↔ w * u⁻¹ ∈ Z := by
  rw [Quotient.eq, rightRel_apply]

@[simp] lemma chain_one : chain Z v 1 = 0 := by simp [chain]

@[simp] lemma chain_of (a : ι) : chain Z v (.of a) = .single (edge Z v a) 1 := by simp [chain]

lemma chain_mul (s t : FreeGroup ι) :
    chain Z v (s * t) = chain Z v s + chain Z (v * PresentedGroup.mk {r} s) t := by
  simp [chain, hol_mul]

lemma chain_inv (s : FreeGroup ι) :
    chain Z v s⁻¹ = -chain Z (v * (PresentedGroup.mk {r} s)⁻¹) s := by simp [chain, hol_inv]

lemma chain_smul {z : PresentedGroup {r}} (hz : z ∈ Z) (s : FreeGroup ι) :
    chain Z (z * v) s = chain Z v s := by
  rw [chain, chain, hol_smul fun u a ↦ ?_]
  have : edge Z (z * u) a = edge Z u a := Prod.ext (mk_eq_mk_iff.mpr (by simpa using hz)) rfl
  rw [this]

/-- If the label of each edge is the difference of the values of `b` at its ends, the labels along
a path add up to the difference of the values at its ends. -/
lemma sum_chain {K : Type} [AddCommGroup K] (b : PresentedGroup {r} → K) (δ : Edge Z → K)
    {S : Set ι} {s : FreeGroup ι} (hs : s ∈ Subgroup.closure (FreeGroup.of '' S))
    (h : ∀ u ∈ letterSubgroup r S, ∀ a ∈ S, δ (edge Z (v * u) a) = b (v * u * .of a) - b (v * u)) :
    (chain Z v s).sum (fun e n ↦ n • δ e) = b (v * PresentedGroup.mk {r} s) - b v := by
  let F : (Edge Z →₀ ℤ) →+ K := Finsupp.liftAddHom fun e ↦ (zmultiplesHom K) (δ e)
  have h1 : F (chain Z v s) =
      (hol (fun u a ↦ Multiplicative.ofAdd (δ (edge Z u a))) v s).toAdd := by
    rw [chain]
    have := map_hol (v := v) (lab := fun u a ↦ Multiplicative.ofAdd
      (Finsupp.single (edge Z u a) (1 : ℤ))) F.toMultiplicative s
    simpa [F] using congr(($this).toAdd)
  have h2 := hol_congr (v := v) (lab := fun u a ↦ Multiplicative.ofAdd (δ (edge Z u a)))
    (lab' := fun u a ↦ (Multiplicative.ofAdd (b u))⁻¹ * .ofAdd (b (u * .of a)))
    hs fun u hu a ha ↦ by rw [h u hu a ha, sub_eq_neg_add, ofAdd_add, ofAdd_neg]
  rw [h2, hol_gauge fun u ↦ Multiplicative.ofAdd (b u)] at h1
  calc _ = F (chain Z v s) := by simp [F, Finsupp.liftAddHom, Finsupp.sum]
    _ = _ := by simp [h1, sub_eq_neg_add]

lemma chain_apply (s : FreeGroup ι) (e : Edge Z) : chain Z v s e =
    (hol (fun u a ↦ Multiplicative.ofAdd (Finsupp.single (edge Z u a) (1 : ℤ) e)) v s).toAdd := by
  let F : (Edge Z →₀ ℤ) →+ ℤ := .mk' (fun f ↦ f e) fun _ _ ↦ rfl
  have h := map_hol (v := v) (lab := fun u a ↦ Multiplicative.ofAdd
    (Finsupp.single (edge Z u a) (1 : ℤ))) F.toMultiplicative s
  exact congrArg Multiplicative.toAdd h

/-- The path of a word in `S` that starts at `v` stays in `v⟨S⟩`. -/
lemma exists_of_chain_ne_zero {S : Set ι} {s : FreeGroup ι}
    (hs : s ∈ Subgroup.closure (FreeGroup.of '' S)) {e : Edge Z} (he : chain Z v s e ≠ 0) :
    e.2 ∈ S ∧ ∃ u ∈ letterSubgroup r S, e.1 = ⟦v * u⟧ := by
  by_contra hc
  refine he ?_
  rw [chain_apply, hol_congr (lab' := fun _ _ ↦ 1) hs fun u hu a ha ↦ ?_, hol_const_one]
  · simp
  · have : edge Z (v * u) a ≠ e := by
      rintro rfl
      exact hc ⟨ha, u, hu, rfl⟩
    simp [this]

/-- The chain of a word, one letter at a time. -/
lemma chain_mk (L : List (ι × Bool)) : chain Z v (.mk L) = ∑ i : Fin L.length,
    .single (edge Z (v * PresentedGroup.mk {r} (basePoint L i)) L[i].1) (cond L[i].2 1 (-1)) := by
  induction L generalizing v with
  | nil => simp [← FreeGroup.one_eq_mk]
  | cons a L ih =>
    have h : (FreeGroup.mk (a :: L) : FreeGroup ι) = .mk [a] * .mk L := by simp
    have hb (i : Fin L.length) : basePoint (a :: L) i.succ = .mk [a] * basePoint L i := by
      simp only [basePoint, FreeGroup.mul_mk, List.singleton_append]
      congr 1
      have : (a :: L)[i.succ] = L[i] := rfl
      rw [this]
      split <;> simp
    rw [h, chain_mul, ih]
    refine Eq.trans ?_ (Fin.sum_univ_succ (n := L.length) _).symm
    congr 1
    · obtain ⟨x, _ | _⟩ := a
      · have : (FreeGroup.mk [(x, false)] : FreeGroup ι) = (.of x)⁻¹ := rfl
        simp [this, chain_inv, basePoint]
      · have : (FreeGroup.mk [(x, true)] : FreeGroup ι) = .of x := rfl
        simp [this, basePoint, ← FreeGroup.one_eq_mk]
    · refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [hb, map_mul, mul_assoc]
      rfl

/-- The chain of the translate of `ρ` that starts at a vertex. -/
noncomputable def cell (ρ : FreeGroup ι) : Quotient (rightRel Z) → Edge Z →₀ ℤ :=
  Quotient.lift (fun k ↦ chain Z k ρ) fun k k' h ↦ by
    simpa using (chain_smul (v := k) (mk_eq_mk_iff.mp (Quotient.sound h)) ρ).symm

lemma chain_mem_span {ρ : FreeGroup ι} {q : ℕ} {Z : Subgroup (PresentedGroup {ρ ^ q})} {v}
    {w : FreeGroup ι} (hw : PresentedGroup.mk {ρ ^ q} w = 1) :
    chain Z v w ∈ Submodule.span ℤ (Set.range (cell (Z := Z) ρ)) := by
  have hpow (n : ℕ) (v) : chain Z v (ρ ^ n) ∈ Submodule.span ℤ (Set.range (cell (Z := Z) ρ)) := by
    induction n with
    | zero => simp
    | succ n ih =>
      rw [pow_succ, chain_mul]
      exact add_mem ih (Submodule.subset_span ⟨⟦_⟧, rfl⟩)
  rw [PresentedGroup.mk_eq_one_iff] at hw
  induction hw using Subgroup.closure_induction generalizing v with
  | mem x hx =>
    simp only [Group.mem_conjugatesOfSet_iff, Set.mem_singleton_iff, exists_eq_left,
      isConj_iff] at hx
    obtain ⟨c, rfl⟩ := hx
    have h1 : PresentedGroup.mk {ρ ^ q} (ρ ^ q) = 1 := PresentedGroup.one_of_mem rfl
    rw [chain_mul, chain_mul, chain_inv]
    simpa [h1, mul_assoc] using hpow q _
  | one => simp
  | mul s t hs ht ihs iht => exact chain_mul s t ▸ add_mem ihs iht
  | inv s hs ih => exact chain_inv s ▸ neg_mem ih

variable [DecidableEq ι]

/-- A closed path passes all highest edges of some translate of `ρ`. This also holds modulo a
subgroup `Z` without conjugates of elements of `P`. -/
theorem exists_peak {ρ : FreeGroup ι} {q : ℕ} {P : Set (PresentedGroup {ρ ^ q})}
    (hP : IsSelection ρ q P) : ∃ τ : ι → PresentedGroup {ρ ^ q},
    ∀ Z : Subgroup (PresentedGroup {ρ ^ q}), (∀ p ∈ P, ∀ k, k * p * k⁻¹ ∉ Z) →
      ∀ v w, PresentedGroup.mk {ρ ^ q} w = 1 → chain Z v w ≠ 0 →
        ∃ k, ∀ a ∈ ρ.toWord, chain Z v w (edge Z (k * τ a.1) a.1) ≠ 0 := by
  classical
  have hτ (a : ι) : ∃ t : PresentedGroup {ρ ^ q}, (∃ i ∈ ρ.toWord, i.1 = a) →
      ∃ j : Fin ρ.toWord.length, ρ.toWord[j].1 = a ∧ t = .mk _ (basePoint ρ.toWord j) ∧
        ∀ k : Fin ρ.toWord.length, k ≠ j → ρ.toWord[k].1 = a →
          t * (PresentedGroup.mk _ (basePoint ρ.toWord k))⁻¹ ∈ P := by
    by_cases h : ∃ i ∈ ρ.toWord, i.1 = a
    · obtain ⟨i, hi, rfl⟩ := h
      obtain ⟨n, hn, rfl⟩ := List.getElem_of_mem hi
      obtain ⟨j, hj, hj'⟩ := hP.exists_highest ⟨n, hn⟩
      exact ⟨_, fun _ ↦ ⟨j, hj, rfl, by simpa using hj'⟩⟩
    · exact ⟨1, fun h' ↦ (h h').elim⟩
  choose τ hτ using hτ
  refine ⟨τ, fun Z hZ v w hw hne ↦ ?_⟩
  obtain ⟨N, hN⟩ := Finsupp.mem_span_range_iff_exists_finsupp.mp
    (chain_mem_span (Z := Z) (v := v) hw)
  let R (x y : Quotient (rightRel Z)) : Prop := ∃ k, ∃ p ∈ P, y = ⟦k⟧ ∧ x = ⟦k * p⟧
  have hirr (k) (p) (hp : p ∈ P) : (⟦k⟧ : Quotient (rightRel Z)) ≠ ⟦k * p⟧ := fun h ↦
    hZ p hp k (mk_eq_mk_iff.mp h)
  have hR : IsStrictOrder _ R :=
    { irrefl := by
        rintro _ ⟨k, p, hp, rfl, h⟩
        exact hirr k p hp h
      trans := by
        rintro _ _ _ ⟨k, p, hp, h, rfl⟩ ⟨k', p', hp', rfl, h'⟩
        refine ⟨k', p' * p, hP.mul_mem _ hp' _ hp, rfl, ?_⟩
        rw [h', mk_eq_mk_iff] at h
        rw [mk_eq_mk_iff]
        simpa [mul_assoc] using inv_mem h }
  have hN0 : (N.support : Set (Quotient (rightRel Z))).Nonempty := by
    rw [Finset.coe_nonempty, Finsupp.support_nonempty_iff]
    rintro rfl
    exact hne (by simp [← hN])
  obtain ⟨⟨x, hx⟩, -, hmax⟩ := (Set.Finite.wellFoundedOn (r := R)
    N.support.finite_toSet).has_min Set.univ ⟨⟨_, hN0.some_mem⟩, trivial⟩
  obtain ⟨k, rfl⟩ := Quotient.exists_rep x
  refine ⟨k, fun a ha ↦ ?_⟩
  obtain ⟨j, hj, hjτ, hjP⟩ := hτ a.1 ⟨a, ha, rfl⟩
  have hmk (u w g : PresentedGroup {ρ ^ q}) : (⟦u * g⟧ : Quotient (rightRel Z)) = ⟦w⟧ ↔
      (⟦u⟧ : Quotient (rightRel Z)) = ⟦w * g⁻¹⟧ := by simp [mk_eq_mk_iff, mul_assoc]
  have hcell (x) (hx : x ∈ N.support) : cell ρ x (edge Z (k * τ a.1) a.1) =
      if x = ⟦k⟧ then cond ρ.toWord[j].2 (1 : ℤ) (-1) else 0 := by
    obtain ⟨k', rfl⟩ := Quotient.exists_rep x
    have hterm (i : Fin ρ.toWord.length) : (Finsupp.single (edge Z
        (k' * PresentedGroup.mk _ (basePoint ρ.toWord i)) ρ.toWord[i].1)
        (cond ρ.toWord[i].2 (1 : ℤ) (-1))) (edge Z (k * τ a.1) a.1) =
        if i = j then if (⟦k'⟧ : Quotient (rightRel Z)) = ⟦k⟧ then
          cond ρ.toWord[j].2 (1 : ℤ) (-1) else 0 else 0 := by
      simp only [Finsupp.single_apply, eq_comm (a := edge Z (k * τ a.1) a.1)]
      by_cases hij : i = j
      · subst hij
        simp only [Prod.ext_iff, hmk, hjτ, hj, mul_inv_cancel_right, and_true, ite_true]
      · rw [ite_eq_right hij, ite_eq_right]
        intro h
        rw [Prod.ext_iff, hmk, mul_assoc] at h
        exact hmax ⟨_, hx⟩ trivial ⟨k, _, hjP i hij h.2, rfl, h.1⟩
    calc cell ρ ⟦k'⟧ (edge Z (k * τ a.1) a.1) = chain Z k' (.mk ρ.toWord) _ := by
          rw [FreeGroup.mk_toWord]; rfl
      _ = _ := by simp only [chain_mk, sum_apply, hterm, Finset.sum_ite_eq',
        Finset.mem_univ, ite_true]
  rw [← hN, Finsupp.sum_apply, Finsupp.sum, Finset.sum_congr rfl fun x hx ↦ by
    rw [smul_apply, hcell x hx, smul_ite, smul_zero], Finset.sum_ite_eq',
    ite_eq_left (Finset.mem_coe.mp hx)]
  have := Finsupp.mem_support_iff.mp hx
  cases ρ.toWord[j].2 <;> simpa using this

end Gersten.Collins
