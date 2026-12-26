module

public import Gersten.External.Collins.Component
public import Gersten.External.Collins.Peak
import Gersten.Magnus.Basis
import TauCeti.GroupTheory.FreeGroup.ProperPower.Basic

/-!
# Chains of special paths

A path whose chain vanishes does not move the function values that a chain can see. We apply this to
elements of infinite order and to paths in components, and we describe the chain of a fixed word.
-/

public section

open QuotientGroup

namespace Gersten.Collins

variable {ι : Type} {r : FreeGroup ι} {Z : Subgroup (PresentedGroup {r})} {v : PresentedGroup {r}}

lemma mk_mem {S : Set ι} {s : FreeGroup ι} (hs : s ∈ Subgroup.closure (FreeGroup.of '' S)) :
    PresentedGroup.mk {r} s ∈ letterSubgroup r S := by
  rw [letterSubgroup_eq_map]
  exact Subgroup.mem_map_of_mem _ hs

lemma exists_mk {S : Set ι} {g : PresentedGroup {r}} (hg : g ∈ letterSubgroup r S) :
    ∃ s ∈ Subgroup.closure (FreeGroup.of '' S), PresentedGroup.mk {r} s = g := by
  rwa [letterSubgroup_eq_map] at hg

/-- The change of `b` along the edges modulo `Z`. -/
lemma exists_lift {K : Type} [AddCommGroup K] (b : PresentedGroup {r} → K)
    (hb : ∀ z ∈ Z, ∀ u a, b (z * u * .of a) - b (z * u) = b (u * .of a) - b u) :
    ∃ δ : Edge Z → K, ∀ u a, δ (edge Z u a) = b (u * .of a) - b u := by
  refine ⟨fun e ↦ Quotient.lift (fun u ↦ b (u * .of e.2) - b u) (fun u u' h ↦ ?_) e.1,
    fun u a ↦ rfl⟩
  simpa using (hb _ (mk_eq_mk_iff.mp (Quotient.sound h)) u e.2).symm

lemma eq_of_chain_eq_zero {K : Type} [AddCommGroup K] (b : PresentedGroup {r} → K)
    (hb : ∀ z ∈ Z, ∀ u a, b (z * u * .of a) - b (z * u) = b (u * .of a) - b u) {s : FreeGroup ι}
    (h : chain Z v s = 0) : b (v * PresentedGroup.mk {r} s) = b v := by
  obtain ⟨δ, hδ⟩ := exists_lift b hb
  have := sum_chain (v := v) (s := s) b δ (S := .univ)
    (by simp [Set.image_univ, FreeGroup.closure_range_of]) fun u _ a _ ↦ hδ _ _
  rw [h, Finsupp.sum_zero_index] at this
  exact (sub_eq_zero.mp this.symm)

lemma chain_bot_ne_zero {s : FreeGroup ι} (hs : PresentedGroup.mk {r} s ≠ 1) :
    chain ⊥ v s ≠ 0 := by
  classical
  intro h
  have := eq_of_chain_eq_zero (fun u ↦ if u = v then (1 : ℤ) else 0)
    (by simp +contextual) h
  simp [hs] at this

open scoped IsMulCommutative in
/-- The path to `h` is not trivial modulo the powers of `h`. -/
lemma chain_zpowers_ne_zero {s : FreeGroup ι} {h : PresentedGroup {r}}
    (hsh : PresentedGroup.mk {r} s = h) (hs : h ≠ 1) : chain (.zpowers h) 1 s ≠ 0 := by
  subst hsh
  intro h
  set z := PresentedGroup.mk {r} s
  let o (u : PresentedGroup {r}) : PresentedGroup {r} :=
    (⟦u⟧ : Quotient (rightRel (Subgroup.zpowers z))).out
  have ho (u) : u * (o u)⁻¹ ∈ Subgroup.zpowers z := mk_eq_mk_iff.mp (Quotient.out_eq _)
  let b (u : PresentedGroup {r}) : Additive (Subgroup.zpowers z) := .ofMul ⟨u * (o u)⁻¹, ho u⟩
  have hoz (y) (hy : y ∈ Subgroup.zpowers z) (u) : o (y * u) = o u := by
    have : (⟦y * u⟧ : Quotient (rightRel (Subgroup.zpowers z))) = ⟦u⟧ :=
      mk_eq_mk_iff.mpr (by simpa using hy)
    simp only [o, this]
  have hbz (y) (hy : y ∈ Subgroup.zpowers z) (u) : b (y * u) = .ofMul ⟨y, hy⟩ + b u := by
    simp only [b, hoz y hy, ← ofMul_mul]
    congr 1
    ext
    simp [mul_assoc]
  have := eq_of_chain_eq_zero b (fun y hy u a ↦ by
    rw [mul_assoc, hbz y hy, hbz y hy, add_sub_add_left_eq_sub]) h
  rw [one_mul, ← mul_one (PresentedGroup.mk {r} s), hbz z (Subgroup.mem_zpowers z),
    add_eq_right] at this
  exact hs congr(($(this).toMul : PresentedGroup {r}))

/-- The path in a component only has edges of this component. -/
lemma Rel.exists_chain {S : Set ι} {H : Subgroup (PresentedGroup {r})} {w u x : PresentedGroup {r}}
    {c : ι} (h : Rel S H w c u x) (Z : Subgroup (PresentedGroup {r})) :
    ∃ s ∈ Subgroup.closure (FreeGroup.of '' S), x = u * PresentedGroup.mk {r} s ∧
      ∀ e, chain Z u s e ≠ 0 → ∃ y a, Rel S H w c u y ∧ a ∈ S ∧ ¬IsCut H w c y a ∧
        e = edge Z y a := by
  obtain ⟨s, hs, hx, hl⟩ := h.exists_word
  refine ⟨s, hs, hx, fun e he ↦ ?_⟩
  by_contra! hc
  refine he ?_
  rw [chain_apply, hl _ _ fun _ _ ↦ 1, hol_const_one, toAdd_one]
  intro y a hy ha hcut
  simp [(hc y a hy ha hcut).symm]

/-- The closed path that goes along `s`, `κ`, back along `t` and back along `κ`. -/
lemma chain_closed {s t κ : FreeGroup ι} (h : PresentedGroup.mk {r} s * PresentedGroup.mk {r} κ =
    PresentedGroup.mk {r} κ * PresentedGroup.mk {r} t) :
    PresentedGroup.mk {r} (s * κ * t⁻¹ * κ⁻¹) = 1 ∧ chain Z 1 (s * κ * t⁻¹ * κ⁻¹) =
      chain Z 1 s + chain Z (PresentedGroup.mk {r} s) κ - chain Z (PresentedGroup.mk {r} κ) t -
        chain Z 1 κ := by
  constructor
  · simp [h]
  · simp [chain_mul, chain_inv, h, sub_eq_add_neg]

/-- The ends of the edge from `y` to `ya`. -/
abbrev ends (y : PresentedGroup {r}) (a : ι) : Set (PresentedGroup {r}) := {y, y * .of a}

section Free

variable [DecidableEq ι] {S : Set ι}

lemma eq_of_mk_eq (hr : FreeGroup.IsCyclicallyReduced r.toWord) (hS : Omits S r) {s t : FreeGroup ι}
    (hs : s ∈ Subgroup.closure (FreeGroup.of '' S)) (ht : t ∈ Subgroup.closure (FreeGroup.of '' S))
    (h : PresentedGroup.mk {r} s = PresentedGroup.mk {r} t) : s = t :=
  eq_of_mul_inv_eq_one (eq_one_of_mk_eq_one hr hS (mul_mem hs (inv_mem ht)) (by simp [h]))

lemma zpow_injective (hr : FreeGroup.IsCyclicallyReduced r.toWord) (hS : Omits S r)
    {h : PresentedGroup {r}} (hh : h ∈ letterSubgroup r S) (h1 : h ≠ 1) :
    Function.Injective fun n : ℤ ↦ h ^ n := by
  obtain ⟨s, hs, rfl⟩ := exists_mk hh
  intro m n hmn
  have := eq_of_mk_eq hr hS (zpow_mem hs m) (zpow_mem hs n) (by simpa using hmn)
  exact IsMulTorsionFree.zpow_right_injective (by rintro rfl; exact h1 (map_one _)) this

/-- The vertex after `i` letters of `κ`. -/
@[expose] def vertex (r κ : FreeGroup ι) (i : ℕ) : PresentedGroup {r} :=
  .mk _ (.mk (κ.toWord.take i))

@[simp] lemma vertex_zero (κ : FreeGroup ι) : vertex r κ 0 = 1 := by
  simp [vertex, ← FreeGroup.one_eq_mk]

@[simp] lemma vertex_norm (κ : FreeGroup ι) : vertex r κ κ.norm = PresentedGroup.mk {r} κ := by
  simp [vertex, FreeGroup.norm, FreeGroup.mk_toWord]

lemma exists_norm_le (κ : FreeGroup ι) (p n : ℕ) : ∃ w : FreeGroup ι, w.norm ≤ n ∧
    vertex r κ (p + n) = vertex r κ p * PresentedGroup.mk {r} w := by
  refine ⟨.mk ((κ.toWord.drop p).take n), FreeGroup.norm_mk_le.trans (by simp), ?_⟩
  rw [vertex, vertex, ← map_mul, FreeGroup.mul_mk, List.take_add]

/-- The path of `κ` only passes edges between consecutive vertices. -/
lemma exists_vertex {κ : FreeGroup ι} {y : PresentedGroup {r}} {a : ι}
    (h : chain ⊥ v κ (edge ⊥ y a) ≠ 0) :
    ∃ i < κ.norm, v * vertex r κ i ∈ ends y a ∧ v * vertex r κ (i + 1) ∈ ends y a := by
  rw [← κ.mk_toWord, chain_mk, sum_apply] at h
  obtain ⟨i, -, hi⟩ := Finset.exists_ne_zero_of_sum_ne_zero h
  have hi' : edge ⊥ (v * PresentedGroup.mk {r} (basePoint κ.toWord i)) κ.toWord[i].1 =
      edge ⊥ y a := by
    by_contra hne
    exact hi (Finsupp.single_eq_of_ne' hne)
  rw [Prod.ext_iff, mk_eq_mk_iff, Subgroup.mem_bot, mul_inv_eq_one] at hi'
  obtain ⟨rfl, rfl⟩ := hi'
  refine ⟨i, i.2, ?_⟩
  have hstep : vertex r κ (i + 1) = vertex r κ i * PresentedGroup.mk {r} (.mk [κ.toWord[i]]) := by
    rw [vertex, vertex, ← map_mul, FreeGroup.mul_mk, List.take_add_one]
    simp
  obtain ⟨x, hx⟩ : ∃ x, κ.toWord[i] = x := ⟨_, rfl⟩
  obtain ⟨b, _ | _⟩ := x
  · have hb : (FreeGroup.mk [(b, false)] : FreeGroup ι) = (.of b)⁻¹ := rfl
    have h1 : PresentedGroup.mk {r} (basePoint κ.toWord i) = vertex r κ (i + 1) := by
      simp only [basePoint, hx, vertex]
      rfl
    rw [h1, hx]
    simp [hstep, hx, hb, PresentedGroup.of, mul_assoc]
  · have hb : (FreeGroup.mk [(b, true)] : FreeGroup ι) = .of b := rfl
    have h1 : PresentedGroup.mk {r} (basePoint κ.toWord i) = vertex r κ i := by
      simp only [basePoint, hx, vertex]
      rfl
    rw [h1, hx]
    simp [hstep, hx, hb, PresentedGroup.of, mul_assoc]

end Free

end Gersten.Collins
