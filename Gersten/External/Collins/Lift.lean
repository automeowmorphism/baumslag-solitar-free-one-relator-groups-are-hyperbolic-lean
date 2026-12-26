module

public import Gersten.External.Collins.Splitting
public import Gersten.External.Collins.Weight
import Mathlib.Tactic.Group
import TauCeti.GroupTheory.FreeGroup.Reduce

/-!
# The relator of the vertex group

For a weight of height zero on the relator we replace each letter `x` that starts at height `j` by
`x_j`. The new word has the same length, and more letters if the weight is separating.
-/

public section

open FreeGroup

namespace Gersten.Collins

variable {ι : Type} {m : ι → ℤ} {y : ι} {lo hi : ι → ℤ}

/-- `L` is the word `w`, where each letter also records the height at which it starts. -/
structure IsLift (m : ι → ℤ) (w : List (ι × Bool)) (L : List (Layer y lo hi × Bool)) : Prop where
  length_eq : L.length = w.length
  getElem_eq : ∀ i (h : i < w.length) (h' : i < L.length),
    L[i].1.1 = (w[i].1, (height m (basePoint w ⟨i, h⟩)).toAdd) ∧ L[i].2 = w[i].2

/-- Every word has a lift, and we can choose the bounds such that they are reached. -/
theorem exists_isLift (m : ι → ℤ) {w : List (ι × Bool)} (hy : ∀ a ∈ w, a.1 ≠ y) :
    ∃ (lo hi : ι → ℤ) (L : List (Layer y lo hi × Bool)), (∀ x, lo x ≤ hi x) ∧ IsLift m w L ∧
      ∀ a ∈ w, (∃ b ∈ L, b.1.1 = (a.1, lo a.1)) ∧ ∃ b ∈ L, b.1.1 = (a.1, hi a.1) := by
  let h (i : Fin w.length) : ℤ := (height m (basePoint w i)).toAdd
  have key (x : ι) : ∃ a b : ℤ, a ≤ b ∧ (∀ i : Fin w.length, w[i].1 = x → a ≤ h i ∧ h i ≤ b) ∧
      ((∃ i : Fin w.length, w[i].1 = x) →
        (∃ i : Fin w.length, w[i].1 = x ∧ h i = a) ∧ ∃ i : Fin w.length, w[i].1 = x ∧ h i = b) := by
    by_cases hx : ∃ i : Fin w.length, w[i].1 = x
    · obtain ⟨i₀, hi₀⟩ := hx
      let I := {i : Fin w.length // w[i].1 = x}
      have : Nonempty I := ⟨⟨i₀, hi₀⟩⟩
      obtain ⟨i, hi⟩ := Finite.exists_min fun i : I ↦ h i
      obtain ⟨j, hj⟩ := Finite.exists_max fun i : I ↦ h i
      exact ⟨h i, h j, hi j, fun k hk ↦ ⟨hi ⟨k, hk⟩, hj ⟨k, hk⟩⟩, fun _ ↦
        ⟨⟨i, i.2, rfl⟩, j, j.2, rfl⟩⟩
    · exact ⟨0, 0, le_rfl, fun i hi ↦ (hx ⟨i, hi⟩).elim, fun h ↦ (hx h).elim⟩
  choose lo hi hlohi hbd hex using key
  let L : List (Layer y lo hi × Bool) := List.ofFn fun i : Fin w.length ↦
    (⟨(w[i].1, h i), hy _ (List.getElem_mem _), hbd _ i rfl⟩, w[i].2)
  have hmem (i) : (⟨(w[i].1, h i), hy _ (List.getElem_mem _), hbd _ i rfl⟩, w[i].2) ∈ L :=
    List.mem_ofFn.mpr ⟨i, rfl⟩
  refine ⟨lo, hi, L, hlohi, ⟨by simp [L], fun i h1 h2 ↦ by simp [L, h]⟩, fun a ha ↦ ?_⟩
  obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem ha
  obtain ⟨⟨j, hj, hj'⟩, k, hk, hk'⟩ := hex w[i].1 ⟨⟨i, hi⟩, rfl⟩
  exact ⟨⟨_, hmem j, Prod.ext hj hj'⟩, _, hmem k, Prod.ext hk hk'⟩

namespace IsLift

variable {w : List (ι × Bool)} {L : List (Layer y lo hi × Bool)} (hL : IsLift m w L)

include hL

lemma map_eq : L.map (fun a ↦ (a.1.1.1, a.2)) = w := by
  refine List.ext_getElem (by simp [hL.length_eq]) fun i h1 h2 ↦ ?_
  obtain ⟨h3, h4⟩ := hL.getElem_eq i h2 (by simpa using h1)
  rw [List.getElem_map, h3, h4]

lemma isCyclicallyReduced (hw : IsCyclicallyReduced w) : IsCyclicallyReduced L := by
  rw [← hL.map_eq] at hw
  refine ⟨(List.isChain_map _).mp hw.1 |>.imp fun a b h hab ↦ h (by rw [hab]), fun a ha b hb hab ↦
    hw.2 (a.1.1.1, a.2) ?_ (b.1.1.1, b.2) ?_ (by rw [hab])⟩
  · rw [List.getLast?_map, ha]; rfl
  · rw [List.head?_map, hb]; rfl

lemma not_isProperPower (hw : ¬TauCeti.IsProperPower (FreeGroup.mk w)) :
    ¬TauCeti.IsProperPower (FreeGroup.mk L) := fun h ↦ hw <| by
  have := h.map (FreeGroup.map fun p : Layer y lo hi ↦ p.1.1)
  rwa [FreeGroup.map.mk, hL.map_eq] at this

private lemma flat_take {i : ℕ} (hi : i ≤ w.length) :
    flat m (.mk (L.take i)) * .of y ^ (height m (.mk (w.take i))).toAdd = .mk (w.take i) := by
  induction i with
  | zero => simp [← FreeGroup.one_eq_mk]
  | succ i ih =>
    have hi' : i < L.length := by rw [hL.length_eq]; omega
    obtain ⟨h1, h2⟩ := hL.getElem_eq i hi hi'
    have h3 := ih (by omega)
    have h4 : height m (.mk (w.take (i + 1))) =
        height m (.mk (w.take i)) * height m (.mk [w[i]]) := by
      rw [← List.take_concat_get' w i hi, ← FreeGroup.mul_mk, _root_.map_mul]
    rw [basePoint] at h1
    rw [← List.take_concat_get' L i hi', ← FreeGroup.mul_mk, _root_.map_mul, h4]
    conv_rhs => rw [← List.take_concat_get' w i hi, ← FreeGroup.mul_mk, ← h3]
    dsimp only at h1
    cases hb : w[i].2
    · have h5 : FreeGroup.mk [w[i]] = (.of w[i].1)⁻¹ := by
        rw [FreeGroup.of, FreeGroup.inv_mk]; simp [invRev, ← hb]
      have h6 : FreeGroup.mk [L[i]] = (.of L[i].1)⁻¹ := by
        rw [FreeGroup.of, FreeGroup.inv_mk]; simp [invRev, ← hb, ← h2]
      simp only [Fin.getElem_fin, hb, Bool.false_eq_true, ite_false, h4, h5, _root_.map_inv,
        height_of] at h1
      rw [h5, h6, _root_.map_inv, flat_of, h1]
      simp only [_root_.map_inv, height_of, toAdd_mul, toAdd_inv, toAdd_ofAdd]
      group
    · have h5 : FreeGroup.mk [w[i]] = .of w[i].1 := by simp [FreeGroup.of, ← hb]
      have h6 : FreeGroup.mk [L[i]] = .of L[i].1 := by simp [FreeGroup.of, ← hb, ← h2]
      simp only [Fin.getElem_fin, hb, ite_true] at h1
      rw [h5, h6, flat_of, h1]
      simp only [height_of, toAdd_mul, toAdd_ofAdd]
      group

lemma flat_mk (hw : height m (.mk w) = 1) : flat m (.mk L) = .mk w := by
  have := hL.flat_take le_rfl
  rwa [List.take_length, hw, ← hL.length_eq, List.take_length, toAdd_one, zpow_zero, mul_one]
    at this

lemma flat_basePoint (i : ℕ) (h : i < w.length) (h' : i < L.length) :
    flat m (basePoint L ⟨i, h'⟩) * .of y ^ (height m (basePoint w ⟨i, h⟩)).toAdd =
      basePoint w ⟨i, h⟩ := by
  have := (hL.getElem_eq i h h').2
  simp only [basePoint, Fin.getElem_fin, this]
  split_ifs
  · exact hL.flat_take h.le
  · exact hL.flat_take h

/-- If the weight separates two occurrences of a letter, then the lift has more letters. -/
lemma card_lt [DecidableEq ι] (hsep : ∃ i j : Fin w.length, w[i].1 = w[j].1 ∧
    height m (basePoint w i) ≠ height m (basePoint w j)) :
    (w.map Prod.fst).toFinset.card < (L.map Prod.fst).toFinset.card := by
  have himage : (w.map Prod.fst).toFinset = (L.map Prod.fst).toFinset.image fun p ↦ p.1.1 := by
    ext x
    simp [← hL.map_eq]
  rw [himage]
  refine lt_of_le_of_ne Finset.card_image_le fun h ↦ ?_
  rw [Finset.card_image_iff] at h
  obtain ⟨i, j, hij, hne⟩ := hsep
  have hi : i.1 < L.length := by rw [hL.length_eq]; exact i.2
  have hj : j.1 < L.length := by rw [hL.length_eq]; exact j.2
  have h1 := (hL.getElem_eq i i.2 hi).1
  have h2 := (hL.getElem_eq j j.2 hj).1
  have hmem {k} (hk : k < L.length) : L[k].1 ∈ (L.map Prod.fst).toFinset :=
    List.mem_toFinset.mpr (List.mem_map_of_mem (List.getElem_mem hk))
  have := h (hmem hi) (hmem hj) (by simpa [h1, h2] using hij)
  rw [this, h2] at h1
  exact hne (Multiplicative.toAdd.injective (congrArg Prod.snd h1).symm)

end IsLift

end Gersten.Collins
