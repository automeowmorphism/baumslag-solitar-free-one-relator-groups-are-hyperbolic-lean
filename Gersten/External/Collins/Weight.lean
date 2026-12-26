module

public import Gersten.External.Collins.Statement
import Gersten.External.Collins.Period
import TauCeti.Data.List.PeriodicityLemma
import TauCeti.GroupTheory.FreeGroup.ProperPower.Basic

/-!
# Separating weights

A weight is an integer for each letter. If a letter occurs twice in a cyclically reduced word that
is not a proper power, then some weight of total height zero separates two occurrences of a letter.
-/

public section

open FreeGroup

namespace Gersten.Collins

variable {ι : Type}

/-- The height of a group element for the weight `m`. -/
@[expose] def height (m : ι → ℤ) : FreeGroup ι →* Multiplicative ℤ :=
  FreeGroup.lift fun x ↦ .ofAdd (m x)

@[simp] lemma height_of (m : ι → ℤ) (x : ι) : height m (.of x) = .ofAdd (m x) :=
  FreeGroup.lift_apply_of

private lemma height_mk_take {w : List (ι × Bool)} (hw : 0 < w.length) (m : ι → ℤ) {i : ℕ}
    (hi : i ≤ w.length) : height m (.mk (w.take i)) =
      .ofAdd (level (fun i ↦ w[i % w.length]'(Nat.mod_lt _ hw)) m i) := by
  induction i with
  | zero => simp [level, ← FreeGroup.one_eq_mk]
  | succ i ih =>
    rw [← List.take_concat_get' w i hi, ← FreeGroup.mul_mk, _root_.map_mul, ih (by omega),
      level_succ, ofAdd_add]
    congr 1
    simp only [Nat.mod_eq_of_lt hi, step]
    cases h : w[i].2 <;> simp [height, h]

/-- A letter that occurs twice has two occurrences at different heights for some weight of total
height zero. -/
theorem exists_weight {w : List (ι × Bool)} (hw : IsCyclicallyReduced w) (hw₀ : w ≠ [])
    (hpow : ¬TauCeti.IsProperPower (FreeGroup.mk w)) (hdup : ¬(w.map Prod.fst).Nodup) :
    ∃ m : ι → ℤ, height m (.mk w) = 1 ∧ ∃ i j : Fin w.length, w[i].1 = w[j].1 ∧
      height m (basePoint w i) ≠ height m (basePoint w j) := by
  by_contra! hno
  have hn : 0 < w.length := List.length_pos_of_ne_nil hw₀
  set a : ℕ → ι × Bool := fun i ↦ w[i % w.length]'(Nat.mod_lt _ hn)
  have ha {i} (hi : i < w.length) : a i = w[i] := by simp [a, Nat.mod_eq_of_lt hi]
  have per (i) : a (i + w.length) = a i := by simp [a]
  have red (i) (h : (a i).1 = (a (i + 1)).1) : (a i).2 = (a (i + 1)).2 := by
    have hlt := Nat.mod_lt i hn
    by_cases hi : i % w.length + 1 < w.length
    · have : (i + 1) % w.length = i % w.length + 1 := by
        rw [Nat.add_mod, Nat.mod_eq_of_lt (a := 1) (by omega), Nat.mod_eq_of_lt hi]
      simp only [a, this] at h ⊢
      exact List.isChain_iff_getElem.mp hw.1 _ hi h
    · have h1 : (i + 1) % w.length = 0 := by
        rw [← Nat.mod_add_mod, show i % w.length + 1 = w.length by omega, Nat.mod_self]
      simp only [a, h1] at h ⊢
      refine hw.2 _ ?_ _ ?_ h
      · rw [List.getLast?_eq_getElem?, List.getElem?_eq_getElem (by omega)]
        simp [show w.length - 1 = i % w.length by omega]
      · simp [List.head?_eq_getElem?]
  have H (m : ι → ℤ) (hm : level a m w.length = 0) (i k) (hik : (a i).1 = (a k).1) :
      level a m (start a i) = level a m (start a k) := by
    have hshift (i) : level a m (i + w.length) = level a m i := by
      induction i with
      | zero => rw [zero_add, hm]; simp [level]
      | succ i ih =>
        rw [show i + 1 + w.length = i + w.length + 1 by omega, level_succ, level_succ, ih, per]
    have hshift' (i l) : level a m (i + w.length * l) = level a m i := by
      induction l with
      | zero => rfl
      | succ l ih => rw [Nat.mul_succ, ← add_assoc, hshift, ih]
    have key (i) : .ofAdd (level a m (start a i)) =
        height m (basePoint w ⟨i % w.length, Nat.mod_lt _ hn⟩) := by
      have h1 : start a i = start a (i % w.length) + w.length * (i / w.length) := by
        have h2 : a (i % w.length) = a i := by simp [a]
        have h3 := Nat.mod_add_div i w.length
        unfold start
        rw [h2]
        split_ifs <;> omega
      have h4 := Nat.mod_lt i hn
      have h5 : start a (i % w.length) =
          if w[i % w.length].2 then i % w.length else i % w.length + 1 := by
        rw [start, ha h4]
      rw [h1, hshift', basePoint, height_mk_take hn _ (by dsimp; split_ifs <;> omega), h5]
      rfl
    refine Multiplicative.ofAdd.injective ?_
    rw [key, key]
    refine hno m ?_ _ _ hik
    have := height_mk_take hn m le_rfl
    rw [List.take_length] at this
    rw [this]
    exact congrArg Multiplicative.ofAdd hm
  obtain ⟨p, hp, ⟨l, hl⟩, hper, hinj⟩ := exists_period red H hn per
  have hper' : w.HasPeriod p := by
    rw [List.hasPeriod_iff_getElem?]
    intro i hi
    have := hper i
    rw [ha (by omega), ha (by omega)] at this
    rw [List.getElem?_eq_getElem (by omega), List.getElem?_eq_getElem (by omega), this]
  have hrep := hper'.flatten_replicate_take_append_take
  rw [hl, Nat.mul_mod_right, List.take_zero, List.append_nil, Nat.mul_div_cancel_left _ hp] at hrep
  have h1 : l < 2 := by
    by_contra hl2
    exact not_exists_eq_flatten_replicate_of_not_isProperPower hpow
      ⟨_, l, by omega, hrep.symm⟩
  obtain rfl : l = 1 := by
    interval_cases l
    · omega
    · rfl
  refine hdup (List.nodup_iff_injective_getElem.mpr fun i j hij ↦ ?_)
  have hi : i.1 < w.length := by simpa using i.2
  have hj : j.1 < w.length := by simpa using j.2
  simp only [List.getElem_map, ← ha hi, ← ha hj] at hij
  refine Fin.ext ?_
  rcases lt_trichotomy i.1 j.1 with h | h | h
  · exact (hinj _ _ h (by omega) hij).elim
  · exact h
  · exact (hinj _ _ h (by omega) hij.symm).elim

end Gersten.Collins
