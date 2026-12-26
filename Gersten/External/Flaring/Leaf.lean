module

public import Gersten.External.Flaring.Bigon
public import Mathlib.GroupTheory.Perm.List
public import Mathlib.Order.Interval.Finset.Nat
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Polygons with no chords

A chord is a pair of close points on two sides that are not adjacent. In a polygon without chords,
each side stays close to the next side for some time and then to no side at all, and the part in
between is short.
-/

@[expose] public section

open Finset

namespace Gersten

variable {X : Type*} {d : X → X → ℕ} {δ M κ ρ ρ' c cN : ℕ} {D : Type} {len : D → ℕ}
  {y : D → ℕ → X}

/-- The map `F` takes a point of a side of the polygon `L` to a nearby point of another side. A step
`[i, i + 1]` of a side `e` is good if `F` is defined at both ends, with values on one side that is
not related to `e` by `N`, and in the opposite order. The images of good steps are disjoint. -/
structure IsFollow (d : X → X → ℕ) (ρ' : ℕ) (y : D → ℕ → X) (N : D → D → Prop) (L : List D)
    (lo hi : D → ℕ) (F : D → ℕ → D × ℕ) (Good : D → ℕ → Prop) : Prop where
  mem : ∀ e i, Good e i → e ∈ L ∧ lo e ≤ i ∧ i < hi e
  mem' : ∀ e i, Good e i → (F e i).1 ∈ L ∧ (F e (i + 1)).1 = (F e i).1 ∧ ¬N e (F e i).1
  le : ∀ e i, Good e i → lo (F e i).1 ≤ (F e (i + 1)).2 ∧ (F e (i + 1)).2 ≤ (F e i).2 ∧
    (F e i).2 ≤ hi (F e i).1
  dist_le : ∀ e i, Good e i → d (y e i) (y (F e i).1 (F e i).2) ≤ ρ' ∧
    d (y e (i + 1)) (y (F e (i + 1)).1 (F e (i + 1)).2) ≤ ρ'
  disjoint : ∀ e i e' i' q, Good e i → Good e' i' → (F e i).1 = (F e' i').1 →
    (F e (i + 1)).2 ≤ q → q < (F e i).2 → (F e' (i' + 1)).2 ≤ q → q < (F e' i').2 → e = e' ∧ i = i'

open Classical in
/-- The number of steps of the polygon that are not good. -/
noncomputable def badSteps (L : List D) (lo hi : D → ℕ) (Good : D → ℕ → Prop) : ℕ :=
  (L.map fun e ↦ #{i ∈ Ico (lo e) (hi e) | ¬Good e i}).sum

lemma isCyc_iff [DecidableEq D] {J : D → D → Prop} {L : List D} (hL : L.Nodup) :
    IsCyc J L ↔ ∀ e ∈ L, J e (L.formPerm e) := by
  cases L with
  | nil => simp [IsCyc]
  | cons e l =>
    rw [IsCyc, List.isChain_iff_getElem, List.forall_mem_iff_getElem]
    have key (i) (h : i < (e :: l).length) (h' : i + 1 < (e :: (l ++ [e])).length) :
        (e :: (l ++ [e]))[i + 1] = (e :: l).formPerm (e :: l)[i] := by
      rw [List.formPerm_apply_getElem _ hL]
      simp only [List.length_cons] at h
      obtain h₁ | h₁ := Nat.lt_succ_iff_lt_or_eq.mp h
      · simp [Nat.mod_eq_of_lt (Nat.succ_lt_succ h₁), List.getElem_append_left h₁]
      · simp [h₁]
    have key' (i) (h : i < (e :: l).length) :
        (e :: (l ++ [e]))[i]'(by simp at h ⊢; omega) = (e :: l)[i] := by
      cases i with
      | zero => rfl
      | succ i =>
        simp only [List.length_cons] at h
        simp [List.getElem_append_left (Nat.lt_of_succ_lt_succ h)]
    constructor
    · intro h i hi
      have := h i (by simp at hi ⊢; omega)
      rwa [key i hi, key' i hi] at this
    · intro h i hi
      have hi' : i < (e :: l).length := by simp at hi ⊢; omega
      rw [key i hi', key' i hi']
      exact h i hi'

/-- The intervals between the values of an antitone map are disjoint. -/
private lemma eq_of_antitone {g : ℕ → ℕ} {a b i j q : ℕ}
    (hg : ∀ i j, a ≤ i → i ≤ j → j ≤ b → g j ≤ g i) (hi : a ≤ i) (hib : i < b) (hj : a ≤ j)
    (hjb : j < b) (h₁ : g (i + 1) ≤ q) (h₂ : q < g i) (h₃ : g (j + 1) ≤ q) (h₄ : q < g j) :
    i = j := by
  by_contra h
  obtain h | h := lt_or_gt_of_ne h
  · have := hg (i + 1) j (by omega) h hjb.le
    omega
  · have := hg (j + 1) i (by omega) h hib.le
    omega

private lemma sum_map_lt {f g : D → ℕ} {L : List D} (h : ∀ e ∈ L, f e ≤ g e) {e : D} (he : e ∈ L)
    (hlt : f e < g e) : (L.map f).sum < (L.map g).sum := by
  induction L with
  | nil => simp at he
  | cons a L ih =>
    have h₁ : (L.map f).sum ≤ (L.map g).sum :=
      List.sum_le_sum fun x hx ↦ h x (List.mem_cons_of_mem _ hx)
    have h₂ := h a List.mem_cons_self
    simp only [List.map_cons, List.sum_cons]
    obtain rfl | he := List.mem_cons.mp he
    · omega
    · have := ih (fun x hx ↦ h x (List.mem_cons_of_mem _ hx)) he
      omega

/-- In a polygon without chords we cut off the parts of adjacent sides that stay close. What is
left is a tight polygon. -/
private lemma exists_tight [DecidableEq D] (hd : IsHypDist d δ) {L : List D} (hL : L.Nodup)
    (hL2 : 2 ≤ L.length) {lo hi : D → ℕ} (hlo : ∀ e ∈ L, lo e ≤ hi e)
    (hcyc : ∀ e ∈ L, Corner d ρ y lo hi e (L.formPerm e))
    (hch : ∀ e ∈ L, ∀ e' ∈ L, e ≠ e' → e' ≠ L.formPerm e → e ≠ L.formPerm e' → ∀ i j, lo e ≤ i →
      i ≤ hi e → lo e' ≤ j → j ≤ hi e' → ρ < d (y e i) (y e' j)) :
    ∃ a b : D → ℕ, (∀ e ∈ L, lo e ≤ a e ∧ a e ≤ b e ∧ b e ≤ hi e) ∧
      (∀ e ∈ L, Corner d ρ y a b e (L.formPerm e)) ∧
      ∀ e ∈ L, ∀ e' ∈ L, e ≠ e' → ∀ i j, a e < i → i < b e → a e' ≤ j → j ≤ b e' →
        ρ < d (y e i) (y e' j) := by
  let S : Set ((D → ℕ) × (D → ℕ)) := {p | (∀ e ∈ L, lo e ≤ p.1 e ∧ p.1 e ≤ p.2 e ∧ p.2 e ≤ hi e) ∧
    ∀ e ∈ L, Corner d ρ y p.1 p.2 e (L.formPerm e)}
  let m (p : (D → ℕ) × (D → ℕ)) : ℕ := (L.map fun e ↦ p.2 e - p.1 e).sum
  obtain ⟨⟨a, b⟩, ⟨h₁, h₂⟩, hmin⟩ := (InvImage.wf m Nat.lt_wfRel.wf).has_min S
    ⟨(lo, hi), fun e he ↦ ⟨le_rfl, hlo e he, le_rfl⟩, hcyc⟩
  dsimp only at h₁ h₂
  have hne (e) (he : e ∈ L) : L.formPerm e ≠ e :=
    (List.formPerm_apply_mem_ne_self_iff L hL e he).mpr hL2
  -- adjacent sides are close only at the corner
  have hadj (e) (he : e ∈ L) (i j) (hi₁ : a e ≤ i) (hi₂ : i ≤ b e) (hj₁ : a (L.formPerm e) ≤ j)
      (hj₂ : j ≤ b (L.formPerm e)) (h : d (y e i) (y (L.formPerm e) j) ≤ ρ) :
      i = b e ∧ j = a (L.formPerm e) := by
    have he' := List.formPerm_apply_mem_of_mem he
    have hne := hne e he
    by_contra hij
    refine hmin (Function.update a (L.formPerm e) j, Function.update b e i)
      ⟨fun x hx ↦ ?_, fun x hx ↦ ?_⟩ ?_
    · have := h₁ x hx
      have := h₁ _ he'
      have := h₁ e he
      simp only [Function.update_apply]
      split_ifs with h₃ h₄ h₄
      · exact absurd (h₃.symm.trans h₄) hne
      · subst h₃; omega
      · subst h₄; omega
      · assumption
    · simp only [Corner, Function.update_apply, EmbeddingLike.apply_eq_iff_eq]
      split_ifs with h₃
      · subst h₃
        exact h
      · exact h₂ x hx
    · change m _ < m _
      have hle (x) (hx : x ∈ L) : Function.update b e i x - Function.update a (L.formPerm e) j x ≤
          b x - a x := by
        have := h₁ x hx
        simp only [Function.update_apply]
        split_ifs with h₃ h₄ h₄
        · exact absurd (h₄.symm.trans h₃) hne
        · subst h₃; omega
        · subst h₄; omega
        · exact le_rfl
      obtain hi | hj : i ≠ b e ∨ j ≠ a (L.formPerm e) := by
        by_contra! h
        exact hij h
      · refine sum_map_lt hle he ?_
        dsimp only
        rw [Function.update_self, Function.update_of_ne hne.symm]
        omega
      · refine sum_map_lt hle he' ?_
        dsimp only
        rw [Function.update_self, Function.update_of_ne hne]
        omega
  refine ⟨a, b, h₁, h₂, fun e he e' he' hee i j hi₁ hi₂ hj₁ hj₂ ↦ ?_⟩
  by_contra! h
  by_cases h₃ : e' = L.formPerm e
  · subst h₃
    have := hadj e he i j hi₁.le hi₂.le hj₁ hj₂ h
    omega
  by_cases h₄ : e = L.formPerm e'
  · subst h₄
    have := hadj e' he' j i hj₁ hj₂ hi₁.le hi₂.le (by rwa [hd.comm])
    omega
  have := h₁ e he
  have := h₁ e' he'
  have := hch e he e' he' hee h₃ h₄ i j (by omega) (by omega) (by omega) (by omega)
  omega

/-- The relation `N` bounds how long two sides stay close in opposite directions. -/
def IsBoundedRel (d : X → X → ℕ) (ρ' cN : ℕ) (len : D → ℕ) (y : D → ℕ → X) (N : D → D → Prop) :
    Prop :=
  ∀ e e', e ≠ e' → N e e' → ∀ i i' j j', i ≤ i' → i' ≤ len e → j' ≤ j → j ≤ len e' →
    d (y e i) (y e' j) ≤ ρ' → d (y e i') (y e' j') ≤ ρ' → i' - i ≤ cN

/-- The case of a polygon without chords. -/
lemma TightBound.exists_isFollow_leaf (hT : TightBound d M κ ρ c) (hd : IsHypDist d δ)
    (hy : IsSides d M κ len y) (hρ : ρ' = ρ + M * (2 * c)) {N : D → D → Prop}
    (hN : IsBoundedRel d ρ' cN len y N) [DecidableEq D] {L : List D} (hL : L.Nodup)
    (hL2 : 2 ≤ L.length) {lo hi : D → ℕ} (hlo : ∀ e ∈ L, lo e ≤ hi e ∧ hi e ≤ len e)
    (hcyc : ∀ e ∈ L, Corner d ρ y lo hi e (L.formPerm e))
    (hch : ∀ e ∈ L, ∀ e' ∈ L, e ≠ e' → e' ≠ L.formPerm e → e ≠ L.formPerm e' → ∀ i j, lo e ≤ i →
      i ≤ hi e → lo e' ≤ j → j ≤ hi e' → ρ < d (y e i) (y e' j)) :
    ∃ F Good, IsFollow d ρ' y N L lo hi F Good ∧
      badSteps L lo hi Good ≤ (c + (1 + 2 * cN)) * L.length := by
  obtain ⟨a, b, h₁, h₂, h₃⟩ := exists_tight hd hL hL2 (fun e he ↦ (hlo e he).1) hcyc hch
  have hne (e) (he : e ∈ L) : L.formPerm e ≠ e :=
    (List.formPerm_apply_mem_ne_self_iff L hL e he).mpr hL2
  have hmem (e) (he : e ∈ L) : L.formPerm e ∈ L := List.formPerm_apply_mem_of_mem he
  have hmem' (e) (he : e ∈ L) : L.formPerm.symm e ∈ L :=
    List.mem_of_formPerm_apply_mem (by simpa using he)
  have hbound := hT D len y hy L a b (fun e he ↦ ⟨(h₁ e he).2.1, (h₁ e he).2.2.trans (hlo e he).2⟩)
    ((isCyc_iff hL).mpr h₂) h₃
  -- the two bigons at the corner between `e` and the next side
  have hg (e) : ∃ g : ℕ → ℕ, e ∈ L → (∀ i j, b e ≤ i → i ≤ j → j ≤ hi e → g j ≤ g i) ∧
      ∀ i, b e ≤ i → i ≤ hi e → lo (L.formPerm e) ≤ g i ∧ g i ≤ a (L.formPerm e) ∧
        d (y e i) (y (L.formPerm e) (g i)) ≤ ρ' := by
    by_cases he : e ∈ L
    · obtain ⟨g, hg⟩ := hT.exists_antitone hd hy (hne e he).symm (h₁ e he).2.2 (hlo e he).2
        (h₁ _ (hmem e he)).1 ((h₁ _ (hmem e he)).2.1.trans ((h₁ _ (hmem e he)).2.2.trans
          (hlo _ (hmem e he)).2)) (h₂ e he) (hcyc e he)
      exact ⟨g, fun _ ↦ hρ ▸ hg⟩
    · exact ⟨id, fun h ↦ absurd h he⟩
  have hk (e) : ∃ g : ℕ → ℕ, e ∈ L →
      (∀ i j, lo (L.formPerm e) ≤ i → i ≤ j → j ≤ a (L.formPerm e) → g j ≤ g i) ∧
      ∀ i, lo (L.formPerm e) ≤ i → i ≤ a (L.formPerm e) → b e ≤ g i ∧ g i ≤ hi e ∧
        d (y (L.formPerm e) i) (y e (g i)) ≤ ρ' := by
    by_cases he : e ∈ L
    · obtain ⟨g, hg⟩ := hT.exists_antitone hd hy (hne e he) (h₁ _ (hmem e he)).1
        ((h₁ _ (hmem e he)).2.1.trans ((h₁ _ (hmem e he)).2.2.trans (hlo _ (hmem e he)).2))
        (h₁ e he).2.2 (hlo e he).2 (hd.comm _ _ ▸ hcyc e he) (hd.comm _ _ ▸ h₂ e he)
      exact ⟨g, fun _ ↦ hρ ▸ hg⟩
    · exact ⟨id, fun h ↦ absurd h he⟩
  choose g hg using hg
  choose k hk using hk
  replace hk (e) (he : e ∈ L) := hk (L.formPerm.symm e) (hmem' e he)
  simp only [Equiv.apply_symm_apply] at hk
  let F (e : D) (i : ℕ) : D × ℕ :=
    if b e ≤ i then (L.formPerm e, g e i) else (L.formPerm.symm e, k (L.formPerm.symm e) i)
  have hF₁ {e i} (h : b e ≤ i) : F e i = (L.formPerm e, g e i) := ite_eq_left h
  have hF₂ {e i} (h : i < b e) : F e i = (L.formPerm.symm e, k (L.formPerm.symm e) i) :=
    ite_eq_right (by omega)
  let P₁ (e : D) (i : ℕ) : Prop := b e ≤ i ∧ i < hi e ∧ ¬N e (L.formPerm e)
  let P₂ (e : D) (i : ℕ) : Prop := lo e ≤ i ∧ i + 1 ≤ a e ∧ i + 1 < b e ∧ ¬N e (L.formPerm.symm e)
  refine ⟨F, fun e i ↦ e ∈ L ∧ (P₁ e i ∨ P₂ e i), ⟨?_, ?_, ?_, ?_, ?_⟩, ?_⟩
  · rintro e i ⟨he, h | h⟩
    · have := h₁ e he
      exact ⟨he, by have := h.1; omega, h.2.1⟩
    · have := h₁ e he
      exact ⟨he, h.1, by have := h.2.1; omega⟩
  · rintro e i ⟨he, h | h⟩
    · rw [hF₁ h.1, hF₁ (by have := h.1; omega)]
      exact ⟨hmem e he, rfl, h.2.2⟩
    · rw [hF₂ (by have := h.2.2.1; omega), hF₂ h.2.2.1]
      exact ⟨hmem' e he, rfl, h.2.2.2⟩
  · rintro e i ⟨he, h | h⟩
    · rw [hF₁ h.1, hF₁ (by have := h.1; omega)]
      have h₄ := (hg e he).2 i h.1 h.2.1.le
      have h₅ := (hg e he).2 (i + 1) (by have := h.1; omega) h.2.1
      have h₆ := h₁ _ (hmem e he)
      exact ⟨h₅.1, (hg e he).1 i (i + 1) h.1 (by omega) h.2.1, by dsimp only; omega⟩
    · rw [hF₂ (by have := h.2.2.1; omega), hF₂ h.2.2.1]
      have h₄ := (hk e he).2 i h.1 (by have := h.2.1; omega)
      have h₅ := (hk e he).2 (i + 1) (by have := h.1; omega) h.2.1
      have h₆ := h₁ _ (hmem' e he)
      exact ⟨by dsimp only; omega, (hk e he).1 i (i + 1) h.1 (by omega) h.2.1, h₄.2.1⟩
  · rintro e i ⟨he, h | h⟩
    · rw [hF₁ h.1, hF₁ (by have := h.1; omega)]
      exact ⟨((hg e he).2 i h.1 h.2.1.le).2.2,
        ((hg e he).2 (i + 1) (by have := h.1; omega) h.2.1).2.2⟩
    · rw [hF₂ (by have := h.2.2.1; omega), hF₂ h.2.2.1]
      exact ⟨((hk e he).2 i h.1 (by have := h.2.1; omega)).2.2,
        ((hk e he).2 (i + 1) (by have := h.1; omega) h.2.1).2.2⟩
  · have aux {e i e' i' q} (he : e ∈ L) (he' : e' ∈ L) (h : P₁ e i) (h' : P₂ e' i')
        (h₄ : (F e i).1 = (F e' i').1) (h₅ : q < (F e i).2) (h₆ : (F e' (i' + 1)).2 ≤ q) :
        False := by
      rw [hF₁ h.1] at h₄ h₅
      rw [hF₂ (by have := h'.2.2.1; omega)] at h₄
      rw [hF₂ h'.2.2.1] at h₆
      dsimp only at h₄ h₅ h₆
      have h₇ := ((hg e he).2 i h.1 h.2.1.le).2.1
      have h₈ := ((hk e' he').2 (i' + 1) (by have := h'.1; omega) h'.2.1).1
      have h₉ := h₁ _ (hmem e he)
      rw [← h₄] at h₆ h₈
      omega
    rintro e i e' i' q ⟨he, h | h⟩ ⟨he', h' | h'⟩ h₄ h₅ h₆ h₇ h₈
    · rw [hF₁ h.1, hF₁ h'.1] at h₄
      obtain rfl := L.formPerm.injective h₄
      rw [hF₁ (by have := h.1; omega)] at h₅
      rw [hF₁ h.1] at h₆
      rw [hF₁ (by have := h'.1; omega)] at h₇
      rw [hF₁ h'.1] at h₈
      exact ⟨rfl, eq_of_antitone (hg e he).1 h.1 h.2.1 h'.1 h'.2.1 h₅ h₆ h₇ h₈⟩
    · exact (aux he he' h h' h₄ h₆ h₇).elim
    · exact (aux he' he h' h h₄.symm h₈ h₅).elim
    · have h₉ : i < b e := by have := h.2.2.1; omega
      have h₉' : i' < b e' := by have := h'.2.2.1; omega
      rw [hF₂ h₉, hF₂ h₉'] at h₄
      obtain rfl := L.formPerm.symm.injective h₄
      rw [hF₂ h.2.2.1] at h₅
      rw [hF₂ h₉] at h₆
      rw [hF₂ h'.2.2.1] at h₇
      rw [hF₂ h₉'] at h₈
      exact ⟨rfl, eq_of_antitone (hk e he).1 h.1 h.2.1 h'.1 h'.2.1 h₅ h₆ h₇ h₈⟩
  · refine (List.sum_le_sum (g := fun e ↦ b e - a e + (1 + 2 * cN)) fun e he ↦ ?_).trans ?_
    · classical
      have h₄ := h₁ e he
      have hρ' : ρ ≤ ρ' := by omega
      have h₅ : N e (L.formPerm e) → hi e - b e ≤ cN := fun h ↦
        hN e _ (hne e he).symm h _ _ (a (L.formPerm e)) (lo (L.formPerm e)) h₄.2.2 (hlo e he).2
          (h₁ _ (hmem e he)).1 (((h₁ _ (hmem e he)).2.1.trans (h₁ _ (hmem e he)).2.2).trans
            (hlo _ (hmem e he)).2) ((h₂ e he).trans hρ') ((hcyc e he).trans hρ')
      have h₆ : N e (L.formPerm.symm e) → a e - lo e ≤ cN := fun h ↦ by
        have he' := hmem' e he
        have h₇ := h₂ _ he'
        have h₈ := hcyc _ he'
        have h₉ := hne _ he'
        rw [Corner, hd.comm] at h₇ h₈
        rw [Equiv.apply_symm_apply] at h₇ h₈ h₉
        exact hN e _ h₉ h _ _ (hi (L.formPerm.symm e)) (b (L.formPerm.symm e)) h₄.1
          (h₄.2.1.trans (h₄.2.2.trans (hlo e he).2)) (h₁ _ he').2.2 (hlo _ he').2
          (h₈.trans hρ') (h₇.trans hρ')
      have h₇ : {i ∈ Ico (lo e) (hi e) | ¬(e ∈ L ∧ (P₁ e i ∨ P₂ e i))} ⊆
          Ico (a e) (b e) ∪ {a e - 1} ∪ (if N e (L.formPerm e) then Ico (b e) (hi e) else ∅) ∪
            (if N e (L.formPerm.symm e) then Ico (lo e) (a e) else ∅) := by
        intro i hi
        simp only [mem_filter, mem_Ico, he, true_and, not_or, P₁, P₂] at hi
        obtain ⟨⟨h₇, h₈⟩, h₉, h₁₀⟩ := hi
        simp only [mem_union, mem_Ico, mem_singleton]
        by_cases hi₁ : b e ≤ i
        · refine .inl (.inr ?_)
          rw [ite_eq_left (by by_contra h; exact h₉ ⟨hi₁, h₈, h⟩)]
          exact mem_Ico.mpr ⟨hi₁, h₈⟩
        by_cases hi₂ : a e ≤ i
        · exact .inl (.inl (.inl ⟨hi₂, by omega⟩))
        by_cases hi₃ : i = a e - 1
        · exact .inl (.inl (.inr hi₃))
        · refine .inr ?_
          rw [ite_eq_left (by by_contra h; exact h₁₀ ⟨h₇, by omega, by omega, h⟩)]
          exact mem_Ico.mpr ⟨h₇, by omega⟩
      have h₈ : #(if N e (L.formPerm e) then Ico (b e) (hi e) else ∅) ≤ cN := by
        split_ifs with h
        · rw [Nat.card_Ico]; exact h₅ h
        · simp
      have h₉ : #(if N e (L.formPerm.symm e) then Ico (lo e) (a e) else ∅) ≤ cN := by
        split_ifs with h
        · rw [Nat.card_Ico]; exact h₆ h
        · simp
      have h₁₀ := card_le_card h₇
      have h₁₁ := card_union_le (Ico (a e) (b e) ∪ {a e - 1} ∪
        (if N e (L.formPerm e) then Ico (b e) (hi e) else ∅))
        (if N e (L.formPerm.symm e) then Ico (lo e) (a e) else ∅)
      have h₁₂ := card_union_le (Ico (a e) (b e) ∪ {a e - 1})
        (if N e (L.formPerm e) then Ico (b e) (hi e) else ∅)
      have h₁₃ := card_union_le (Ico (a e) (b e)) {a e - 1}
      rw [Nat.card_Ico, card_singleton] at h₁₃
      have h₁₄ : #{i ∈ Ico (lo e) (hi e) | ¬(e ∈ L ∧ (P₁ e i ∨ P₂ e i))} ≤
        b e - a e + (1 + 2 * cN) := by omega
      convert h₁₄
    · rw [List.sum_map_add, List.map_const', List.sum_replicate, nsmul_eq_mul, Nat.cast_id, add_mul,
        mul_comm L.length]
      exact Nat.add_le_add_right hbound _

end Gersten
