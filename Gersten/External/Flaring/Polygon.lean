module

public import Gersten.External.Flaring.Leaf
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Polygons

In a polygon in a hyperbolic space, almost every step of a side follows a step of another side in
the opposite direction. The number of exceptions is at most linear in the number of sides. We cut
the polygon along chords until there are none.
-/

public section

open Finset

namespace Gersten

variable {X : Type*} {d : X → X → ℕ} {δ M κ ρ ρ' c cN : ℕ} {D : Type} {len : D → ℕ}
  {y : D → ℕ → X} {N : D → D → Prop}

section Merge

variable {L L₁ L₂ : List D} {lo hi lo₁ hi₁ lo₂ hi₂ : D → ℕ} {F₁ F₂ : D → ℕ → D × ℕ}
  {G₁ G₂ : D → ℕ → Prop}

private def IsPt (L : List D) (lo hi : D → ℕ) (x : D) (q : ℕ) : Prop := x ∈ L ∧ lo x ≤ q ∧ q ≤ hi x

private def mergeGood (L₁ : List D) (lo₁ hi₁ : D → ℕ) (G₁ G₂ : D → ℕ → Prop) (x : D) (q : ℕ) :
    Prop :=
  G₁ x q ∨ G₂ x q ∧ ¬IsPt L₁ lo₁ hi₁ x q ∧ ¬IsPt L₁ lo₁ hi₁ x (q + 1)

/-- Two parts of a polygon with disjoint sets of steps. -/
private lemma IsFollow.merge (h₁ : IsFollow d ρ' y N L₁ lo₁ hi₁ F₁ G₁)
    (h₂ : IsFollow d ρ' y N L₂ lo₂ hi₂ F₂ G₂)
    (hs₁ : ∀ x ∈ L₁, x ∈ L ∧ lo x ≤ lo₁ x ∧ hi₁ x ≤ hi x)
    (hs₂ : ∀ x ∈ L₂, x ∈ L ∧ lo x ≤ lo₂ x ∧ hi₂ x ≤ hi x)
    (hdis : ∀ x ∈ L₁, x ∈ L₂ → ∀ q, lo₁ x ≤ q → q < hi₁ x → lo₂ x ≤ q → q < hi₂ x → False) :
    ∃ F, IsFollow d ρ' y N L lo hi F (mergeGood L₁ lo₁ hi₁ G₁ G₂) := by
  classical
  let F (x : D) (q : ℕ) : D × ℕ := if IsPt L₁ lo₁ hi₁ x q then F₁ x q else F₂ x q
  have e₁ {x q} (h : G₁ x q) : F x q = F₁ x q ∧ F x (q + 1) = F₁ x (q + 1) := by
    have := h₁.mem x q h
    exact ⟨ite_eq_left ⟨this.1, this.2.1, this.2.2.le⟩, ite_eq_left ⟨this.1, by omega, this.2.2⟩⟩
  have e₂ {x q} (h : ¬IsPt L₁ lo₁ hi₁ x q ∧ ¬IsPt L₁ lo₁ hi₁ x (q + 1)) :
      F x q = F₂ x q ∧ F x (q + 1) = F₂ x (q + 1) := ⟨ite_eq_right h.1, ite_eq_right h.2⟩
  refine ⟨F, ?_, ?_, ?_, ?_, ?_⟩
  · rintro x q (h | ⟨h, -⟩)
    · have := h₁.mem x q h
      have := hs₁ x this.1
      exact ⟨this.1, by omega, by omega⟩
    · have := h₂.mem x q h
      have := hs₂ x this.1
      exact ⟨this.1, by omega, by omega⟩
  · rintro x q (h | ⟨h, h'⟩)
    · rw [(e₁ h).1, (e₁ h).2]
      have := h₁.mem' x q h
      exact ⟨(hs₁ _ this.1).1, this.2⟩
    · rw [(e₂ h').1, (e₂ h').2]
      have := h₂.mem' x q h
      exact ⟨(hs₂ _ this.1).1, this.2⟩
  · rintro x q (h | ⟨h, h'⟩)
    · rw [(e₁ h).1, (e₁ h).2]
      have := h₁.le x q h
      have := hs₁ _ (h₁.mem' x q h).1
      exact ⟨by omega, by omega, by omega⟩
    · rw [(e₂ h').1, (e₂ h').2]
      have := h₂.le x q h
      have := hs₂ _ (h₂.mem' x q h).1
      exact ⟨by omega, by omega, by omega⟩
  · rintro x q (h | ⟨h, h'⟩)
    · rw [(e₁ h).1, (e₁ h).2]
      exact h₁.dist_le x q h
    · rw [(e₂ h').1, (e₂ h').2]
      exact h₂.dist_le x q h
  · have aux {x q x' q' r} (h : G₁ x q) (h' : G₂ x' q') (e : (F₁ x q).1 = (F₂ x' q').1)
        (h₃ : (F₁ x (q + 1)).2 ≤ r) (h₄ : r < (F₁ x q).2) (h₅ : (F₂ x' (q' + 1)).2 ≤ r)
        (h₆ : r < (F₂ x' q').2) : False := by
      have h₇ := h₁.le x q h
      have h₈ := h₂.le x' q' h'
      have h₉ := (h₂.mem' x' q' h').1
      rw [← e] at h₈ h₉
      exact hdis _ (h₁.mem' x q h).1 h₉ r (by omega) (by omega) (by omega) (by omega)
    rintro x q x' q' r (h | ⟨h, k⟩) (h' | ⟨h', k'⟩)
    · rw [(e₁ h).1, (e₁ h).2, (e₁ h').1, (e₁ h').2]
      exact h₁.disjoint x q x' q' r h h'
    · rw [(e₁ h).1, (e₁ h).2, (e₂ k').1, (e₂ k').2]
      exact fun e a₁ a₂ a₃ a₄ ↦ (aux h h' e a₁ a₂ a₃ a₄).elim
    · rw [(e₂ k).1, (e₂ k).2, (e₁ h').1, (e₁ h').2]
      exact fun e a₁ a₂ a₃ a₄ ↦ (aux h' h e.symm a₃ a₄ a₁ a₂).elim
    · rw [(e₂ k).1, (e₂ k).2, (e₂ k').1, (e₂ k').2]
      exact h₂.disjoint x q x' q' r h h'

end Merge

open Classical in
/-- Cutting a polygon along a chord. -/
private lemma exists_isFollow_of_cut {e e' : D} {l₁ l₂ : List D}
    (hL : (e :: l₁ ++ e' :: l₂).Nodup) {lo hi : D → ℕ} {i j : ℕ} (hi₁ : lo e ≤ i) (hi₂ : i ≤ hi e)
    (hj₁ : lo e' ≤ j) (hj₂ : j ≤ hi e') {F₁ F₂ : D → ℕ → D × ℕ} {G₁ G₂ : D → ℕ → Prop}
    (h₁ : IsFollow d ρ' y N (e :: l₁ ++ [e']) (Function.update lo e i) (Function.update hi e' j)
      F₁ G₁)
    (h₂ : IsFollow d ρ' y N (e' :: l₂ ++ [e]) (Function.update lo e' j) (Function.update hi e i)
      F₂ G₂) :
    ∃ F Good, IsFollow d ρ' y N (e :: l₁ ++ e' :: l₂) lo hi F Good ∧
      badSteps (e :: l₁ ++ e' :: l₂) lo hi Good ≤
        badSteps (e :: l₁ ++ [e']) (Function.update lo e i) (Function.update hi e' j) G₁ +
        badSteps (e' :: l₂ ++ [e]) (Function.update lo e' j) (Function.update hi e i) G₂ + 2 := by
  have hL' := hL
  simp only [List.cons_append, List.nodup_cons, List.mem_append, List.mem_cons, not_or,
    List.nodup_append] at hL'
  obtain ⟨⟨h₃, h₄, h₅⟩, -, ⟨h₆, -⟩, h₇⟩ := hL'
  have hne {x y : D} (h : x ≠ y) (f : D → ℕ) (v) : Function.update f y v x = f x :=
    Function.update_of_ne h _ _
  have ha (x) (hx : x ∈ l₁) : x ≠ e ∧ x ≠ e' ∧ x ∉ l₂ :=
    ⟨fun h ↦ h₃ (h ▸ hx), h₇ x hx _ (.inl rfl), fun h ↦ h₇ x hx x (.inr h) rfl⟩
  have hb (x) (hx : x ∈ l₂) : x ≠ e ∧ x ≠ e' ∧ x ∉ l₁ :=
    ⟨fun h ↦ h₅ (h ▸ hx), fun h ↦ h₆ (h ▸ hx), fun h ↦ (ha x h).2.2 hx⟩
  obtain ⟨F, hF⟩ : ∃ F, IsFollow d ρ' y N (e :: l₁ ++ e' :: l₂) lo hi F
      (mergeGood (e :: l₁ ++ [e']) (Function.update lo e i) (Function.update hi e' j) G₁ G₂) := by
    refine h₁.merge h₂ ?_ ?_ ?_
    · intro x hx
      simp only [List.cons_append, List.mem_cons, List.mem_append, List.not_mem_nil, or_false] at hx
      obtain rfl | hx | rfl := hx
      · simp [hne h₄, hi₁]
      · simp [hne (ha x hx).1, hne (ha x hx).2.1, hx]
      · simp [hne (Ne.symm h₄), hj₂]
    · intro x hx
      simp only [List.cons_append, List.mem_cons, List.mem_append, List.not_mem_nil, or_false] at hx
      obtain rfl | hx | rfl := hx
      · simp [hne (Ne.symm h₄), hj₁]
      · simp [hne (hb x hx).1, hne (hb x hx).2.1, hx]
      · simp [hne h₄, hi₂]
    · intro x hx hx' q
      simp only [List.cons_append, List.mem_cons, List.mem_append, List.not_mem_nil, or_false]
        at hx hx'
      obtain rfl | hx | rfl := hx
      · simp only [Function.update_self]
        omega
      · have := ha x hx
        tauto
      · simp only [Function.update_self]
        omega
  refine ⟨F, _, hF, ?_⟩
  simp only [badSteps, List.cons_append, List.map_cons, List.map_append, List.sum_cons,
    List.sum_append, List.map_nil, List.sum_nil, add_zero, Function.update_self, hne h₄,
    hne (Ne.symm h₄)]
  have b₁ : (l₁.map fun x ↦ #{q ∈ Ico (lo x) (hi x) | ¬mergeGood (e :: (l₁ ++ [e']))
        (Function.update lo e i) (Function.update hi e' j) G₁ G₂ x q}).sum ≤
      (l₁.map fun x ↦ #{q ∈ Ico (Function.update lo e i x) (Function.update hi e' j x) |
        ¬G₁ x q}).sum := by
    refine List.sum_le_sum fun x hx ↦ ?_
    rw [hne (ha x hx).1, hne (ha x hx).2.1]
    exact card_le_card (monotone_filter_right _ fun q _ h h' ↦ h (.inl h'))
  have b₂ : (l₂.map fun x ↦ #{q ∈ Ico (lo x) (hi x) | ¬mergeGood (e :: (l₁ ++ [e']))
        (Function.update lo e i) (Function.update hi e' j) G₁ G₂ x q}).sum ≤
      (l₂.map fun x ↦ #{q ∈ Ico (Function.update lo e' j x) (Function.update hi e i x) |
        ¬G₂ x q}).sum := by
    refine List.sum_le_sum fun x hx ↦ ?_
    rw [hne (hb x hx).1, hne (hb x hx).2.1]
    have hx' : x ∉ e :: (l₁ ++ [e']) := by simp [hb x hx]
    exact card_le_card (monotone_filter_right _ fun q _ h h' ↦
      h (.inr ⟨h', fun h ↦ hx' h.1, fun h ↦ hx' h.1⟩))
  have b₃ : #{q ∈ Ico (lo e) (hi e) | ¬mergeGood (e :: (l₁ ++ [e'])) (Function.update lo e i)
      (Function.update hi e' j) G₁ G₂ e q} ≤ #{q ∈ Ico i (hi e) | ¬G₁ e q} +
        #{q ∈ Ico (lo e) i | ¬G₂ e q} + 1 := by
    rw [← card_singleton (i - 1)]
    refine (card_le_card fun q hq ↦ ?_).trans ((card_union_le _ _).trans
      (Nat.add_le_add_right (card_union_le _ _) _))
    simp only [mem_filter, mem_Ico, mergeGood, not_or, IsPt, Function.update_self, hne h₄] at hq
    simp only [mem_union, mem_filter, mem_Ico, mem_singleton]
    obtain h | h := le_or_gt i q
    · exact .inl (.inl ⟨⟨h, hq.1.2⟩, hq.2.1⟩)
    by_cases h' : q = i - 1
    · exact .inr h'
    · exact .inl (.inr ⟨⟨hq.1.1, h⟩, fun h'' ↦ hq.2.2 ⟨h'', by omega, by omega⟩⟩)
  have b₄ : #{q ∈ Ico (lo e') (hi e') | ¬mergeGood (e :: (l₁ ++ [e'])) (Function.update lo e i)
      (Function.update hi e' j) G₁ G₂ e' q} ≤ #{q ∈ Ico (lo e') j | ¬G₁ e' q} +
        #{q ∈ Ico j (hi e') | ¬G₂ e' q} + 1 := by
    rw [← card_singleton j]
    refine (card_le_card fun q hq ↦ ?_).trans ((card_union_le _ _).trans
      (Nat.add_le_add_right (card_union_le _ _) _))
    simp only [mem_filter, mem_Ico, mergeGood, not_or, IsPt, Function.update_self,
      hne (Ne.symm h₄)] at hq
    simp only [mem_union, mem_filter, mem_Ico, mem_singleton]
    obtain h | h := lt_or_ge q j
    · exact .inl (.inl ⟨⟨hq.1.1, h⟩, hq.2.1⟩)
    by_cases h' : q = j
    · exact .inr h'
    · exact .inl (.inr ⟨⟨h, hq.1.2⟩, fun h'' ↦ hq.2.2 ⟨h'', by omega, by omega⟩⟩)
  omega

private lemma IsFollow.perm {L L' : List D} (h : L.Perm L') {lo hi : D → ℕ}
    {F : D → ℕ → D × ℕ} {G : D → ℕ → Prop} (hF : IsFollow d ρ' y N L lo hi F G) :
    IsFollow d ρ' y N L' lo hi F G ∧ badSteps L' lo hi G = badSteps L lo hi G := by
  refine ⟨⟨?_, ?_, hF.le, hF.dist_le, hF.disjoint⟩, (h.map _).sum_eq.symm⟩
  · simpa only [h.mem_iff] using hF.mem
  · simpa only [h.mem_iff] using hF.mem'

private lemma exists_isRotated {L : List D} (hL : L.Nodup) {e e' : D} (he : e ∈ L) (he' : e' ∈ L)
    (hne : e ≠ e') : ∃ l₁ l₂, L ~r (e :: l₁ ++ e' :: l₂) := by
  obtain ⟨s, t, rfl⟩ := List.append_of_mem he
  have h : (s ++ e :: t) ~r (e :: t ++ s) := ⟨s.length, by simp⟩
  have : e' ∈ t ++ s := by
    simpa [hne.symm] using h.perm.mem_iff.mp he'
  obtain ⟨l₁, l₂, h'⟩ := List.append_of_mem this
  exact ⟨l₁, l₂, by rwa [List.cons_append, ← h', ← List.cons_append]⟩

private lemma isChain_corner {lo hi lo' hi' : D → ℕ} {z : D} {l t : List D} {a b : D}
    (h : List.IsChain (Corner d ρ y lo hi) (a :: (l ++ b :: t))) (h₁ : ∀ x ∈ a :: l, hi' x = hi x)
    (h₂ : ∀ x ∈ l ++ [b], lo' x = lo x) (h₃ : Corner d ρ y lo' hi' b z) :
    List.IsChain (Corner d ρ y lo' hi') (a :: (l ++ [b] ++ [z])) := by
  induction l generalizing a with
  | nil =>
    have h := (List.isChain_cons_cons.mp h).1
    simp only [Corner] at h
    simp only [List.nil_append, List.cons_append, List.isChain_cons_cons, List.isChain_singleton,
      and_true]
    exact ⟨by rw [Corner, h₁ a (by simp), h₂ b (by simp)]; exact h, h₃⟩
  | cons x l ih =>
    have h := List.isChain_cons_cons.mp h
    refine List.isChain_cons_cons.mpr ⟨?_, ih h.2 (fun x hx ↦ h₁ x (List.mem_cons_of_mem _ hx))
      fun x hx ↦ h₂ x (List.mem_cons_of_mem _ hx)⟩
    rw [Corner, h₁ a (by simp), h₂ x (by simp)]
    exact h.1

private lemma exists_isFollow_aux (hT : TightBound d M κ ρ c) (hd : IsHypDist d δ)
    (hy : IsSides d M κ len y) (hρ : ρ' = ρ + M * (2 * c)) (hN : IsBoundedRel d ρ' cN len y N)
    {C : ℕ} (hC : C = c + (1 + 2 * cN)) (n : ℕ) :
    ∀ L : List D, L.length = n → 3 ≤ n → L.Nodup → ∀ lo hi : D → ℕ,
      (∀ e ∈ L, lo e ≤ hi e ∧ hi e ≤ len e) → IsCyc (Corner d ρ y lo hi) L →
        ∃ F Good, IsFollow d ρ' y N L lo hi F Good ∧
          badSteps L lo hi Good + 2 + 2 * (3 * C + 2) ≤ (3 * C + 2) * n := by
  classical
  induction n using Nat.strong_induction_on with | _ n ih => ?_
  intro L hLn hn hL lo hi hlo hcyc
  by_cases hch : ∀ e ∈ L, ∀ e' ∈ L, e ≠ e' → e' ≠ L.formPerm e → e ≠ L.formPerm e' → ∀ i j,
      lo e ≤ i → i ≤ hi e → lo e' ≤ j → j ≤ hi e' → ρ < d (y e i) (y e' j)
  · obtain ⟨F, G, h₁, h₂⟩ := hT.exists_isFollow_leaf hd hy hρ hN hL (by omega) hlo
      ((isCyc_iff hL).mp hcyc) hch
    refine ⟨F, G, h₁, ?_⟩
    rw [← hC, hLn] at h₂
    obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hn
    nlinarith [Nat.zero_le (C * k)]
  push Not at hch
  obtain ⟨e, he, e', he', hne, h₁, h₂, i, j, hi₁, hi₂, hj₁, hj₂, hij⟩ := hch
  obtain ⟨l₁, l₂, hrot⟩ := exists_isRotated hL he he' hne
  rw [List.formPerm_eq_of_isRotated hL hrot] at h₁ h₂
  have hL' := hrot.perm.nodup_iff.mp hL
  have hlen := hrot.perm.length_eq
  have hcyc' : IsCyc (Corner d ρ y lo hi) (e :: l₁ ++ e' :: l₂) := by
    rw [isCyc_iff hL', ← List.formPerm_eq_of_isRotated hL hrot]
    exact fun x hx ↦ (isCyc_iff hL).mp hcyc x (hrot.perm.mem_iff.mpr hx)
  have hl₁ : l₁ ≠ [] := by
    rintro rfl
    exact h₁ (List.formPerm_apply_head _ _ _ hL').symm
  have hl₂ : l₂ ≠ [] := by
    rintro rfl
    exact h₂ (List.formPerm_cons_concat_apply_last _ _ _).symm
  have hl₁' := List.length_pos_iff.mpr hl₁
  have hl₂' := List.length_pos_iff.mpr hl₂
  simp only [List.length_append, List.length_cons] at hlen
  have hsub₁ : (e :: l₁ ++ [e']).Sublist (e :: l₁ ++ e' :: l₂) :=
    (List.Sublist.refl _).append (by simp)
  have hsub₂ : (e' :: l₂ ++ [e]).Perm (e :: e' :: l₂) := List.perm_append_singleton _ _
  have hsub₃ : (e :: e' :: l₂).Sublist (e :: l₁ ++ e' :: l₂) :=
    (List.sublist_append_right _ _).cons_cons e
  have hlo' (x) (hx : x ∈ e :: l₁ ++ e' :: l₂) := hlo x (hrot.perm.mem_iff.mpr hx)
  have hn₁ := hL'.sublist hsub₁
  have hn₂ := hsub₂.nodup_iff.mpr (hL'.sublist hsub₃)
  have hup {x a : D} (h : x ≠ a) (f : D → ℕ) (v) : Function.update f a v x = f x :=
    Function.update_of_ne h _ _
  -- the corners of the two parts
  rw [List.cons_append, IsCyc] at hcyc'
  have hc₁ : IsCyc (Corner d ρ y (Function.update lo e i) (Function.update hi e' j))
      (e :: l₁ ++ [e']) := by
    refine isChain_corner (t := l₂ ++ [e]) (by simpa using hcyc') ?_ ?_ ?_
    · refine fun x hx ↦ hup ?_ _ _
      rintro rfl
      exact (List.nodup_append.mp hn₁).2.2 x hx x (by simp) rfl
    · refine fun x hx ↦ hup ?_ _ _
      rintro rfl
      exact (List.nodup_cons.mp hn₁).1 hx
    · rw [Corner, Function.update_self, Function.update_self, hd.comm]
      exact hij
  have hc₂ : IsCyc (Corner d ρ y (Function.update lo e' j) (Function.update hi e i))
      (e' :: l₂ ++ [e]) := by
    refine isChain_corner (t := []) (List.IsChain.right_of_append (l₁ := e :: l₁)
      (by simpa using hcyc')) ?_ ?_ ?_
    · refine fun x hx ↦ hup ?_ _ _
      rintro rfl
      exact (List.nodup_append.mp hn₂).2.2 x hx x (by simp) rfl
    · refine fun x hx ↦ hup ?_ _ _
      rintro rfl
      exact (List.nodup_cons.mp hn₂).1 hx
    · rw [Corner, Function.update_self, Function.update_self]
      exact hij
  obtain ⟨F₁, G₁, h₃, h₄⟩ := ih (l₁.length + 2) (by omega) _ (by simp) (by omega) hn₁
    (Function.update lo e i) (Function.update hi e' j) (by
      intro x hx
      have := hlo' x (hsub₁.subset hx)
      have := hlo' e (by simp)
      have := hlo' e' (by simp)
      simp only [Function.update_apply]
      split_ifs with h₃ h₄ h₄
      · exact absurd (h₃.symm.trans h₄) hne
      · subst h₃; omega
      · subst h₄; omega
      · assumption) hc₁
  obtain ⟨F₂, G₂, h₅, h₆⟩ := ih (l₂.length + 2) (by omega) _ (by simp) (by omega) hn₂
    (Function.update lo e' j) (Function.update hi e i) (by
      intro x hx
      have := hlo' x (hsub₃.subset (hsub₂.subset hx))
      have := hlo' e (by simp)
      have := hlo' e' (by simp)
      simp only [Function.update_apply]
      split_ifs with h₃ h₄ h₄
      · exact absurd (h₄.symm.trans h₃) hne
      · subst h₃; omega
      · subst h₄; omega
      · assumption) hc₂
  obtain ⟨F, G, h₇, h₈⟩ := exists_isFollow_of_cut hL' hi₁ hi₂ hj₁ hj₂ h₃ h₅
  obtain ⟨h₇, h₉⟩ := h₇.perm hrot.perm.symm
  refine ⟨F, G, h₇, ?_⟩
  rw [h₉]
  have : n = l₁.length + l₂.length + 2 := by omega
  subst this
  nlinarith

/-- In a polygon with corners of size `ρ`, almost every step of a side follows a step of another
side in the opposite direction. The number of exceptions is at most linear in the number of
sides. -/
theorem TightBound.exists_isFollow (hT : TightBound d M κ ρ c) (hd : IsHypDist d δ)
    (hy : IsSides d M κ len y) (hρ : ρ' = ρ + M * (2 * c)) (hN : IsBoundedRel d ρ' cN len y N)
    {L : List D} (hL : L.Nodup) (hcyc : IsCyc (Corner d ρ y 0 len) L) :
    ∃ F Good, IsFollow d ρ' y N L 0 len F Good ∧
      badSteps L 0 len Good ≤ (3 * (c + (1 + 2 * cN)) + 2 + κ * ρ) * L.length := by
  classical
  obtain h | h | h | h : L.length = 0 ∨ L.length = 1 ∨ L.length = 2 ∨ 3 ≤ L.length := by omega
  · obtain rfl := List.length_eq_zero_iff.mp h
    exact ⟨fun e i ↦ (e, i), fun _ _ ↦ False, by constructor <;> simp, by simp [badSteps]⟩
  · obtain ⟨e, rfl⟩ := List.length_eq_one_iff.mp h
    refine ⟨fun e i ↦ (e, i), fun _ _ ↦ False, by constructor <;> simp, ?_⟩
    have h₁ : d (y e (len e)) (y e 0) ≤ ρ := by simpa [IsCyc, Corner] using hcyc
    have h₂ := hy.le e 0 (len e) (Nat.zero_le _) le_rfl
    rw [hd.comm] at h₂
    have h₃ := Nat.mul_le_mul_left κ h₁
    simp [badSteps]
    omega
  · obtain ⟨a, b, rfl⟩ := List.length_eq_two.mp h
    obtain ⟨F, G, h₁, h₂⟩ := hT.exists_isFollow_leaf hd hy hρ hN hL h.ge (lo := 0) (hi := len)
      (fun e _ ↦ ⟨Nat.zero_le _, le_rfl⟩) ((isCyc_iff hL).mp hcyc) (by
        intro e he e' he' hne h₁ h₂
        simp only [List.mem_cons, List.not_mem_nil, or_false] at he he'
        rw [List.formPerm_pair] at h₁
        obtain rfl | rfl := he <;> obtain rfl | rfl := he' <;> simp_all)
    refine ⟨F, G, h₁, h₂.trans (Nat.mul_le_mul_right _ ?_)⟩
    omega
  · obtain ⟨F, G, h₁, h₂⟩ := exists_isFollow_aux hT hd hy hρ hN rfl _ L rfl h hL 0 len
      (fun e _ ↦ ⟨Nat.zero_le _, le_rfl⟩) hcyc
    refine ⟨F, G, h₁, ?_⟩
    rw [add_mul _ (κ * ρ)]
    omega

end Gersten
