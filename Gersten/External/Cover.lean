module

public import Gersten.External.Period
public import Mathlib.GroupTheory.FreeGroup.CyclicallyReduced
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Lifting words to an infinite cyclic cover

Give each letter `x` an integer weight `ω x`. The rose has an infinite cyclic cover with vertices
`ℤ`, where the edge `(x, j)` runs from `j` to `j + ω x`. We lift a word to a path in the cover, and
then drop all lifts of one letter `d`. If `ω d ≠ 0`, nothing is lost: a reduced word stays reduced,
and long pieces of the lift come from long pieces of the word.
-/

public section

open FreeGroup

namespace Gersten.Cover

variable {ι : Type*} [DecidableEq ι] (ω : ι → ℤ) (d : ι)

/-- The change of height along a letter. -/
@[expose] def step (a : ι × Bool) : ℤ := cond a.2 (ω a.1) (-ω a.1)

/-- The change of height along a word. -/
@[expose] def height (l : List (ι × Bool)) : ℤ := (l.map (step ω)).sum

/-- The edge of the cover that starts at `h` and lies over the letter `a`. -/
@[expose] def edge (h : ℤ) (a : ι × Bool) : (ι × ℤ) × Bool := ((a.1, cond a.2 h (h - ω a.1)), a.2)

/-- The lift of a word that starts at height `h`, without the lifts of `d`. -/
@[expose] def coverLift (h : ℤ) : List (ι × Bool) → List ((ι × ℤ) × Bool)
  | [] => []
  | a :: l => if a.1 = d then coverLift (h + step ω a) l
    else edge ω h a :: coverLift (h + step ω a) l

variable {ω d}

omit [DecidableEq ι] in
lemma height_append (l₁ l₂ : List (ι × Bool)) :
    height ω (l₁ ++ l₂) = height ω l₁ + height ω l₂ := by simp [height]

lemma coverLift_append (h : ℤ) (l₁ l₂ : List (ι × Bool)) :
    coverLift ω d h (l₁ ++ l₂) = coverLift ω d h l₁ ++ coverLift ω d (h + height ω l₁) l₂ := by
  induction l₁ generalizing h with
  | nil => simp [coverLift, height]
  | cons a l ih =>
    have : h + height ω (a :: l) = h + step ω a + height ω l := by simp [height, add_assoc]
    rw [List.cons_append, coverLift, coverLift, ih, this]
    split <;> rfl

omit [DecidableEq ι] in
private lemma step_not (x : ι) (b : Bool) : step ω (x, !b) = -step ω (x, b) := by
  cases b <;> simp [step]

omit [DecidableEq ι] in
private lemma edge_not (h : ℤ) (x : ι) (b : Bool) :
    edge ω (h + step ω (x, b)) (x, !b) = ((edge ω h (x, b)).1, !b) := by
  cases b <;> simp [step, edge, sub_eq_add_neg]

lemma height_coverLift_congr {l₁ l₂ : List (ι × Bool)}
    (e : (FreeGroup.mk l₁ : FreeGroup ι) = .mk l₂) : height ω l₁ = height ω l₂ ∧
      ∀ h, (FreeGroup.mk (coverLift ω d h l₁) : FreeGroup (ι × ℤ)) = .mk (coverLift ω d h l₂) := by
  have key {l l'} (h : Red l l') : height ω l = height ω l' ∧
      ∀ h, (FreeGroup.mk (coverLift ω d h l) : FreeGroup (ι × ℤ)) = .mk (coverLift ω d h l') := by
    induction h with
    | refl => simp
    | tail _ h ih =>
      rw [ih.1, forall_congr' fun h ↦ by rw [ih.2 h]]
      obtain @⟨u, v, x, b⟩ := h
      have hs := step_not (ω := ω) x b
      refine ⟨by simp [height, hs], fun h ↦ ?_⟩
      simp only [coverLift_append, coverLift, hs, add_neg_cancel_right]
      split
      · rfl
      · rw [edge_not]
        exact Quot.sound (Red.Step.not (x := (edge ω _ (x, b)).1) (b := b))
  obtain ⟨l, h₁, h₂⟩ := Red.exact.mp e
  exact ⟨(key h₁).1.trans (key h₂).1.symm, fun h ↦ ((key h₁).2 h).trans ((key h₂).2 h).symm⟩

omit [DecidableEq ι] in
lemma height_invRev (l : List (ι × Bool)) : height ω (invRev l) = -height ω l := by
  induction l with
  | nil => rfl
  | cons a l ih =>
    have : invRev (a :: l) = invRev l ++ [(a.1, !a.2)] := by simp [invRev]
    rw [this, height_append, ih]
    simp [height, step_not]

lemma coverLift_invRev (h : ℤ) (l : List (ι × Bool)) :
    coverLift ω d (h + height ω l) (invRev l) = invRev (coverLift ω d h l) := by
  induction l generalizing h with
  | nil => rfl
  | cons a l ih =>
    have e₁ : invRev (a :: l) = invRev l ++ [(a.1, !a.2)] := by simp [invRev]
    have e₂ : h + height ω (a :: l) = h + step ω a + height ω l := by simp [height, add_assoc]
    rw [e₁, e₂, coverLift_append, ih, height_invRev, add_neg_cancel_right, coverLift, coverLift,
      coverLift]
    split
    · simp
    · rw [show a = (a.1, a.2) from rfl, edge_not]
      simp [invRev, edge]

lemma coverLift_flatten_replicate {l : List (ι × Bool)} (hl : height ω l = 0) (h : ℤ) (N : ℕ) :
    coverLift ω d h (List.replicate N l).flatten =
      (List.replicate N (coverLift ω d h l)).flatten := by
  induction N with
  | zero => rfl
  | succ N ih => simp [List.replicate_succ, coverLift_append, hl, ih]

lemma length_coverLift (h : ℤ) (l : List (ι × Bool)) :
    (coverLift ω d h l).length = l.countP (·.1 ≠ d) := by
  induction l generalizing h with
  | nil => rfl
  | cons a l ih =>
    rw [coverLift, List.countP_cons]
    split <;> simp_all

/-- The letters of the lift that starts at `h`. -/
lemma mem_coverLift_iff {h : ℤ} {l : List (ι × Bool)} {x : ι} {j : ℤ} :
    (∃ a ∈ coverLift ω d h l, a.1 = (x, j)) ↔ ∃ a ∈ coverLift ω d 0 l, a.1 = (x, j - h) := by
  suffices ∀ k, coverLift ω d (k + h) l =
      (coverLift ω d k l).map fun a ↦ ((a.1.1, a.1.2 + h), a.2) by
    have := this 0
    rw [zero_add] at this
    rw [this]
    constructor
    · rintro ⟨_, ha', e⟩
      obtain ⟨a, ha, rfl⟩ := List.mem_map.mp ha'
      refine ⟨a, ha, ?_⟩
      simp only [Prod.ext_iff] at e ⊢
      exact ⟨e.1, by omega⟩
    · rintro ⟨a, ha, e⟩
      exact ⟨((a.1.1, a.1.2 + h), a.2), List.mem_map.mpr ⟨a, ha, rfl⟩, by simp [e]⟩
  intro k
  induction l generalizing k with
  | nil => rfl
  | cons a l ih =>
    rw [coverLift, coverLift, add_right_comm, ih]
    split
    · rfl
    · obtain ⟨x, _ | _⟩ := a <;> simp [edge]; ring

lemma exists_mem_coverLift (h : ℤ) {l : List (ι × Bool)} {x : ι} (hx : x ≠ d)
    (hl : ∃ a ∈ l, a.1 = x) : ∃ j, ∃ a ∈ coverLift ω d h l, a.1 = (x, j) := by
  induction l generalizing h with
  | nil => simp at hl
  | cons a l ih =>
    rw [coverLift]
    obtain ⟨b, hb, rfl⟩ := hl
    obtain rfl | hb := List.mem_cons.mp hb
    · rw [ite_eq_right hx]
      exact ⟨_, _, List.mem_cons_self, rfl⟩
    · obtain ⟨j, c, hc, hc'⟩ := ih (h + step ω a) ⟨b, hb, rfl⟩
      refine ⟨j, c, ?_, hc'⟩
      split
      exacts [hc, List.mem_cons_of_mem _ hc]

lemma mem_of_mem_coverLift {h : ℤ} {l : List (ι × Bool)} {e : (ι × ℤ) × Bool}
    (he : e ∈ coverLift ω d h l) : (∃ a ∈ l, a.1 = e.1.1) ∧ e.1.1 ≠ d := by
  induction l generalizing h with
  | nil => simp [coverLift] at he
  | cons a l ih =>
    rw [coverLift] at he
    split at he
    · obtain ⟨⟨b, hb, h'⟩, h''⟩ := ih he
      exact ⟨⟨b, by simp [hb], h'⟩, h''⟩
    · obtain rfl | he := List.mem_cons.mp he
      · exact ⟨⟨a, by simp, rfl⟩, by assumption⟩
      · obtain ⟨⟨b, hb, h'⟩, h''⟩ := ih he
        exact ⟨⟨b, by simp [hb], h'⟩, h''⟩

/-! ### Reduced words -/

variable (ω d) in
/-- The height at the first letter other than `d`. -/
private def first (h : ℤ) : List (ι × Bool) → ℤ
  | [] => h
  | a :: l => if a.1 = d then first (h + step ω a) l else h

/-- The height at which an edge of the cover starts. -/
private def src (ω : ι → ℤ) (e : (ι × ℤ) × Bool) : ℤ := cond e.2 e.1.2 (e.1.2 + ω e.1.1)

omit [DecidableEq ι] in
private lemma src_edge (h : ℤ) (a : ι × Bool) : src ω (edge ω h a) = h := by
  obtain ⟨x, _ | _⟩ := a <;> simp [src, edge]

private lemma first_eq (h : ℤ) (l : List (ι × Bool)) :
    (coverLift ω d h l = [] → first ω d h l = h + height ω l) ∧
      ∀ e ∈ (coverLift ω d h l).head?, src ω e = first ω d h l := by
  induction l generalizing h with
  | nil => simp [coverLift, first, height]
  | cons a l ih =>
    rw [coverLift, first]
    split
    · obtain ⟨h₁, h₂⟩ := ih (h + step ω a)
      exact ⟨fun h ↦ by rw [h₁ h]; simp [height, add_assoc], h₂⟩
    · simp [src_edge]

/-- A power of `d` at the start of a reduced word changes the height. -/
private lemma exists_first_eq (h : ℤ) {b : Bool} {l : List (ι × Bool)}
    (hl : IsReduced ((d, b) :: l)) :
    ∃ k : ℕ, first ω d h ((d, b) :: l) = h + (k + 1) * step ω (d, b) := by
  induction l generalizing h with
  | nil => exact ⟨0, by simp [first]⟩
  | cons a l ih =>
    rw [first, ite_eq_left rfl]
    by_cases ha : a.1 = d
    · obtain ⟨x, c⟩ := a
      obtain rfl : x = d := ha
      obtain rfl : b = c := (List.isChain_cons_cons.mp hl).1 rfl
      obtain ⟨k, hk⟩ := ih (h + step ω (x, b)) (List.isChain_cons_cons.mp hl).2
      exact ⟨k + 1, by rw [hk]; push_cast; ring⟩
    · exact ⟨0, by rw [first, ite_eq_right ha]; ring⟩

omit [DecidableEq ι] in
private lemma step_ne_zero (hd : ω d ≠ 0) (b : Bool) : step ω (d, b) ≠ 0 := by
  cases b <;> simpa [step]

private lemma first_ne (hd : ω d ≠ 0) (h : ℤ) {b : Bool} {l : List (ι × Bool)}
    (hl : IsReduced ((d, b) :: l)) : first ω d h ((d, b) :: l) ≠ h := by
  obtain ⟨k, hk⟩ := exists_first_eq (ω := ω) h hl
  rw [hk]
  have : ((k : ℤ) + 1) * step ω (d, b) ≠ 0 := mul_ne_zero (by omega) (step_ne_zero hd b)
  omega

/-- The lift of a reduced word is reduced. -/
lemma isReduced_coverLift (hd : ω d ≠ 0) (h : ℤ) {l : List (ι × Bool)} (hl : IsReduced l) :
    IsReduced (coverLift ω d h l) := by
  induction l generalizing h with
  | nil => simp [coverLift]
  | cons a l ih =>
    have ih := ih (h + step ω a) hl.of_cons
    rw [coverLift]
    split
    · exact ih
    rename_i ha
    refine List.isChain_cons.mpr ⟨fun e he hea ↦ ?_, ih⟩
    have hsrc := (first_eq _ _).2 e he
    by_contra hne
    have he2 : e.2 = !a.2 := Bool.eq_not_of_ne (Ne.symm hne)
    have : src ω e = h + step ω a := by
      have : e = edge ω (h + step ω a) (a.1, !a.2) := by
        rw [show a = (a.1, a.2) from rfl, edge_not]
        exact Prod.ext hea.symm he2
      rw [this, src_edge]
    rw [this] at hsrc
    obtain _ | ⟨⟨x, c⟩, l⟩ := l
    · simp [coverLift] at he
    · by_cases hx : x = d
      · subst hx
        exact first_ne hd _ hl.of_cons hsrc.symm
      · rw [coverLift, ite_eq_right hx, List.head?_cons, Option.mem_some_iff] at he
        subst he
        exact hne ((List.isChain_cons_cons.mp hl).1 (congrArg Prod.fst hea :))

lemma isCyclicallyReduced_coverLift (hd : ω d ≠ 0) (h : ℤ) {l : List (ι × Bool)}
    (hl : IsCyclicallyReduced l) (hl' : height ω l = 0) :
    IsCyclicallyReduced (coverLift ω d h l) := by
  have := isReduced_coverLift hd h (hl.flatten_replicate 2).isReduced
  rw [coverLift_flatten_replicate hl'] at this
  simp only [List.replicate, List.flatten_cons, List.flatten_nil, List.append_nil] at this
  obtain ⟨h₁, -, h₂⟩ := List.isChain_append.mp this
  exact ⟨h₁, h₂⟩

private lemma coverLift_ne_nil {h : ℤ} {l : List (ι × Bool)} (hl : l ≠ [])
    (hl' : ∀ a ∈ l.getLast?, a.1 ≠ d) : coverLift ω d h l ≠ [] := by
  obtain ⟨l, a, rfl⟩ := l.eq_nil_or_concat.resolve_left hl
  rw [List.concat_eq_append] at hl' ⊢
  simp [coverLift_append, coverLift, hl' a (by simp)]

/-- A reduced word that does not end in `d` is determined by its lift. -/
private lemma coverLift_injective (hd : ω d ≠ 0) (h : ℤ) {s s' : List (ι × Bool)}
    (hs : IsReduced s) (hs' : IsReduced s') (he : ∀ a ∈ s.getLast?, a.1 ≠ d)
    (he' : ∀ a ∈ s'.getLast?, a.1 ≠ d) (e : coverLift ω d h s = coverLift ω d h s') : s = s' := by
  induction s generalizing h s' with
  | nil =>
    by_contra hne
    exact coverLift_ne_nil (Ne.symm hne) he' e.symm
  | cons a t ih =>
    have hne : coverLift ω d h (a :: t) ≠ [] := coverLift_ne_nil (by simp) he
    obtain _ | ⟨a', t'⟩ := s'
    · exact absurd e hne
    have hfirst : first ω d h (a :: t) = first ω d h (a' :: t') := by
      have := (first_eq h (a :: t)).2 _ (List.head?_eq_some_head hne)
      rw [← this]
      exact (first_eq h (a' :: t')).2 _ (e ▸ List.head?_eq_some_head hne)
    have htl {a : ι × Bool} {t} (he : ∀ b ∈ (a :: t).getLast?, b.1 ≠ d) :
        ∀ b ∈ t.getLast?, b.1 ≠ d := by
      intro b hb
      obtain _ | ⟨c, t⟩ := t
      · simp at hb
      · exact he b (by rwa [List.getLast?_cons_cons])
    obtain ⟨x, b⟩ := a
    obtain ⟨x', b'⟩ := a'
    by_cases hx : x = d <;> by_cases hx' : x' = d
    · subst hx hx'
      have hb : b = b' := by
        by_contra hb
        obtain ⟨k, hk⟩ := exists_first_eq (ω := ω) h hs
        obtain ⟨k', hk'⟩ := exists_first_eq (ω := ω) h hs'
        rw [hk, hk', Bool.eq_not_of_ne (Ne.symm hb), step_not] at hfirst
        have : ((k : ℤ) + 1 + (k' + 1)) * step ω (x', b) = 0 := by linarith
        exact (mul_ne_zero (by omega) (step_ne_zero hd b)) this
      subst hb
      rw [ih _ hs.of_cons hs'.of_cons (htl he) (htl he') (by simpa [coverLift] using e)]
    · subst hx
      rw [first.eq_def _ _ _ ((x', b') :: t')] at hfirst
      exact absurd (by simpa [hx'] using hfirst) (first_ne hd h hs)
    · subst hx'
      rw [first.eq_def _ _ _ ((x, b) :: t)] at hfirst
      exact absurd (by simpa [hx] using hfirst.symm) (first_ne hd h hs')
    · simp only [coverLift, hx, hx', ite_false, List.cons.injEq] at e
      have hxx : (x, b) = (x', b') := by
        have := e.1
        simp only [edge, Prod.mk.injEq] at this ⊢
        exact ⟨this.1.1, this.2⟩
      rw [← hxx] at e hs' he' ⊢
      rw [ih _ hs.of_cons hs'.of_cons (htl he) (htl he') e.2]

private lemma exists_split {h : ℤ} {l : List (ι × Bool)} {p q : List ((ι × ℤ) × Bool)}
    (e : coverLift ω d h l = p ++ q) : ∃ l₁ l₂, l = l₁ ++ l₂ ∧ coverLift ω d h l₁ = p ∧
      coverLift ω d (h + height ω l₁) l₂ = q := by
  induction l generalizing h p with
  | nil =>
    obtain ⟨rfl, rfl⟩ := List.append_eq_nil_iff.mp e.symm
    exact ⟨[], [], rfl, rfl, rfl⟩
  | cons a l ih =>
    have hcons (l₁) : h + height ω (a :: l₁) = h + step ω a + height ω l₁ := by
      simp [height, add_assoc]
    by_cases ha : a.1 = d
    · rw [coverLift, ite_eq_left ha] at e
      obtain ⟨l₁, l₂, rfl, h₁, h₂⟩ := ih e
      exact ⟨a :: l₁, l₂, rfl, by rw [coverLift, ite_eq_left ha, h₁], by rw [hcons, h₂]⟩
    · rw [coverLift, ite_eq_right ha] at e
      obtain _ | ⟨c, p⟩ := p
      · exact ⟨[], a :: l, rfl, rfl, by simpa [coverLift, ha, height] using e⟩
      · obtain ⟨rfl, e'⟩ := List.cons_eq_cons.mp e
        obtain ⟨l₁, l₂, rfl, h₁, h₂⟩ := ih e'
        exact ⟨a :: l₁, l₂, rfl, by rw [coverLift, ite_eq_right ha, h₁], by rw [hcons, h₂]⟩

/-- A factor of a lift is the lift of a factor that neither starts nor ends in `d`. -/
private lemma exists_factor {h : ℤ} {l : List (ι × Bool)} {s : List ((ι × ℤ) × Bool)}
    (hs : s <:+: coverLift ω d h l) : ∃ t k, t <:+: l ∧ coverLift ω d k t = s ∧
      (∀ a ∈ t.head?, a.1 ≠ d) ∧ ∀ a ∈ t.getLast?, a.1 ≠ d := by
  obtain ⟨p, q, e⟩ := hs
  obtain ⟨l₁, l₂, rfl, h₁, -⟩ := exists_split e.symm
  obtain ⟨l₀, t, rfl, -, h₂⟩ := exists_split h₁
  generalize h + height ω l₀ = k at h₂
  have ht : t <:+: l₀ ++ t ++ l₂ := ⟨l₀, l₂, rfl⟩
  generalize l₀ ++ t ++ l₂ = l at ht
  clear h₁ e
  -- drop the letters `d` at the end
  obtain ⟨t', ht', e, hlast⟩ : ∃ t', t' <:+: l ∧ coverLift ω d k t' = s ∧
      ∀ a ∈ t'.getLast?, a.1 ≠ d := by
    induction t using List.reverseRecOn with
    | nil => exact ⟨[], List.nil_infix, h₂, by simp⟩
    | append_singleton t a ih =>
      by_cases ha : a.1 = d
      · exact ih (by simpa [coverLift_append, coverLift, ha] using h₂)
          ((List.prefix_append t [a]).isInfix.trans ht)
      · exact ⟨_, ht, h₂, by simpa using ha⟩
  clear ht h₂
  -- drop the letters `d` at the start
  induction t' generalizing k with
  | nil => exact ⟨[], k, ht', e, by simp, by simp⟩
  | cons a t ih =>
    by_cases ha : a.1 = d
    · rw [coverLift, ite_eq_left ha] at e
      refine ih _ ((List.suffix_cons a t).isInfix.trans ht') e fun b hb ↦ hlast b ?_
      obtain _ | ⟨c, t⟩ := t
      · simp at hb
      · rwa [List.getLast?_cons_cons]
    · exact ⟨a :: t, k, ht', e, by simpa using ha, hlast⟩

/-- A common factor of two lifts comes from a common factor of the two words. -/
private lemma exists_common_factor (hd : ω d ≠ 0) {h h' : ℤ} {l l' : List (ι × Bool)}
    (hl : IsReduced l) (hl' : IsReduced l') {s : List ((ι × ℤ) × Bool)} (hs0 : s ≠ [])
    (hs : s <:+: coverLift ω d h l) (hs' : s <:+: coverLift ω d h' l') :
    ∃ t k, t <:+: l ∧ t <:+: l' ∧ coverLift ω d k t = s := by
  obtain ⟨t, k, ht, e, h₁, h₂⟩ := exists_factor hs
  obtain ⟨t', k', ht', e', h₁', h₂'⟩ := exists_factor hs'
  have hk {t : List (ι × Bool)} {k : ℤ} (e : coverLift ω d k t = s) (h₁ : ∀ a ∈ t.head?, a.1 ≠ d) :
      src ω (s.head hs0) = k := by
    obtain _ | ⟨a, t⟩ := t
    · exact absurd e.symm hs0
    · have := h₁ a (by simp)
      rw [coverLift, ite_eq_right this] at e
      subst e
      simp [src_edge]
  obtain rfl : k = k' := (hk e h₁).symm.trans (hk e' h₁')
  obtain rfl := coverLift_injective hd k (hl.infix ht) (hl'.infix ht') h₂ h₂' (e.trans e'.symm)
  exact ⟨t, k, ht, ht', e⟩

/-- A long piece of the lift comes from a long piece of the word. -/
lemma hasPiece_of_coverLift (hd : ω d ≠ 0) {n : ℕ} {h h' : ℤ} {r l : List (ι × Bool)}
    (hr : IsCyclicallyReduced r) (hr0 : height ω r = 0) (hl : IsReduced l)
    (H : HasPiece n (coverLift ω d h r) (coverLift ω d h' l)) : HasPiece n r l := by
  obtain ⟨s, N, hsl, hs, hlen⟩ := H
  have hs0 : s ≠ [] := List.ne_nil_of_length_pos (by omega)
  rw [length_coverLift] at hlen
  have hfin {r' t : List (ι × Bool)} {k : ℤ} (e : coverLift ω d k t = s) (h₁ : r'.length = r.length)
      (h₂ : r'.countP (·.1 ≠ d) = r.countP (·.1 ≠ d))
      (ht : t <:+: (List.replicate N r').flatten) : (n - 1) * r.length < t.length := by
    by_contra hle
    have := countP_le (·.1 ≠ d) ht (m := n - 1) (by rw [h₁]; omega)
    rw [← length_coverLift (ω := ω) k, e, h₂] at this
    omega
  rcases hs with hs | hs
  · rw [← coverLift_flatten_replicate hr0] at hs
    obtain ⟨t, k, ht, ht', e⟩ := exists_common_factor hd hl (hr.flatten_replicate N).isReduced hs0
      hsl hs
    exact ⟨t, N, ht, .inl ht', hfin e rfl rfl ht'⟩
  · have hr' : IsCyclicallyReduced (invRev r) := by
      refine ⟨?_, fun a ha b hb hab ↦ ?_⟩
      · have := isReduced_toWord (x := (FreeGroup.mk r)⁻¹)
        rwa [toWord_inv, toWord_mk, hr.isReduced.reduce_eq] at this
      simp only [invRev, List.getLast?_reverse, List.head?_reverse, List.head?_map,
        List.getLast?_map, Option.mem_def, Option.map_eq_some_iff] at ha hb
      obtain ⟨a, ha, rfl⟩ := ha
      obtain ⟨b, hb, rfl⟩ := hb
      simp [hr.2 b hb a ha hab.symm]
    have e₀ := coverLift_invRev (ω := ω) (d := d) h r
    rw [hr0, add_zero] at e₀
    rw [← e₀, ← coverLift_flatten_replicate (by rw [height_invRev, hr0, neg_zero])] at hs
    obtain ⟨t, k, ht, ht', e⟩ := exists_common_factor hd hl (hr'.flatten_replicate N).isReduced hs0
      hsl hs
    refine ⟨t, N, ht, .inr ht', hfin e (by simp) ?_ ht'⟩
    simp [invRev, List.countP_map, Function.comp_def]

/-- A reduced word that contains `d` and ends at the height where it starts has a letter at another
height, if only `d` has nonzero weight. -/
lemma exists_height_ne (hd : ω d ≠ 0) (hω : ∀ x, x ≠ d → ω x = 0) {l : List (ι × Bool)}
    (hl : IsReduced l) (hl' : height ω l = 0) (h : ℤ) (hdl : ∃ a ∈ l, a.1 = d) :
    ∃ e ∈ coverLift ω d h l, e.1.2 ≠ h := by
  induction l with
  | nil => simp at hdl
  | cons a l ih =>
    by_cases ha : a.1 = d
    · obtain ⟨x, b⟩ := a
      obtain rfl : x = d := ha
      have hne := first_ne hd h hl
      obtain ⟨h₁, h₂⟩ := first_eq (ω := ω) (d := x) h ((x, b) :: l)
      have hnil : coverLift ω x h ((x, b) :: l) ≠ [] := fun h' ↦ hne (by rw [h₁ h', hl', add_zero])
      have hsrc := h₂ _ (List.head?_eq_some_head hnil)
      refine ⟨_, List.head_mem hnil, fun h' ↦ hne ?_⟩
      have := (mem_of_mem_coverLift (List.head_mem hnil)).2
      rw [← hsrc, src, hω _ this, h', add_zero, Bool.cond_self]
    · have hs : step ω a = 0 := by
        obtain ⟨x, _ | _⟩ := a <;> simp [step, hω x ha]
      obtain ⟨b, hb, hb'⟩ := hdl
      have hbl := (List.mem_cons.mp hb).resolve_left (by rintro rfl; exact ha hb')
      obtain ⟨e, he, he'⟩ := ih hl.of_cons (by simpa [height, hs] using hl') ⟨b, hbl, hb'⟩
      refine ⟨e, ?_, he'⟩
      rw [coverLift, ite_eq_right ha, hs, add_zero]
      exact List.mem_cons_of_mem _ he

/-- If `d` does not occur, all letters of the lift are at the starting height. -/
lemma height_eq_of_mem (hω : ∀ x, x ≠ d → ω x = 0) {l : List (ι × Bool)} {h : ℤ}
    (hdl : ∀ a ∈ l, a.1 ≠ d) {e : (ι × ℤ) × Bool} (he : e ∈ coverLift ω d h l) : e.1.2 = h := by
  induction l with
  | nil => simp [coverLift] at he
  | cons a l ih =>
    have ha := hdl a (by simp)
    have hs : step ω a = 0 := by
      obtain ⟨x, _ | _⟩ := a <;> simp [step, hω x ha]
    rw [coverLift, ite_eq_right ha, hs, add_zero] at he
    obtain rfl | he := List.mem_cons.mp he
    · simp [edge, hω _ ha]
    · exact ih (fun b hb ↦ hdl b (by simp [hb])) he

end Gersten.Cover
