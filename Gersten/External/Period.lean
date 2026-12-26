module

public import Mathlib.GroupTheory.FreeGroup.Reduce
public import Mathlib.Data.List.Rotate
import Mathlib.Tactic.Linarith

/-!
# Long pieces of periodic words
-/

public section

open FreeGroup (invRev)

namespace Gersten

variable {α : Type*}

private lemma getElem?_flatten_replicate {l : List α} {N i : ℕ} (hi : i < N * l.length) :
    (List.replicate N l).flatten[i]? = l[i % l.length]? := by
  induction N generalizing i with
  | zero => simp at hi
  | succ N ih =>
    rw [List.replicate_succ, List.flatten_cons]
    rcases lt_or_ge i l.length with h | h
    · rw [List.getElem?_append_left h, Nat.mod_eq_of_lt h]
    · rw [List.getElem?_append_right h, ih (by rw [Nat.succ_mul] at hi; omega),
        Nat.mod_eq_sub_mod h]

/-- A factor of a periodic word, of at most `m` periods, starts a rotation of `m` periods. -/
lemma exists_isRotated {l s : List α} {N m : ℕ} (hs : s <:+: (List.replicate N l).flatten)
    (hm : s.length ≤ m * l.length) : ∃ c, c ~r (List.replicate m l).flatten ∧ s <+: c := by
  obtain ⟨p, q, hpq⟩ := hs
  refine ⟨(List.replicate m l).flatten.rotate p.length, (List.IsRotated.forall _ _), ?_⟩
  have hl : (List.replicate N l).flatten.length = N * l.length := by simp
  rw [List.prefix_iff_getElem?]
  intro i hi
  have hi' : i < m * l.length := hi.trans_le hm
  have hpos : 0 < m * l.length := by omega
  rw [List.getElem?_rotate (by simpa using hi'), getElem?_flatten_replicate
    (by simpa using Nat.mod_lt _ hpos)]
  have h₁ : p.length + i < N * l.length := by
    rw [← hl, ← hpq]; simp; omega
  have h₂ := getElem?_flatten_replicate h₁
  rw [← hpq, List.append_assoc, List.getElem?_append_right (by omega), Nat.add_sub_cancel_left,
    List.getElem?_append_left hi, List.getElem?_eq_getElem hi] at h₂
  rw [h₂]
  simp [add_comm]

/-- Some factor of `l` is a factor of a power of `r` or `r⁻¹` and has more than `n - 1` periods. -/
@[expose] def HasPiece {ι : Type*} (n : ℕ) (r l : List (ι × Bool)) : Prop :=
  ∃ s N, s <:+: l ∧ (s <:+: (List.replicate N r).flatten ∨
    s <:+: (List.replicate N (invRev r)).flatten) ∧ (n - 1) * r.length < s.length

lemma HasPiece.mono {ι : Type*} {n : ℕ} {r l l' : List (ι × Bool)} (h : l <:+: l')
    (hl : HasPiece n r l) : HasPiece n r l' := by
  obtain ⟨s, N, h₁, h₂⟩ := hl
  exact ⟨s, N, h₁.trans h, h₂⟩

private lemma subset_of_length_le {l s : List α} {N : ℕ} (hs : s <:+: (List.replicate N l).flatten)
    (h : l.length ≤ s.length) : l ⊆ s := by
  have hle : (s.take l.length).length = l.length := by simpa using h
  obtain ⟨c, hc, hc'⟩ := exists_isRotated (m := 1) ((List.take_prefix _ s).isInfix.trans hs)
    (by rw [hle, one_mul])
  have : s.take l.length = c := hc'.eq_of_length (by rw [hle, hc.perm.length_eq]; simp)
  intro x hx
  refine List.mem_of_mem_take (i := l.length) ?_
  rw [this, hc.perm.mem_iff]
  simpa using hx

/-- A long piece contains every letter of the relator. -/
lemma HasPiece.exists_mem {ι : Type*} {n : ℕ} (hn : 2 ≤ n) {r l : List (ι × Bool)}
    (h : HasPiece n r l) {a : ι × Bool} (ha : a ∈ r) : ∃ b ∈ l, b.1 = a.1 := by
  obtain ⟨s, N, hsl, hs, hlen⟩ := h
  have hlen' : r.length ≤ s.length :=
    (Nat.le_mul_of_pos_left _ (by omega : 0 < n - 1)).trans hlen.le
  rcases hs with hs | hs
  · exact ⟨a, hsl.subset (subset_of_length_le hs hlen' ha), rfl⟩
  · refine ⟨(a.1, !a.2), hsl.subset (subset_of_length_le hs (by simpa using hlen') ?_), rfl⟩
    simp only [invRev, List.mem_reverse, List.mem_map]
    exact ⟨a, ha, rfl⟩

lemma countP_le {l s : List α} {N m : ℕ} (p : α → Bool) (hs : s <:+: (List.replicate N l).flatten)
    (hm : s.length ≤ m * l.length) : s.countP p ≤ m * l.countP p := by
  obtain ⟨c, hc, hc'⟩ := exists_isRotated hs hm
  refine (hc'.sublist.countP_le).trans ?_
  rw [hc.perm.countP_eq]
  simp [List.countP_flatten]

end Gersten
