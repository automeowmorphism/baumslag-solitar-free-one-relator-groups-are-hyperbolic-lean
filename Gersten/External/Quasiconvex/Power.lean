module

public import Gersten.External.Quasiconvex.Subset
import Gersten.Hyperbolic
import Gersten.Relator
import Gersten.External.Spelling

/-!
# Letter subgroups when the relator is a proper power

We use the form of Newman's spelling theorem that compares two words. If a word is equal to a word
that omits one of its letters, then it contains a long piece of the relator, so it is not a shortest
word. Shortest words for the elements of a letter subgroup therefore use only its letters.
-/

public section

open FreeGroup hiding map_mul map_inv

namespace Gersten

variable {ι : Type}

private lemma mk_eq_one_of_isRotated {G : Type*} [Group G] {f : FreeGroup ι →* G}
    {c l : List (ι × Bool)} (h : c ~r l) (hl : f (.mk l) = 1) : f (.mk c) = 1 := by
  obtain ⟨k, rfl⟩ := h.symm
  obtain ⟨p, q, hpq, hk⟩ : ∃ p q, l = p ++ q ∧ l.rotate k = q ++ p :=
    ⟨_, _, (List.take_append_drop (k % l.length) l).symm, by
      rw [← List.rotate_mod, List.rotate_eq_drop_append_take_mod, Nat.mod_mod]⟩
  rw [hk, ← mul_mk, map_mul]
  rw [hpq, ← mul_mk, map_mul] at hl
  exact mul_eq_one_comm.mp hl

variable [DecidableEq ι]

/-- A word with more than half of a relator is not a shortest word. -/
private lemma exists_norm_lt {r y : FreeGroup ι} {s : List (ι × Bool)} (hs : s <:+: y.toWord)
    (hsr : IsPieceOf s r) (hlen : r.norm < 2 * s.length) :
    ∃ y', PresentedGroup.mk {r} y' = PresentedGroup.mk {r} y ∧ y'.norm < y.norm := by
  obtain ⟨p, q, hy⟩ := hs
  obtain ⟨_, hc, t, rfl⟩ := hsr
  have hr : PresentedGroup.mk {r} r = 1 := PresentedGroup.one_of_mem (Set.mem_singleton _)
  obtain ⟨hst, hlen'⟩ : PresentedGroup.mk {r} (.mk (s ++ t)) = 1 ∧ (s ++ t).length = r.norm := by
    rcases hc with hc | hc
    · exact ⟨mk_eq_one_of_isRotated hc (by rwa [mk_toWord]), hc.perm.length_eq⟩
    · exact ⟨mk_eq_one_of_isRotated hc (by rw [mk_toWord, map_inv, hr, inv_one]),
        hc.perm.length_eq.trans norm_inv_eq⟩
  rw [← mul_mk, map_mul] at hst
  refine ⟨.mk p * (.mk t)⁻¹ * .mk q, ?_, ?_⟩
  · rw [← y.mk_toWord, ← hy, ← mul_mk, ← mul_mk]
    simp only [map_mul, map_inv, eq_inv_of_mul_eq_one_left hst]
  · have h₁ : y.norm = p.length + s.length + q.length := by simp [FreeGroup.norm, ← hy]; omega
    have h₂ := norm_mul_le (.mk p * (.mk t)⁻¹ : FreeGroup ι) (.mk q)
    have h₃ := norm_mul_le (.mk p : FreeGroup ι) (.mk t)⁻¹
    rw [norm_inv_eq] at h₃
    have h₄ := norm_mk_le (L₁ := p)
    have h₅ := norm_mk_le (L₁ := t)
    have h₆ := norm_mk_le (L₁ := q)
    rw [List.length_append] at hlen'
    omega

/-- The letter subgroups of a one-relator group with torsion are quasiconvex. -/
theorem isWordQuasiconvex_letterSubgroup_of_pow [Finite ι] {w : FreeGroup ι} {n : ℕ} (hn : 2 ≤ n)
    (hr : IsCyclicallyReduced (w ^ n).toWord) (hw1 : w ≠ 1)
    (hG : IsHyperbolic (PresentedGroup {w ^ n})) (S : Set ι) :
    (letterSubgroup (w ^ n) S).IsWordQuasiconvex := by
  classical
  have hw := isCyclicallyReduced_of_pow (by omega) hr
  obtain ⟨-, X, hX, -⟩ := isHyperbolic_iff.mp hG
  -- lifts of the elements of the group whose norm is linear in the distance
  obtain ⟨Q, hQ, C, hC⟩ := exists_list_of_isWordQuasiconvex hG hX (M := ⊤) (by
    refine ⟨X, hX, 0, le_rfl, fun _ _ _ _ _ _ v _ ↦ ⟨v, trivial, ?_⟩⟩
    simp)
  choose x hx using fun q : PresentedGroup {w ^ n} ↦ PresentedGroup.mk_surjective {w ^ n} q
  obtain ⟨B, hB⟩ := (hQ.image fun q ↦ (x q).norm).bddAbove
  have hlift (l : List (PresentedGroup {w ^ n})) (hl : ∀ q ∈ l, q ∈ Q) :
      PresentedGroup.mk {w ^ n} (l.map x).prod = l.prod ∧ (l.map x).prod.norm ≤ B * l.length := by
    induction l with
    | nil => simp
    | cons q l ih =>
      have e₁ := FreeGroup.norm_mul_le (x q) (l.map x).prod
      have e₂ : (x q).norm ≤ B := hB ⟨q, hl q (by simp), rfl⟩
      have e₃ := ih fun q hq ↦ hl q (by simp [hq])
      rw [List.map_cons, List.prod_cons, List.prod_cons, List.length_cons, mul_add, map_mul, hx,
        e₃.1]
      exact ⟨rfl, by omega⟩
  let k (p : ι × Bool) : PresentedGroup {w ^ n} := PresentedGroup.mk {w ^ n} (.mk [p])
  refine isWordQuasiconvex_of_list hG hX (Set.finite_range k) (C := B * C) fun m hm ↦ ?_
  obtain ⟨l, rfl, hl, hlen⟩ := hC m trivial
  -- a shortest word for `m`
  have hne : ∃ N, ∃ y : FreeGroup ι, PresentedGroup.mk {w ^ n} y = l.prod ∧ y.norm = N :=
    ⟨_, _, (hlift l fun q hq ↦ (hl q hq).1).1, rfl⟩
  obtain ⟨y, hy, hyN⟩ := Nat.find_spec hne
  have hmin (y') (hy' : PresentedGroup.mk {w ^ n} y' = l.prod) : y.norm ≤ y'.norm :=
    hyN ▸ Nat.find_min' hne ⟨y', hy', rfl⟩
  have hyS : ∀ p ∈ y.toWord, p.1 ∈ S := by
    intro p hp
    by_contra hpS
    rw [letterSubgroup_eq_map] at hm
    obtain ⟨v, hv, hvm⟩ := hm
    have hvp : ∀ a ∈ v.toWord, a.1 ≠ p.1 := fun a ha hap ↦
      hpS (hap ▸ mem_of_mem_toWord hv (List.mem_map_of_mem ha))
    obtain ⟨s, hs, hsr, hlen⟩ := exists_isPieceOf hn hw1 hw ⟨p, hp, rfl⟩ hvp (by
      rw [← PresentedGroup.mk_eq_one_iff, map_mul, map_inv, hvm, hy, mul_inv_cancel])
    obtain ⟨y', hy', hlt⟩ := exists_norm_lt hs hsr (norm_pow_lt hn hw hlen)
    exact (hmin y' (hy'.trans hy)).not_gt hlt
  have hprod (L : List (ι × Bool)) : (L.map k).prod = PresentedGroup.mk {w ^ n} (.mk L) := by
    induction L with
    | nil => simp [← FreeGroup.one_eq_mk]
    | cons p L ih =>
      rw [List.map_cons, List.prod_cons, ih, ← map_mul, FreeGroup.mul_mk]
      rfl
  refine ⟨y.toWord.map k, by rw [hprod, mk_toWord, hy], fun q hq ↦ ?_, ?_⟩
  · obtain ⟨⟨i, b⟩, hp, rfl⟩ := List.mem_map.mp hq
    have hi : PresentedGroup.of i ∈ letterSubgroup (w ^ n) S :=
      Subgroup.subset_closure ⟨i, hyS _ hp, rfl⟩
    refine ⟨⟨_, rfl⟩, ?_⟩
    cases b
    · have : k (i, false) = (PresentedGroup.of i)⁻¹ := by
        rw [PresentedGroup.of, ← map_inv]
        rfl
      exact this ▸ inv_mem hi
    · exact hi
  · obtain ⟨h₁, h₂⟩ := hlift l fun q hq ↦ (hl q hq).1
    rw [List.length_map]
    refine (hmin _ h₁).trans (h₂.trans ((Nat.mul_le_mul_left B hlen).trans ?_))
    rw [mul_assoc]
    exact Nat.le_add_right _ _

end Gersten
