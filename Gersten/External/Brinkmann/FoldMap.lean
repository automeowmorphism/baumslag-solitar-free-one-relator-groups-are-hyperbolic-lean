module

public import Gersten.External.Brinkmann.Fold
import Gersten.External.Brinkmann.Retract
import Mathlib.Algebra.Order.Archimedean.Real.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# The map of the folded tree

The map of the folded tree has the same factor `L`, and one edge is strict if there is a turn.
-/

@[expose] public section

namespace Gersten.Brinkmann

universe u

variable {F : Type*} {V A X : Type u} [Group F] [MulAction F V] [MulAction F A] [MulAction F X]
  {α : MulAut F} {d : V → V → ℕ} {W : V → V → ℝ} {h : V → V} {L : ℝ} {org : A → V}
  {rev D s : A → A} {σ : A → Prop} {p : A → ℝ} {n : ℕ} {node : ℕ → A → X} {root : X → V}
  {δ : V ⊕ X → V ⊕ X → ℕ} {U : V ⊕ X → V ⊕ X → ℝ} {f : V ⊕ X → V ⊕ X}

/-- The map `f` lowers the level of a node by one, and sends markers to markers. -/
structure IsFoldMap (h : V → V) (D s : A → A) (n : ℕ) (node : ℕ → A → X) (f : V ⊕ X → V ⊕ X) :
    Prop where
  old x : f (.inl x) = .inl (h x)
  marker g : f (.inr (node 0 g)) = .inr (node 0 (s g))
  lower m g : m < n → f (.inr (node (m + 1) g)) = .inr (node m (D g))

section

variable (hS : IsDirs α d W h org rev D) (hT : IsTight α d W h L) (hL : 1 < L)
  (hM : IsDirs.IsMarker α W L org rev D σ s p) (hN : IsNodes W org D n node)

include hS hT hN

omit [MulAction F X] in
lemma IsNodes.exists_isFoldMap (s : A → A) : ∃ f, IsFoldMap h D s n node f := by
  classical
  choose lv hlv dir hdir using hN.exists_node
  have h1 {m : ℕ} (hm : m ≤ n) (g : A) := (hN.node_iff _ _ _ _ (hlv _) hm).mp (hdir (node m g))
  refine ⟨Sum.elim (fun x ↦ .inl (h x)) fun x ↦ .inr
    (if lv x = 0 then node 0 (s (dir x)) else node (lv x - 1) (D (dir x))), fun x ↦ rfl,
    fun g ↦ ?_, fun m g hm ↦ ?_⟩
  · obtain ⟨h2, h3, -⟩ := h1 (Nat.zero_le n) g
    rw [h2] at h3
    simp only [Sum.elim_inr, h2, ite_true]
    rw [show dir (node 0 g) = g from h3]
  · obtain ⟨h2, h3, h4⟩ := h1 (Nat.succ_le_of_lt hm) g
    rw [h2] at h3
    simp only [Sum.elim_inr, h2, Sum.inr.injEq]
    refine (hN.node_iff _ _ _ _ hm.le hm.le).mpr ⟨rfl, h3, ?_⟩
    have h5 := (hS.first (dir (node (m + 1) g))).1
    have h6 := (hS.first g).1
    have h7 : W (h (org (dir (node (m + 1) g)))) (h (org g)) = 0 :=
      hT.eq_zero (by simpa [h4] using hT.le_mul (org (dir (node (m + 1) g))) (org g))
    rw [← hT.congr_left h5, hT.congr_left h7, h6]

lemma IsFoldMap.map_smul (hf : IsFoldMap h D s n node f)
    (hs : ∀ (γ : F) g, s (γ • g) = α γ • s g)
    (hsm : ∀ (γ : F) m g, γ • node m g = node m (γ • g)) (γ : F) (a : V ⊕ X) :
    f (γ • a) = α γ • f a := by
  cases a with
  | inl x => rw [Sum.smul_inl, hf.old, hf.old, hT.smul, Sum.smul_inl]
  | inr x =>
    obtain ⟨m, hm, g, rfl⟩ := hN.exists_node x
    rw [Sum.smul_inr, hsm]
    cases m with
    | zero => rw [hf.marker, hf.marker, hs, Sum.smul_inr, hsm]
    | succ m => rw [hf.lower _ _ hm, hf.lower _ _ hm, hS.D_smul hT, Sum.smul_inr, hsm]

end

section

variable (hS : IsDirs α d W h org rev D) (hT : IsTight α d W h L) (hL : 1 < L)
  (hM : IsDirs.IsMarker α W L org rev D σ s p)
  (hroot : ∀ m ≤ n, ∀ g, W (root (node m g)) (org g) = 0 ∧ root (node m g) = root (node n g))
  (hU : IsFoldWeight F W rev n node root (mark p D L) δ U) (hf : IsFoldMap h D s n node f)
  (hn : 0 < n)

lemma mark_map (hL : 1 < L) (m : ℕ) (g : A) : mark p D L m (D g) = L * mark p D L (m + 1) g := by
  have : 0 < L := by linarith
  simp only [mark, Function.iterate_succ_apply, pow_succ]
  field_simp

include hS hT hL hM hroot hU hf hn

/-- The factor does not grow. -/
theorem IsFoldMap.le {a b : V ⊕ X} (hab : FoldEdge d W rev n node root a b) :
    U (f a) (f b) ≤ L * U a b := by
  cases hab with
  | zero x y h1 h2 =>
    rw [hf.old, hf.old, hU.zero x y h2, hU.zero _ _ (by rw [hT.tight x y h1, h2, mul_zero]),
      mul_zero]
  | up m g hm =>
    rw [hU.up m g hm, hf.lower m g hm]
    cases m with
    | zero =>
      rw [hf.marker, mul_sub, ← mark_map hL, mark_zero, mark_zero, hU.symm]
      by_cases hg : σ g
      · have h1 := hM.mul_pos g hg
        have h2 := hM.s_pos g hg
        have h3 := hS.last hT g
        rw [← h2] at h3
        have h4 := hS.first g
        have h5 := hU.marker_le hS hT hM hroot (hS.eq_or_onSeg hT h4.2 h4.1 h3)
          ⟨hT.dist.left _ _, h4.2.2⟩
        have h6 := IsDirs.le_of_onSeg hT h3
        have h7 := hT.congr_left h4.1 (org (s g))
        have h8 := hT.nonneg (org (rev (s g))) (h (org (rev g)))
        rw [hT.tight _ _ (hS.edge g).1] at h6
        unfold IsDirs.len at h1
        linarith
      · rw [hM.s_neg g hg, hU.self, hM.mul_neg g hg, sub_self]
    | succ m =>
      rw [hf.lower m g (by omega), hU.up m _ (by omega), mark_map hL, mark_map hL, mul_sub]
  | top g =>
    obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hn
    rw [hf.lower m g (by omega), hf.old, hU.top, ← mark_map hL]
    have h1 := hU.org_le hroot (Nat.le_succ m) (D g)
    have h2 := (hroot (m + 1) le_rfl g).1
    have h3 : W (h (root (node (m + 1) g))) (h (org g)) = 0 :=
      hT.eq_zero (by simpa [h2] using hT.le_mul (root (node (m + 1) g)) (org g))
    have h4 := hU.zero (org (D g)) (h (root (node (m + 1) g))) (by
      rw [hT.symm, hT.congr_left h3, (hS.first g).1])
    have := hU.triangle (.inr (node m (D g))) (.inl (org (D g))) (.inl (h (root (node (m + 1) g))))
    linarith
  | tip g => rw [hf.marker, hf.marker, hM.s_rev, hU.tip, hU.tip, mul_zero]

/-- The first piece of an edge that maps over a turn is strict. -/
theorem IsFoldMap.lt (hN : IsNodes W org D n node) {g t t' : A} (hg : σ g)
    (ht : IsDirs.IsTurn d W h org rev g t t') (htt : D^[n] t = D^[n] t') (hpt : 0 < p (D^[n] t)) :
    U (f (.inr (node 0 g))) (f (.inr (node 1 g))) <
      L * U (.inr (node 0 g)) (.inr (node 1 g)) := by
  have hL0 : 0 < L := by linarith
  have hn0 := Nat.zero_le n
  have hup := hU.up 0 g hn
  have hlow := hf.lower 0 g hn
  rw [zero_add] at hup hlow
  rw [hup, hlow, hf.marker, mul_sub, mark_zero, show mark p D L 1 g = mark p D L (0 + 1) g from rfl,
    ← mark_map hL, mark_zero, hU.symm]
  have hlen (g : A) : p g + p (rev g) = W (org g) (org (rev g)) := hM.add_rev g
  -- From the first edge of the image to the turn.
  have h1 := hS.first g
  have h2 := hU.marker_le hS hT hM hroot (hS.eq_or_onSeg hT h1.2 h1.1 ht.left)
    ⟨hT.dist.left _ _, h1.2.2⟩
  have h3 := hU.tip t
  -- Through the turn.
  have h4 : node n t = node n t' :=
    (hN.node_iff _ _ _ _ le_rfl le_rfl).mpr ⟨rfl, htt, ht.fiber⟩
  have h5 := hU.node_le (m := 0) (j := n) (by omega) t
  have h6 := hU.node_le (m := 0) (j := n) (by omega) t'
  rw [zero_add, mark_zero] at h5 h6
  rw [h4] at h5
  have h7 : 0 < mark p D L n t := div_pos hpt (pow_pos hL0 n)
  have h8 : mark p D L n t' = mark p D L n t := by simp only [mark, htt]
  -- From the turn to the last edge of the image.
  have h9 := hS.first (rev g)
  rw [hS.rev_rev] at h9
  have h10 := hU.marker_le hS hT hM hroot (hS.eq_or_onSeg hT h9.2 h9.1
    (hS.onSeg_rev hT.dist ht.right)) ⟨hT.dist.left _ _, h9.2.2⟩
  have h11 := hU.tip t'
  have h12 := hU.tip (D (rev g))
  have h13 := hM.s_pos g hg
  have h14 := hM.mul_pos g hg
  rw [← h13] at h12
  -- The weights along the image.
  have h15 := IsDirs.le_of_onSeg hT ht.left
  have h16 := hT.additive _ _ _ ht.right.2
  have h17 := hT.congr_left ht.fiber (h (org (rev g)))
  have h18 := hT.congr_left h1.1 (org (rev t))
  have h19 := hT.congr_left h9.1 (org (rev t'))
  rw [hT.tight _ _ (hS.edge g).1, hS.rev_rev] at h15
  have h20 := hlen t; have h21 := hlen t'
  have h22 := hT.symm (org (rev t)) (org t)
  have h23 := hT.symm (h (org (rev g))) (org (rev t'))
  have h24 := hlen (s g)
  have h25 : rev (s g) = D (rev g) := by rw [h13, hS.rev_rev]
  rw [h25] at h24
  have h26 : L * p g =
      L * W (org g) (org (rev g)) - W (org (s g)) (org (rev (s g))) + p (s g) := h14
  rw [h25] at h26
  -- Add up.
  have := hU.symm (.inr (node 0 t)) (.inr (node 0 (rev t)))
  have := hU.symm (.inr (node 0 t')) (.inr (node 0 (rev t')))
  have := hU.symm (.inr (node 0 t')) (.inr (node n t'))
  have := hU.symm (.inr (node 0 (rev t'))) (.inr (node 0 (D (rev g))))
  have := hU.triangle (.inr (node 0 (D g))) (.inr (node 0 (rev t))) (.inr (node 0 (s g)))
  have := hU.triangle (.inr (node 0 (rev t))) (.inr (node 0 t)) (.inr (node 0 (s g)))
  have := hU.triangle (.inr (node 0 t)) (.inr (node n t')) (.inr (node 0 (s g)))
  have := hU.triangle (.inr (node n t')) (.inr (node 0 t')) (.inr (node 0 (s g)))
  have := hU.triangle (.inr (node 0 t')) (.inr (node 0 (rev t'))) (.inr (node 0 (s g)))
  have := hU.triangle (.inr (node 0 (rev t'))) (.inr (node 0 (D (rev g)))) (.inr (node 0 (s g)))
  linarith

end

section

variable (hS : IsDirs α d W h org rev D) (hT : IsTight α d W h L) (hN : IsNodes W org D n node)
  (hsm : ∀ (γ : F) m g, γ • node m g = node m (γ • g))
  (hinv : ∀ (γ : F) g, γ • g ≠ rev g)
  (hrs : ∀ (γ : F) x, root (γ • x) = γ • root x)
  (hroot : ∀ m ≤ n, ∀ g, W (root (node m g)) (org g) = 0 ∧ root (node m g) = root (node n g))
  (hn : 0 < n)

include hS hT hN hsm hinv hrs hroot hn

/-- A map to the old tree that crosses the edge `g` only at its first piece. -/
theorem IsNodes.exists_collapse (g : A) {e : V → V → ℕ} (he : IsEdgeCount F d e)
    (heW : ∀ x y, W x y = 0 → e x y = 0)
    (horb : ∀ g', e (org g') (org (rev g')) ≠ 0 → ∃ γ : F, γ • g = g' ∨ γ • g = rev g') :
    ∃ ρ : V ⊕ X → V, (∀ (γ : F) a, ρ (γ • a) = γ • ρ a) ∧
      ∀ a b, FoldEdge d W rev n node root a b → e (ρ a) (ρ b) ≠ 0 →
        ∃ γ : F, a = γ • .inr (node 0 g) ∧ b = γ • .inr (node 1 g) := by
  classical
  have hnode (g₁ g₂ : A) (h1 : node 0 g₁ = node 0 g₂) : g₁ = g₂ :=
    ((hN.node_iff _ _ _ _ hn.le hn.le).mp h1).2.1
  let r (x : X) : V := if hx : ∃ γ : F, x = node 0 (γ • g) then hx.choose • org (rev g) else root x
  have hr1 (γ : F) : r (node 0 (γ • g)) = org (rev (γ • g)) := by
    have hx : ∃ γ' : F, node 0 (γ • g) = node 0 (γ' • g) := ⟨γ, rfl⟩
    have h1 : γ • g = hx.choose • g := hnode _ _ hx.choose_spec
    simp only [r, dite_eq_left hx]
    generalize hx.choose = γ' at h1
    rw [h1, hS.rev_smul, hS.org_smul]
  have hr0 (x : X) (hx : ¬∃ γ : F, x = node 0 (γ • g)) : r x = root x := dite_eq_right hx
  have hrγ (γ : F) (x : X) : r (γ • x) = γ • r x := by
    by_cases hx : ∃ γ : F, x = node 0 (γ • g)
    · obtain ⟨γ', rfl⟩ := hx
      rw [hsm, ← mul_smul, hr1, hr1, mul_smul, hS.rev_smul, hS.org_smul]
    · rw [hr0 x hx, hr0 _ fun ⟨γ', h1⟩ ↦ hx ⟨γ⁻¹ * γ', by
        rw [mul_smul, ← hsm, ← h1, inv_smul_smul]⟩, hrs]
  have hd := hT.dist
  have hr2 (g' : A) (hg' : ¬∃ γ : F, γ • g = g') : e (org g') (r (node 0 g')) = 0 := by
    rw [hr0 _ fun ⟨γ, h1⟩ ↦ hg' ⟨γ, (hnode _ _ h1).symm⟩]
    exact heW _ _ (by rw [hT.symm]; exact (hroot 0 hn.le g').1)
  refine ⟨Sum.elim id r, fun γ a ↦ ?_, fun a b hab hne ↦ ?_⟩
  · cases a with
    | inl x => rfl
    | inr x => exact hrγ γ x
  · cases hab with
    | zero x y h1 h2 => exact absurd (heW x y h2) hne
    | up m g' hm =>
      by_cases hx : ∃ γ : F, node m g' = node 0 (γ • g)
      · obtain ⟨γ, h1⟩ := hx
        obtain ⟨rfl, h2, -⟩ := (hN.node_iff _ _ _ _ hm.le hn.le).mp h1
        obtain rfl : g' = γ • g := h2
        exact ⟨γ, by rw [Sum.smul_inr, hsm], by rw [Sum.smul_inr, hsm]⟩
      · refine absurd ?_ hne
        have h1 : ¬∃ γ : F, node (m + 1) g' = node 0 (γ • g) := fun ⟨γ, h1⟩ ↦ by
          have := ((hN.node_iff _ _ _ _ hm hn.le).mp h1).1
          omega
        simp only [Sum.elim_inr, hr0 _ hx, hr0 _ h1, (hroot _ hm.le g').2, (hroot _ hm g').2]
        exact he.self hd _
    | top g' =>
      refine absurd ?_ hne
      have h1 : ¬∃ γ : F, node n g' = node 0 (γ • g) := fun ⟨γ, h1⟩ ↦ by
        have := ((hN.node_iff _ _ _ _ le_rfl hn.le).mp h1).1
        omega
      simp only [Sum.elim_inr, Sum.elim_inl, id, hr0 _ h1]
      exact he.self hd _
    | tip g' =>
      refine absurd ?_ hne
      simp only [Sum.elim_inr]
      by_cases h1 : ∃ γ : F, γ • g = g'
      · obtain ⟨γ, rfl⟩ := h1
        rw [hr1]
        refine hr2 _ fun ⟨γ', h2⟩ ↦ hinv (γ' * γ⁻¹) (γ • g) ?_
        rw [mul_smul, inv_smul_smul, h2]
      · by_cases h2 : ∃ γ : F, γ • g = rev g'
        · obtain ⟨γ, h2⟩ := h2
          rw [← h2, hr1, h2, hS.rev_rev, he.comm]
          exact hr2 g' h1
        · have h3 := hr2 g' h1
          have h4 := hr2 (rev g') h2
          have h5 : e (org g') (org (rev g')) = 0 := by
            by_contra h5
            obtain ⟨γ, h6 | h6⟩ := horb g' h5
            · exact h1 ⟨γ, h6⟩
            · exact h2 ⟨γ, h6⟩
          have := he.triangle hd (r (node 0 g')) (org g') (r (node 0 (rev g')))
          have := he.triangle hd (org g') (org (rev g')) (r (node 0 (rev g')))
          have := he.comm (org g') (r (node 0 g'))
          omega

end

end Gersten.Brinkmann
