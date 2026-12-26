module

public import Gersten.External.Collins.Chain

/-!
# Components of the tree of `⟨S⟩` without one orbit of edges

The group `H ≤ ⟨S⟩` acts on the Cayley graph of `⟨S⟩`. We remove the translates under `H` of the
edge from `w` to `wc`. Two vertices are related if they lie in the same component of the rest.
-/

public section

namespace Gersten.Collins

variable {ι : Type} {r : FreeGroup ι}

/-- The edge from `u` to `ua` is a translate of the edge from `w` to `wc`. -/
@[expose] def IsCut (H : Subgroup (PresentedGroup {r})) (w : PresentedGroup {r}) (c : ι)
    (u : PresentedGroup {r}) (a : ι) : Prop :=
  a = c ∧ u * w⁻¹ ∈ H

/-- Two vertices are joined by a path with letters in `S` that avoids the cut edges. -/
@[expose] def Rel (S : Set ι) (H : Subgroup (PresentedGroup {r})) (w : PresentedGroup {r})
    (c : ι) : PresentedGroup {r} → PresentedGroup {r} → Prop :=
  Relation.EqvGen fun u v ↦ ∃ a ∈ S, ¬IsCut H w c u a ∧ v = u * .of a

variable {S : Set ι} {H : Subgroup (PresentedGroup {r})} {w : PresentedGroup {r}} {c : ι}
  {u v x y : PresentedGroup {r}}

namespace Rel

lemma refl (u : PresentedGroup {r}) : Rel S H w c u u := Relation.EqvGen.refl _

lemma symm (h : Rel S H w c u v) : Rel S H w c v u :=
  Relation.EqvGen.symm _ _ h

lemma trans (h : Rel S H w c u v) (h' : Rel S H w c v x) : Rel S H w c u x :=
  Relation.EqvGen.trans _ _ _ h h'

lemma smul {h : PresentedGroup {r}} (hh : h ∈ H) (huv : Rel S H w c u v) :
    Rel S H w c (h * u) (h * v) := by
  induction huv with
  | rel u v huv =>
    obtain ⟨a, ha, hc, rfl⟩ := huv
    refine .rel _ _ ⟨a, ha, fun h' ↦ hc ⟨h'.1, ?_⟩, by rw [mul_assoc]⟩
    simpa [mul_assoc] using mul_mem (inv_mem hh) h'.2
  | refl => exact .refl _
  | symm _ _ _ ih => exact ih.symm
  | trans _ _ _ _ _ ih ih' => exact ih.trans ih'

/-- Labels that agree on the edges of a component have the same product along a path in it. -/
lemma exists_word (huv : Rel S H w c u v) : ∃ s ∈ Subgroup.closure (FreeGroup.of '' S),
    v = u * PresentedGroup.mk {r} s ∧
      ∀ (K : Type) [Group K] (lab lab' : PresentedGroup {r} → ι → K),
        (∀ x a, Rel S H w c u x → a ∈ S → ¬IsCut H w c x a → lab x a = lab' x a) →
          hol lab u s = hol lab' u s := by
  induction huv with
  | rel u v huv =>
    obtain ⟨a, ha, hc, rfl⟩ := huv
    exact ⟨.of a, Subgroup.subset_closure ⟨a, ha, rfl⟩, rfl, fun K _ lab lab' h ↦ by
      rw [hol_of, hol_of, h _ _ (Rel.refl _) ha hc]⟩
  | refl u => exact ⟨1, one_mem _, by simp, by simp⟩
  | symm u v huv ih =>
    obtain ⟨s, hs, rfl, h⟩ := ih
    refine ⟨s⁻¹, inv_mem hs, by simp, fun K _ lab lab' h' ↦ ?_⟩
    rw [hol_inv, hol_inv, mul_inv_cancel_right,
      h K lab lab' fun x a hx ↦ h' x a ((Rel.symm huv).trans hx)]
  | trans u v x huv hvx ih ih' =>
    obtain ⟨s, hs, rfl, h⟩ := ih
    obtain ⟨t, ht, rfl, h'⟩ := ih'
    refine ⟨s * t, mul_mem hs ht, by simp [mul_assoc], fun K _ lab lab' hl ↦ ?_⟩
    rw [hol_mul, hol_mul, h K lab lab' hl, h' K lab lab' fun x a hx ↦ hl x a (Rel.trans huv hx)]

end Rel

/-- The elements of `H` that fix the component of `x`. -/
@[expose] def stab (S : Set ι) (H : Subgroup (PresentedGroup {r})) (w : PresentedGroup {r})
    (c : ι) (x : PresentedGroup {r}) : Subgroup (PresentedGroup {r}) where
  carrier := {h | h ∈ H ∧ Rel S H w c x (h * x)}
  one_mem' := ⟨one_mem _, by simpa using Rel.refl x⟩
  mul_mem' := fun ⟨hg, hg'⟩ ⟨hh, hh'⟩ ↦
    ⟨mul_mem hg hh, hg'.trans (by simpa [mul_assoc] using hh'.smul hg)⟩
  inv_mem' := fun ⟨hg, hg'⟩ ↦ ⟨inv_mem hg, by simpa using (hg'.smul (inv_mem hg)).symm⟩

lemma mem_stab {h : PresentedGroup {r}} : h ∈ stab S H w c x ↔ h ∈ H ∧ Rel S H w c x (h * x) :=
  Iff.rfl

/-- `x` and `y` are the ends of a cut edge. -/
@[expose] def IsEnds (H : Subgroup (PresentedGroup {r})) (w : PresentedGroup {r}) (c : ι)
    (x y : PresentedGroup {r}) : Prop :=
  ∃ h ∈ H, x = h * w ∧ y = h * (w * .of c) ∨ x = h * (w * .of c) ∧ y = h * w

/-- A union of components that contains `1`, and with one end of a cut edge also the other, is
everything. -/
lemma mem_of_closed (hxy : IsEnds H w c x y) {V : Set (PresentedGroup {r})} (h1 : 1 ∈ V)
    (hV : ∀ u v, Rel S H w c u v → u ∈ V → v ∈ V) (hE : ∀ h ∈ H, h * x ∈ V ↔ h * y ∈ V)
    (hu : u ∈ letterSubgroup r S) : u ∈ V := by
  have hE' (h) (hh : h ∈ H) : h * w ∈ V ↔ h * (w * .of c) ∈ V := by
    obtain ⟨k, hk, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩⟩ := hxy
    · simpa using hE _ (mul_mem hh (inv_mem hk))
    · simpa using (hE _ (mul_mem hh (inv_mem hk))).symm
  have key (u) (a) (ha : a ∈ S) : u ∈ V ↔ u * .of a ∈ V := by
    by_cases hc : IsCut H w c u a
    · obtain ⟨rfl, hc⟩ := hc
      simpa [mul_assoc] using hE' _ hc
    · have : Rel S H w c u (u * .of a) := .rel _ _ ⟨a, ha, hc, rfl⟩
      exact ⟨hV _ _ this, hV _ _ this.symm⟩
  induction hu using Subgroup.closure_induction_right with
  | one => exact h1
  | mul_right x hx y hy ih =>
    obtain ⟨a, ha, rfl⟩ := hy
    exact (key _ a ha).mp ih
  | mul_inv_cancel x hx y hy ih =>
    obtain ⟨a, ha, rfl⟩ := hy
    exact (key _ a ha).mpr (by simpa using ih)

variable {Q : Subgroup (PresentedGroup {r})}

/-- If no cut edge has an end in the component of `1`, this component is everything. -/
lemma exists_isEnds (hH : H ≤ letterSubgroup r S) (hQ : ∀ h ∈ H, Rel S H w c 1 h → h ∈ Q) :
    H ≤ Q ∨ ∃ x y, IsEnds H w c x y ∧ Rel S H w c 1 x := by
  refine or_iff_not_imp_right.mpr fun hn h hh ↦ hQ h hh ?_
  push Not at hn
  refine mem_of_closed (x := w) (y := w * .of c) (V := {u | Rel S H w c 1 u})
    ⟨1, one_mem _, .inl (by simp)⟩ (.refl _) (fun u v huv hu ↦ hu.trans huv) (fun h hh ↦ ?_) (hH hh)
  exact iff_of_false (hn _ _ ⟨h, hh, .inl ⟨rfl, rfl⟩⟩) (hn _ _ ⟨h, hh, .inr ⟨rfl, rfl⟩⟩)

/-- Both ends of a cut edge are in translates of the component of `1`. -/
lemma le_sup_zpowers (hH : H ≤ letterSubgroup r S) (hQ : ∀ h ∈ H, Rel S H w c 1 h → h ∈ Q)
    (hQH : Q ≤ H) (hxy : IsEnds H w c x y) (hx : Rel S H w c 1 x) {e : PresentedGroup {r}}
    (he : e ∈ H) (hey : Rel S H w c x (e * y)) : H ≤ Q ⊔ Subgroup.zpowers e := by
  have hU : Q ⊔ Subgroup.zpowers e ≤ H := sup_le hQH (by simpa using he)
  have heU : e ∈ Q ⊔ Subgroup.zpowers e := Subgroup.mem_sup_right (Subgroup.mem_zpowers e)
  have hy : Rel S H w c e⁻¹ y := by simpa using (hx.trans hey).smul (inv_mem he)
  have hmem {g h} (hg : g ∈ Q ⊔ Subgroup.zpowers e) (hh : h ∈ H) (hgh : Rel S H w c g h) :
      h ∈ Q ⊔ Subgroup.zpowers e := by
    have := hQ _ (mul_mem (inv_mem (hU hg)) hh) (by simpa using hgh.smul (inv_mem (hU hg)))
    simpa using mul_mem hg (Subgroup.mem_sup_left (T := .zpowers e) this)
  have hE (h) (hh : h ∈ H) : (∃ g ∈ Q ⊔ Subgroup.zpowers e, Rel S H w c g (h * x)) ↔
      ∃ g ∈ Q ⊔ Subgroup.zpowers e, Rel S H w c g (h * y) := by
    constructor
    · rintro ⟨g, hg, hgh⟩
      have := hmem hg hh (hgh.trans (by simpa using (hx.smul hh).symm))
      exact ⟨_, mul_mem this (inv_mem heU), hy.smul hh⟩
    · rintro ⟨g, hg, hgh⟩
      have := hmem hg (mul_mem hh (inv_mem he)) (hgh.trans (hy.smul hh).symm)
      exact ⟨h, by simpa using mul_mem this heU, by simpa using hx.smul hh⟩
  intro h hh
  obtain ⟨g, hg, hgh⟩ := mem_of_closed (S := S) (V := {u | ∃ g ∈ Q ⊔ Subgroup.zpowers e,
    Rel S H w c g u}) hxy ⟨1, one_mem _, .refl _⟩
    (fun u v huv ⟨g, hg, hu⟩ ↦ ⟨g, hg, hu.trans huv⟩) hE (hH hh)
  exact hmem hg hh hgh

/-- The translates of the component of `1` contain only one end of each cut edge. -/
lemma le_sup_of_forall_not (hH : H ≤ letterSubgroup r S) (hQ : ∀ h ∈ H, Rel S H w c 1 h → h ∈ Q)
    (hQH : Q ≤ H) (hxy : IsEnds H w c x y) (hx : Rel S H w c 1 x)
    (hn : ∀ e ∈ H, ¬Rel S H w c x (e * y)) {D : Subgroup (PresentedGroup {r})} (hDH : D ≤ H)
    (hD : ∀ h ∈ H, Rel S H w c y (h * y) → h ∈ D) : H ≤ Q ⊔ D := by
  have hU : Q ⊔ D ≤ H := sup_le hQH hDH
  have hmem {g h} (hg : g ∈ Q ⊔ D) (hh : h ∈ H) (hgh : Rel S H w c g h) : h ∈ Q ⊔ D := by
    have := hQ _ (mul_mem (inv_mem (hU hg)) hh) (by simpa using hgh.smul (inv_mem (hU hg)))
    simpa using mul_mem hg (Subgroup.mem_sup_left (T := D) this)
  have hcross {g h} (hg : g ∈ H) (hh : h ∈ H) : ¬Rel S H w c g (h * y) := fun hgh ↦
    hn _ (mul_mem (inv_mem hg) hh) (hx.symm.trans
      (by simpa [mul_assoc] using hgh.smul (inv_mem hg)))
  have hE (h) (hh : h ∈ H) : (∃ g ∈ Q ⊔ D, Rel S H w c g (h * x) ∨ Rel S H w c (g * y) (h * x)) ↔
      ∃ g ∈ Q ⊔ D, Rel S H w c g (h * y) ∨ Rel S H w c (g * y) (h * y) := by
    have hxh : Rel S H w c h (h * x) := by simpa using hx.smul hh
    constructor
    · rintro ⟨g, hg, hgh | hgh⟩
      · exact ⟨h, hmem hg hh (hgh.trans hxh.symm), .inr (.refl _)⟩
      · exact (hcross hh (hU hg) (hxh.trans hgh.symm)).elim
    · rintro ⟨g, hg, hgh | hgh⟩
      · exact (hcross (hU hg) hh hgh).elim
      · have := hD _ (mul_mem (inv_mem (hU hg)) hh)
          (by simpa [mul_assoc] using hgh.smul (inv_mem (hU hg)))
        exact ⟨h, by simpa using mul_mem hg (Subgroup.mem_sup_right (S := Q) this),
          .inl (by simpa using hx.smul hh)⟩
  intro h hh
  obtain ⟨g, hg, hgh | hgh⟩ := mem_of_closed (S := S) (V := {u | ∃ g ∈ Q ⊔ D,
    Rel S H w c g u ∨ Rel S H w c (g * y) u}) hxy ⟨1, one_mem _, .inl (.refl _)⟩
    (fun u v huv ⟨g, hg, hu⟩ ↦ ⟨g, hg, hu.imp (·.trans huv) (·.trans huv)⟩) hE (hH hh)
  · exact hmem hg hh hgh
  · exact (hcross hh (hU hg) hgh.symm).elim

end Gersten.Collins
