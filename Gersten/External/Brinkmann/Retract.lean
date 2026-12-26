module

public import Gersten.External.Brinkmann.Stratum
public import Mathlib.GroupTheory.FreeGroup.IsFreeGroup
public import Mathlib.Algebra.Group.Subgroup.Actions
public import Mathlib.GroupTheory.Finiteness
public import Mathlib.GroupTheory.ResiduallyFinite
import TauCeti.GroupTheory.FreeGroup.Hopfian
import TauCeti.GroupTheory.FreeGroup.Rank
import TauCeti.GroupTheory.FreeGroup.ResiduallyP
import TauCeti.GroupTheory.ResiduallyFinite
import Mathlib.GroupTheory.FreeGroup.NielsenSchreier

/-!
# The stabilizer of a fiber is a retract

The stabilizer of a fiber is a retract of the whole group. So its rank is smaller, and an
automorphism that sends it into itself sends it onto itself.
-/

@[expose] public section

namespace Gersten.Brinkmann

variable {F V : Type*} [Group F] [MulAction F V] {d e : V → V → ℕ}

/-- The elements that send `v` to a point of its fiber. -/
def fiberStab (he : IsEdgeCount F d e) (hd : IsTreeDist d) (v : V) : Subgroup F where
  carrier := {γ | e v (γ • v) = 0}
  one_mem' := by simp [he.self hd]
  mul_mem' {γ δ} hγ hδ := by
    have := he.triangle hd v (γ • v) (γ • δ • v)
    have := he.smul γ v (δ • v)
    simp only [Set.mem_ofPred_eq, mul_smul] at *
    omega
  inv_mem' {γ} hγ := by
    have := he.smul γ (γ⁻¹ • v) v
    have := he.comm (γ⁻¹ • v) v
    simp only [Set.mem_ofPred_eq, smul_inv_smul] at *
    omega

lemma mem_fiberStab {he : IsEdgeCount F d e} {hd : IsTreeDist d} {v : V} {γ : F} :
    γ ∈ fiberStab he hd v ↔ e v (γ • v) = 0 := Iff.rfl

/-- A free action has an equivariant map to the group. -/
lemma exists_equivariant {G X : Type*} [Group G] [MulAction G X]
    (hfree : ∀ (g : G) (x : X), g • x = x → g = 1) :
    ∃ f : X → G, ∀ (g : G) x, f (g • x) = g * f x := by
  have h (x : X) : ∃ g : G, g • (Quotient.out (Quotient.mk (MulAction.orbitRel G X) x)) = x := by
    have := (MulAction.orbitRel G X).symm (Quotient.mk_out x)
    exact this
  choose f hf using h
  refine ⟨f, fun g x ↦ ?_⟩
  have h1 : (Quotient.mk (MulAction.orbitRel G X) (g • x)) = Quotient.mk _ x :=
    Quotient.sound ⟨g, rfl⟩
  have h2 := hf (g • x)
  rw [h1] at h2
  have h3 := hf x
  set o := Quotient.out (Quotient.mk (MulAction.orbitRel G X) x)
  rw [← inv_mul_eq_one, ← hfree ((f (g • x))⁻¹ * (g * f x)) o ?_]
  rw [mul_smul, mul_smul, h3, inv_smul_eq_iff, h2]

/-- Labels on the edges of a tree, inverse to each other on opposite edges, are the increments of
a function. -/
lemma IsTreeDist.exists_potential {G : Type*} [Group G] (hd : IsTreeDist d) (c : V → V → G)
    (hc : ∀ x y, c y x = (c x y)⁻¹) (v : V) :
    ∃ f : V → G, f v = 1 ∧ ∀ x y, d x y = 1 → f y = f x * c x y := by
  have h (x : V) : ∃ p, x ≠ v → d p x = 1 ∧ Btw d v p x := by
    by_cases hx : x = v
    · exact ⟨v, fun h ↦ absurd hx h⟩
    · obtain ⟨p, h1, h2⟩ := hd.exists_step x v hx
      exact ⟨p, fun _ ↦ ⟨hd.comm x p ▸ h1, hd.symm h2⟩⟩
  choose p hp using h
  let g : ℕ → V → G := Nat.rec (fun _ ↦ 1) fun _ g x ↦ g (p x) * c (p x) x
  have key (x y : V) (hxy : d x y = 1) (hb : Btw d v x y) :
      g (d v y) y = g (d v x) x * c x y := by
    have hy : y ≠ v := by
      rintro rfl
      unfold Btw at hb; rw [hd.self] at hb; omega
    obtain ⟨h1, h2⟩ := hp y hy
    have h3 : p y = x := hd.eq_of_dist_eq h2 hb (by unfold Btw at h2 hb; omega)
    have h4 : d v y = d v x + 1 := by unfold Btw at hb; omega
    rw [h4]
    show g (d v x) (p y) * c (p y) y = _
    rw [h3]
  refine ⟨fun x ↦ g (d v x) x, by simp only [hd.self]; rfl, fun x y hxy ↦ ?_⟩
  obtain ⟨m, h1, h2, h3⟩ := hd.exists_median x y v
  have h4 : m = x ∨ m = y := by
    rw [← hd.eq_zero_iff m y, eq_comm, ← hd.eq_zero_iff x m]
    unfold Btw at h1; omega
  rcases h4 with rfl | rfl
  · exact key m y hxy (hd.symm h2)
  · simp only [key m x (hd.comm x m ▸ hxy) (hd.symm h3), hc x m, inv_mul_cancel_right]

/-- Points at distance `1` from `x`, one step closer to `v`: induction along a segment. -/
lemma IsTreeDist.induction_on (hd : IsTreeDist d) (v : V) {P : V → Prop} (h0 : P v)
    (h : ∀ x y, d x y = 1 → Btw d v x y → P x → P y) (x : V) : P x := by
  induction hn : d v x generalizing x with
  | zero => exact (hd.eq_zero_iff v x).mp hn ▸ h0
  | succ n ih =>
    obtain ⟨y, h1, h2⟩ := hd.exists_step x v fun h ↦ by subst h; rw [hd.self] at hn; omega
    have h3 := hd.symm h2
    rw [hd.comm] at h1
    exact h y x h1 h3 (ih y (by unfold Btw at h3; omega))

/-- Labels of edges in the stabilizer of the fiber of `v`. An edge outside the translates of the
fiber has the trivial label. -/
theorem exists_fiberLabel (he : IsEdgeCount F d e) (hd : IsTreeDist d) (hF : IsTreeAction F d)
    (v : V) : ∃ (l : V → fiberStab he hd v) (c : V → V → fiberStab he hd v),
      (∀ (g : fiberStab he hd v) x, l (g • x) = g * l x) ∧
      (∀ x y, e v x = 0 → e v y = 0 → c x y = (l x)⁻¹ * l y) ∧
      (∀ x y, c y x = (c x y)⁻¹) ∧ (∀ (δ : F) x y, c (δ • x) (δ • y) = c x y) ∧
      ∀ x y, (¬∃ γ : F, e v (γ • x) = 0 ∧ e v (γ • y) = 0) → c x y = 1 := by
  classical
  obtain ⟨l, hl⟩ := exists_equivariant (G := fiberStab he hd v) (X := V)
    fun g x h ↦ Subtype.ext (hF.free _ x h)
  -- The label of an edge of a translate of the fiber.
  let c (x y : V) : fiberStab he hd v :=
    if h : ∃ γ : F, e v (γ • x) = 0 ∧ e v (γ • y) = 0 then (l (h.choose • x))⁻¹ * l (h.choose • y)
    else 1
  have hc1 (x y : V) (γ : F) (hx : e v (γ • x) = 0) (hy : e v (γ • y) = 0) :
      c x y = (l (γ • x))⁻¹ * l (γ • y) := by
    have h : ∃ γ : F, e v (γ • x) = 0 ∧ e v (γ • y) = 0 := ⟨γ, hx, hy⟩
    obtain ⟨hx', hy'⟩ := h.choose_spec
    simp only [c, dite_eq_left h]
    set δ := h.choose
    have h1 : γ * δ⁻¹ ∈ fiberStab he hd v := by
      rw [mem_fiberStab]
      have h2 := he.triangle hd v (γ • x) ((γ * δ⁻¹) • v)
      have h3 := he.smul (γ * δ⁻¹) (δ • x) v
      rw [smul_smul, inv_mul_cancel_right, he.comm (δ • x)] at h3
      omega
    have h4 (z : V) : γ • z = (⟨_, h1⟩ : fiberStab he hd v) • δ • z := by
      rw [Subgroup.mk_smul, smul_smul, inv_mul_cancel_right]
    rw [h4, h4, hl, hl]
    group
  have hc2 (x y : V) : c y x = (c x y)⁻¹ := by
    by_cases h : ∃ γ : F, e v (γ • x) = 0 ∧ e v (γ • y) = 0
    · obtain ⟨γ, hx, hy⟩ := h
      rw [hc1 x y γ hx hy, hc1 y x γ hy hx]
      group
    · have h' : ¬∃ γ : F, e v (γ • y) = 0 ∧ e v (γ • x) = 0 := fun ⟨γ, h1, h2⟩ ↦ h ⟨γ, h2, h1⟩
      simp only [c, dite_eq_right h, dite_eq_right h', inv_one]
  have hc3 (δ : F) (x y : V) : c (δ • x) (δ • y) = c x y := by
    by_cases h : ∃ γ : F, e v (γ • x) = 0 ∧ e v (γ • y) = 0
    · obtain ⟨γ, hx, hy⟩ := h
      rw [hc1 x y γ hx hy, hc1 _ _ (γ * δ⁻¹) (by rwa [smul_smul, inv_mul_cancel_right])
        (by rwa [smul_smul, inv_mul_cancel_right]), smul_smul, smul_smul, inv_mul_cancel_right]
    · have h' : ¬∃ γ : F, e v (γ • δ • x) = 0 ∧ e v (γ • δ • y) = 0 := fun ⟨γ, h1, h2⟩ ↦
        h ⟨γ * δ, by rwa [mul_smul], by rwa [mul_smul]⟩
      simp only [c, dite_eq_right h, dite_eq_right h']
  exact ⟨l, c, hl, fun x y hx hy ↦ by simpa using hc1 x y 1 (by simpa) (by simpa), hc2, hc3,
    fun x y h ↦ dite_eq_right h⟩

theorem exists_retraction (he : IsEdgeCount F d e) (hd : IsTreeDist d) (hF : IsTreeAction F d)
    (v : V) : ∃ r : F →* fiberStab he hd v, ∀ a : fiberStab he hd v, r a = a := by
  obtain ⟨l, c, hl, hc1, hc2, hc3, -⟩ := exists_fiberLabel he hd hF v
  obtain ⟨f, hf, hf'⟩ := hd.exists_potential c hc2 v
  have hmul (γ : F) (x : V) : f (γ • x) = f (γ • v) * f x := by
    induction x using hd.induction_on v with
    | h0 => rw [hf, mul_one]
    | h x y hxy _ ih =>
      rw [hf' _ _ ((hF.dist_smul γ x y).trans hxy), hc3, ih, hf' _ _ hxy, mul_assoc]
  have hY (x : V) : e v x = 0 → f x = (l v)⁻¹ * l x := by
    induction x using hd.induction_on v with
    | h0 => intro; rw [hf, inv_mul_cancel]
    | h x y hxy hb ih =>
      intro hy
      have := he.add _ _ _ hb
      have hx : e v x = 0 := by omega
      rw [hf' _ _ hxy, ih hx, hc1 x y hx hy]
      group
  -- Make the retraction the identity on the stabilizer.
  refine ⟨((MulAut.conj (l v)).toMonoidHom).comp (MonoidHom.mk' (fun γ ↦ f (γ • v)) fun γ δ ↦ by
    rw [mul_smul, hmul]), fun a ↦ ?_⟩
  have h1 := hY ((a : F) • v) a.2
  have h2 := hl a v
  rw [Subgroup.smul_def] at h2
  simp only [MonoidHom.comp_apply, MonoidHom.mk'_apply, h1, h2, MulEquiv.toMonoidHom_eq_coe,
    MonoidHom.coe_ofClass, MulAut.conj_apply]
  group

section Rank

/-- A proper retract of a free group has smaller rank. -/
theorem exists_mulEquiv_of_retraction {k : ℕ} {A : Subgroup (FreeGroup (Fin k))}
    (r : FreeGroup (Fin k) →* A) (hr : ∀ a : A, r a = a) (hA : A ≠ ⊤) :
    ∃ j < k, Nonempty (A ≃* FreeGroup (Fin j)) := by
  have hsurj : Function.Surjective r := fun a ↦ ⟨a, hr a⟩
  let b := IsFreeGroup.basis A
  have hfin := b.finite_of_surjective hsurj
  have h1 := b.card_le_of_surjective hsurj
  rw [Nat.card_fin] at h1
  refine ⟨Nat.card (IsFreeGroup.Generators A), lt_of_le_of_ne h1 fun h2 ↦ hA ?_,
    ⟨b.repr.trans (FreeGroup.freeGroupCongr (Finite.equivFin _))⟩⟩
  have h3 := b.injective_of_surjective_of_card_le hsurj (by rw [Nat.card_fin, h2])
  refine (Subgroup.eq_top_iff' A).mpr fun γ ↦ ?_
  rw [← h3 (hr (r γ))]
  exact (r γ).2

variable [Group.FG F] [Group.ResiduallyFinite F]

/-- An automorphism that sends a retract into itself sends it onto itself. -/
theorem mem_of_map_mem {A : Subgroup F} (r : F →* A) (hr : ∀ a : A, r a = a) (β : MulAut F)
    (hβ : ∀ a ∈ A, β a ∈ A) {a : F} (ha : a ∈ A) : β⁻¹ a ∈ A := by
  have : Group.FG A := Group.fg_of_surjective (f := r) fun a ↦ ⟨a, hr a⟩
  set f : A →* A := (r.comp β⁻¹.toMonoidHom).comp A.subtype with hf
  have h1 (b : A) : f ⟨β b, hβ b b.2⟩ = b := by
    simp [hf, hr]
  have h2 : Function.Injective f :=
    Group.ResiduallyFinite.injective_of_surjective fun b ↦ ⟨_, h1 b⟩
  have h3 := h2 (h1 (f ⟨a, ha⟩))
  have h4 : β (f ⟨a, ha⟩) = a := congrArg Subtype.val h3
  rw [← h4, MulAut.inv_apply_self]
  exact (f ⟨a, ha⟩).2

end Rank

end Gersten.Brinkmann
