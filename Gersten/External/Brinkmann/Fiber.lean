module

public import Gersten.External.Brinkmann.Expands
public import Gersten.External.Brinkmann.Retract
public import Mathlib.GroupTheory.GroupAction.SubMulAction
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Fintype.Pigeonhole
import Mathlib.Tactic.Group
import Mathlib.Data.Fintype.EquivFin

/-!
# Growth in the fibers

By induction on the rank, the automorphisms that the powers of `α` induce on the stabilizers of the
fibers expand. So long segments in fibers grow under a power of `h` or of a coarse inverse of `h`.
-/

@[expose] public section

namespace Gersten.Brinkmann

variable {F V : Type*} [Group F] [MulAction F V] {d e : V → V → ℕ} {α : MulAut F} {h h' : V → V}

section Fiber

variable (he : IsEdgeCount F d e) (hd : IsTreeDist d)

/-- The fiber of `v`, with the action of its stabilizer. -/
def fiber (v : V) : SubMulAction (fiberStab he hd v) V where
  carrier := {x | e v x = 0}
  smul_mem' a x hx := by
    have := he.triangle hd v ((a : F) • v) ((a : F) • x)
    have := he.smul (a : F) v x
    have := mem_fiberStab.mp a.2
    simp only [Set.mem_ofPred_eq, Subgroup.smul_def] at *
    omega

lemma isTreeDist_fiber (v : V) : IsTreeDist fun x y : fiber he hd v ↦ d x y := by
  have hmem {a b x : V} (ha : e v a = 0) (hb : e v b = 0) (hx : Btw d a x b) : e v x = 0 := by
    have := he.add _ _ _ hx; have := he.triangle hd v a x; have := he.triangle hd a v b
    have := he.comm a v
    omega
  constructor
  · exact fun x y ↦ (hd.eq_zero_iff _ _).trans Subtype.ext_iff.symm
  · exact fun x y ↦ hd.comm _ _
  · exact fun x y z ↦ hd.triangle _ _ _
  · intro a b c
    obtain ⟨m, h1, h2, h3⟩ := hd.exists_median (a : V) b c
    exact ⟨⟨m, hmem a.2 b.2 h1⟩, h1, h2, h3⟩
  · exact fun a b c x hx ↦ hd.btw_or (a : V) b c x hx
  · intro a b hab
    obtain ⟨x, h1, h2⟩ := hd.exists_step (a : V) b fun h ↦ hab (Subtype.ext h)
    exact ⟨⟨x, hmem a.2 b.2 h2⟩, h1, h2⟩

lemma isTreeAction_fiber (hF : IsTreeAction F d) (v : V) :
    IsTreeAction (fiberStab he hd v) fun x y : fiber he hd v ↦ d x y := by
  constructor
  · exact fun γ x y ↦ hF.dist_smul (γ : F) x y
  · exact fun γ x hx ↦ Subtype.ext (hF.free (γ : F) x (congrArg Subtype.val hx))
  · exact fun x n ↦ (hF.finite_ball (x : V) n).preimage Subtype.val_injective.injOn
  · obtain ⟨S, hS, hS'⟩ := hF.exists_finite
    have h (s : V) : ∃ γ : F, (∃ γ : F, e v (γ • s) = 0) → e v (γ • s) = 0 := by
      by_cases hs : ∃ γ : F, e v (γ • s) = 0
      · exact ⟨hs.choose, fun _ ↦ hs.choose_spec⟩
      · exact ⟨1, fun h ↦ absurd h hs⟩
    choose g hg using h
    refine ⟨_, (hS.image fun s ↦ g s • s).preimage Subtype.val_injective.injOn, fun x ↦ ?_⟩
    obtain ⟨γ, hγ⟩ := hS' x
    have hx : e v x = 0 := x.2
    have h1 := hg (γ • x) ⟨γ⁻¹, by rwa [inv_smul_smul]⟩
    have h2 : g (γ • x) * γ ∈ fiberStab he hd v := by
      rw [← mul_smul] at h1
      have h2 := he.triangle hd v ((g (γ • (x : V)) * γ) • (x : V)) ((g (γ • (x : V)) * γ) • v)
      rw [h1, he.smul, he.comm x v, hx] at h2
      exact Nat.le_zero.mp h2
    exact ⟨⟨_, h2⟩, ⟨_, hγ, (mul_smul _ _ _).symm⟩⟩

/-- The translates of `v` by its stabilizer are coarsely dense in the fiber of `v`. -/
lemma exists_dist_smul_le (hF : IsTreeAction F d) (v : V) :
    ∃ R, ∀ x, e v x = 0 → ∃ a ∈ fiberStab he hd v, d x (a • v) ≤ R := by
  obtain ⟨S, hS, hS'⟩ := (isTreeAction_fiber he hd hF v).exists_finite
  obtain ⟨R, hR⟩ := (hS.image fun x : fiber he hd v ↦ d x v).bddAbove
  refine ⟨R, fun x hx ↦ ?_⟩
  obtain ⟨a, ha⟩ := hS' ⟨x, hx⟩
  refine ⟨a⁻¹, inv_mem a.2, ?_⟩
  have h1 := hR ⟨_, ha, rfl⟩
  have h2 := hF.dist_smul (a : F) x ((a : F)⁻¹ • v)
  rw [smul_inv_smul] at h2
  exact h2.symm.trans_le h1

lemma mem_fiberStab_iff {v x : V} (hx : e v x = 0) {γ : F} :
    γ ∈ fiberStab he hd v ↔ e x (γ • x) = 0 := by
  rw [mem_fiberStab]
  have := he.smul γ v x
  have := he.triangle hd v x (γ • v); have := he.triangle hd x (γ • x) (γ • v)
  have := he.triangle hd x v (γ • x); have := he.triangle hd v (γ • v) (γ • x)
  have := he.comm v x; have := he.comm (γ • v) (γ • x)
  constructor <;> intro <;> omega

include he hd in
/-- A nontrivial element stabilizes at most one fiber. -/
lemma eq_zero_of_mem_fiberStab (hF : IsTreeAction F d) {v w : V} {a : F} (ha : a ≠ 1)
    (hv : e v (a • v) = 0) (hw : e w (a • w) = 0) : e v w = 0 := by
  classical
  by_contra hvw
  -- Take the shortest segment between the two fibers.
  have hex : ∃ n, ∃ p q, e v p = 0 ∧ e w q = 0 ∧ d p q = n :=
    ⟨_, v, w, he.self hd v, he.self hd w, rfl⟩
  obtain ⟨p, q, hp, hq, hpq⟩ := Nat.find_spec hex
  have hmin (p' q' : V) (hp' : e v p' = 0) (hq' : e w q' = 0) : d p q ≤ d p' q' :=
    hpq.trans_le (Nat.find_min' hex ⟨p', q', hp', hq', rfl⟩)
  have hap := (mem_fiberStab_iff he hd hp).mp hv
  have haq := (mem_fiberStab_iff he hd hq).mp hw
  have hne : p ≠ q := by
    rintro rfl
    have := he.triangle hd v p w; have := he.comm p w; omega
  have h1 : Btw d (a • p) p q := by
    obtain ⟨m, h1, h2, h3⟩ := hd.exists_median p (a • p) q
    have := he.add _ _ _ h1
    have := he.triangle hd v p m
    have h4 := hmin m q (by omega) hq
    have h5 : p = m := (hd.eq_zero_iff _ _).mp (by unfold Btw at h3; omega)
    exact h5 ▸ h2
  have h2 : Btw d p q (a • q) := by
    obtain ⟨m, h1, h2, h3⟩ := hd.exists_median q (a • q) p
    have := he.add _ _ _ h1
    have := he.triangle hd w q m
    have h4 := hmin p m hp (by omega)
    have h5 : q = m := (hd.eq_zero_iff _ _).mp (by
      have := hd.comm q m; have := hd.comm m p; have := hd.comm q p
      unfold Btw at h3; omega)
    rw [← h5] at h2
    exact hd.symm h2
  have h3 := (hd.concat h1 h2 hne).2
  have h4 := hF.dist_smul a p q
  refine ha (hF.free a p ((hd.eq_zero_iff _ _).mp ?_))
  unfold Btw at h1 h2 h3
  have := (hd.concat h1 h2 hne).1
  unfold Btw at this
  omega

end Fiber

/-- The iterates of `δ • h^r`. -/
lemma exists_iterate_smul (hh : ∀ (γ : F) x, h (γ • x) = α γ • h x) (δ : F) (r n : ℕ) :
    ∃ δ' : F, (MulAut.conj δ * α ^ r) ^ n = MulAut.conj δ' * α ^ (r * n) ∧
      ∀ x, (fun x ↦ δ • h^[r] x)^[n] x = δ' • h^[r * n] x := by
  induction n with
  | zero => exact ⟨1, by simp, by simp⟩
  | succ n ih =>
    obtain ⟨δ', h1, h2⟩ := ih
    refine ⟨δ * (α ^ r) δ', ?_, fun x ↦ ?_⟩
    · ext x
      rw [pow_succ', h1, mul_add, mul_one, add_comm, pow_add]
      simp [mul_assoc]
    · rw [Function.iterate_succ_apply', h2, iterate_smul hh, mul_smul, mul_add, mul_one, add_comm,
        Function.iterate_add_apply]

/-- Some power of `h` sends every fiber with a nontrivial stabilizer to a translate of itself. -/
theorem IsTopStratum.exists_pow_fiber [Group.FG F] [Group.ResiduallyFinite F]
    (hT : IsTopStratum α d e h) :
    ∃ r, 1 ≤ r ∧ ∀ v, fiberStab hT.count hT.dist v ≠ ⊥ → ∃ δ : F, e v (δ • h^[r] v) = 0 := by
  have hd := hT.dist
  have hF := hT.action
  have he := hT.count
  have hmap (n : ℕ) {x y : V} (hxy : e x y = 0) : e (h^[n] x) (h^[n] y) = 0 := by
    induction n with
    | zero => exact hxy
    | succ n ih =>
      rw [Function.iterate_succ_apply', Function.iterate_succ_apply']
      exact he.map_eq_zero hd hT.map_eq_zero _ _ ih
  -- The orbits of fibers.
  let s : Setoid V :=
    { r x y := ∃ γ : F, e x (γ • y) = 0
      iseqv :=
        { refl x := ⟨1, by rw [one_smul, he.self hd]⟩
          symm {x y} := fun ⟨γ, hγ⟩ ↦ ⟨γ⁻¹, by
            rw [← he.smul γ, smul_inv_smul, he.comm]; exact hγ⟩
          trans {x y z} := fun ⟨γ, hγ⟩ ⟨δ, hδ⟩ ↦ ⟨γ * δ, by
            have := he.triangle hd x (γ • y) (γ • δ • z)
            have := he.smul γ y (δ • z)
            rw [mul_smul]; omega⟩ } }
  have hfin : Finite (Quotient s) := by
    obtain ⟨S, hS, hS'⟩ := hF.exists_finite
    have := hS.to_subtype
    refine Finite.of_surjective (fun x : S ↦ Quotient.mk s x) fun q ↦ ?_
    obtain ⟨x, rfl⟩ := Quotient.exists_rep q
    obtain ⟨γ, hγ⟩ := hS' x
    exact ⟨⟨_, hγ⟩, Quotient.sound ⟨γ, he.self hd _⟩⟩
  let f : Quotient s → Quotient s := Quotient.map h fun x y ⟨γ, hγ⟩ ↦ ⟨α γ, by
    have := hmap 1 hγ
    simpa [hT.smul] using this⟩
  have hf (n : ℕ) (x : V) : f^[n] (Quotient.mk s x) = Quotient.mk s (h^[n] x) := by
    induction n with
    | zero => rfl
    | succ n ih => rw [Function.iterate_succ_apply', ih, Function.iterate_succ_apply']; rfl
  -- Some power of the induced map is idempotent.
  obtain ⟨r, hr, hidem⟩ : ∃ r, 1 ≤ r ∧ ∀ q, f^[r + r] q = f^[r] q := by
    obtain ⟨i, j, hne, hij⟩ := Finite.exists_ne_map_eq_of_infinite fun n : ℕ ↦ f^[n]
    wlog hlt : i < j generalizing i j
    · exact this j i hne.symm hij.symm (by omega)
    have hp (k n : ℕ) (hn : i ≤ n) : f^[n + (j - i) * k] = f^[n] := by
      induction k with
      | zero => rfl
      | succ k ih =>
        obtain ⟨a, rfl⟩ := Nat.exists_eq_add_of_le' hn
        rw [show a + i + (j - i) * (k + 1) = a + (j - i) * k + j by rw [mul_add]; omega,
          Function.iterate_add, ← show f^[i] = f^[j] from hij, ← Function.iterate_add, ← ih]
        congr 1; omega
    have hr : i + 1 ≤ (j - i) * (i + 1) := Nat.le_mul_of_pos_left _ (by omega)
    exact ⟨(j - i) * (i + 1), by omega, fun q ↦ congrFun (hp _ _ (by omega)) q⟩
  refine ⟨r, hr, fun v hv ↦ ?_⟩
  set z := h^[r] v with hz
  obtain ⟨γ, hγ⟩ : ∃ γ : F, e z (γ • h^[r] z) = 0 := by
    have h1 := (hidem (Quotient.mk s v)).symm
    rw [hf, hf, Function.iterate_add_apply] at h1
    exact Quotient.exact h1
  obtain ⟨⟨a, ha⟩, ha1⟩ := Subgroup.ne_bot_iff_exists_ne_one.mp hv
  replace ha1 : a ≠ 1 := fun h ↦ ha1 (Subtype.ext h)
  -- A conjugate of `α ^ r` preserves the stabilizer of the fiber of `z`.
  obtain ⟨ρ, hρ⟩ := exists_retraction he hd hF z
  have h1 : ∀ b ∈ fiberStab he hd z, (MulAut.conj γ * α ^ r) b ∈ fiberStab he hd z := by
    intro b hb
    rw [mem_fiberStab_iff he hd hγ]
    have h2 := hmap r hb
    rw [iterate_smul hT.smul, ← he.smul γ] at h2
    simpa [mul_smul] using h2
  have h2 : (α ^ r) a ∈ fiberStab he hd z := by
    have h2 := hmap r ha
    rwa [iterate_smul hT.smul] at h2
  have h3 := mem_of_map_mem ρ hρ _ h1 h2
  refine ⟨((α ^ r)⁻¹ γ), eq_zero_of_mem_fiberStab he hd hF ha1 ha ?_⟩
  rw [mem_fiberStab] at h3
  rw [← he.smul ((α ^ r)⁻¹ γ)⁻¹, inv_smul_smul]
  simpa [mul_smul] using h3

/-- Growth under `h ^ m` or `h' ^ m` of the segments from `v` in its fiber. -/
def GrowsAt (d e : V → V → ℕ) (h h' : V → V) (v : V) (M : ℕ) : Prop :=
  ∀ q, 3 ≤ q → ∃ W D,
    (∀ x, e v x = 0 → W ≤ d v x →
      6 * d v x ≤ max (d (h^[M * q] v) (h^[M * q] x)) (d (h'^[M * q] v) (h'^[M * q] x))) ∧
    ∃ w, ∀ x, e v x = 0 → ∃ p, e w p = 0 ∧ d (h'^[M * q] x) p ≤ D

lemma GrowsAt.mul {v : V} {M : ℕ} (hv : GrowsAt d e h h' v M) {N : ℕ} (hN : 1 ≤ N) :
    GrowsAt d e h h' v (M * N) := fun q hq ↦ by
  rw [mul_assoc]
  exact hv _ (hq.trans (Nat.le_mul_of_pos_left _ hN))

/-- The displacements of two points differ by at most twice their distance. -/
lemma dist_smul_le_add (hd : IsTreeDist d) (hF : IsTreeAction F d) (γ : F) (x y : V) :
    d x (γ • x) ≤ d y (γ • y) + 2 * d x y := by
  have := hd.triangle x y (γ • x); have := hd.triangle y (γ • y) (γ • x)
  have := hF.dist_smul γ y x; have := hd.comm x y
  omega

lemma IsTopStratum.exists_growsAt [Group.FG F] [Group.ResiduallyFinite F]
    (hT : IsTopStratum α d e h) (hα : IsAtoroidal α)
    (hh' : ∀ (γ : F) x, h' (γ • x) = α⁻¹ γ • h' x) (v : V)
    (IH : ∀ β : MulAut (fiberStab hT.count hT.dist v), IsAtoroidal β →
      Expands β fun a ↦ d v ((a : F) • v)) : ∃ M, 1 ≤ M ∧ GrowsAt d e h h' v M := by
  have hd := hT.dist
  have hF := hT.action
  have he := hT.count
  obtain ⟨R, hR⟩ := exists_dist_smul_le he hd hF v
  by_cases hv : fiberStab he hd v = ⊥
  · -- The fiber is finite.
    refine ⟨1, le_rfl, fun q _ ↦ ?_⟩
    have hR' (x : V) (hx : e v x = 0) : d x v ≤ R := by
      obtain ⟨a, ha, h1⟩ := hR x hx
      rw [hv, Subgroup.mem_bot] at ha
      rwa [ha, one_smul] at h1
    obtain ⟨K, hK⟩ := exists_lipschitz hd hF (iterate_smul hh' (1 * q))
    refine ⟨R + 1, K * R, fun x hx h1 ↦ ?_, h'^[1 * q] v, fun x hx ↦ ⟨_, he.self hd _, ?_⟩⟩
    · have := hR' x hx; have := hd.comm x v; omega
    · exact (hK x v).trans (Nat.mul_le_mul_left K (hR' x hx))
  obtain ⟨r, hr, hr'⟩ := hT.exists_pow_fiber
  obtain ⟨δ, hδ⟩ := hr' v hv
  set β₀ : MulAut F := MulAut.conj δ * α ^ r with hβ₀
  obtain ⟨ρ, hρ⟩ := exists_retraction he hd hF v
  have hmap (n : ℕ) {x y : V} (hxy : e x y = 0) : e (h^[n] x) (h^[n] y) = 0 := by
    induction n with
    | zero => exact hxy
    | succ n ih =>
      rw [Function.iterate_succ_apply', Function.iterate_succ_apply']
      exact he.map_eq_zero hd hT.map_eq_zero _ _ ih
  have h1 : ∀ b ∈ fiberStab he hd v, β₀ b ∈ fiberStab he hd v := by
    intro b hb
    rw [mem_fiberStab_iff he hd hδ]
    have h2 := hmap r hb
    rw [iterate_smul hT.smul, ← he.smul δ] at h2
    simpa [hβ₀, mul_smul] using h2
  let β : MulAut (fiberStab he hd v) :=
    { toFun a := ⟨β₀ a, h1 a a.2⟩
      invFun a := ⟨β₀⁻¹ a, mem_of_map_mem ρ hρ _ h1 a.2⟩
      left_inv a := by simp
      right_inv a := by simp
      map_mul' a b := by ext; simp }
  have hβ (n : ℕ) (a : fiberStab he hd v) : ((β ^ n) a : F) = (β₀ ^ n) a := by
    induction n with
    | zero => rfl
    | succ n ih => rw [pow_succ', pow_succ', MulAut.mul_apply, MulAut.mul_apply, ← ih]; rfl
  have hβ' (n : ℕ) (a : fiberStab he hd v) : ((β ^ n)⁻¹ a : F) = (β₀ ^ n)⁻¹ a := by
    rw [← MulEquiv.injective (β₀ ^ n) |>.eq_iff, MulAut.apply_inv_self, ← hβ,
      MulAut.apply_inv_self]
  have hβα : IsAtoroidal β := by
    intro n hn w hw u h2
    obtain ⟨δ', h3, -⟩ := exists_iterate_smul hT.smul δ r n
    have h4 := congrArg Subtype.val h2
    rw [hβ, h3] at h4
    refine hα (r * n) (Nat.mul_pos hr hn) w (fun h ↦ hw (Subtype.ext h)) (δ'⁻¹ * u) ?_
    simp only [MulAut.mul_apply, MulAut.conj_apply, Subgroup.coe_mul, Subgroup.coe_inv] at h4
    rw [mul_inv_rev, inv_inv]
    calc _ = δ'⁻¹ * (δ' * (α ^ (r * n)) w * δ'⁻¹) * δ' := by group
      _ = _ := by rw [h4]; group
  obtain ⟨M, hM, D₀, hD₀⟩ := IH β hβα
  refine ⟨r * M, Nat.mul_pos hr hM, fun q hq ↦ ?_⟩
  rw [mul_assoc]
  set n := M * q with hn
  set m := r * n with hm
  obtain ⟨δ', h3, h4⟩ := exists_iterate_smul hT.smul δ r n
  set ε : F := (α ^ m)⁻¹ δ'⁻¹ with hε
  obtain ⟨K₁, hK₁⟩ := exists_lipschitz hd hF (iterate_smul hT.smul m)
  obtain ⟨K₂, hK₂⟩ := exists_lipschitz hd hF (iterate_smul hh' m)
  -- The forward and the backward images of `a • v`.
  have hfor (a : F) : d v ((β₀ ^ n) a • v) ≤
      d (h^[m] v) (h^[m] (a • v)) + 2 * d v (δ' • h^[m] v) := by
    have h5 := dist_smul_le_add hd hF ((β₀ ^ n) a) v (δ' • h^[m] v)
    have h6 : (β₀ ^ n) a • δ' • h^[m] v = δ' • h^[m] (a • v) := by
      rw [h3, MulAut.mul_apply, MulAut.conj_apply, mul_smul, mul_smul, inv_smul_smul,
        ← iterate_smul hT.smul]
    rwa [h6, hF.dist_smul] at h5
  have hinv (a : F) : (β₀ ^ n)⁻¹ a = ε * (α⁻¹ ^ m) a * ε⁻¹ := by
    rw [h3, mul_inv_rev, MulAut.mul_apply, ← map_inv, MulAut.conj_apply, inv_inv, map_mul,
      map_mul, hε, inv_pow, ← map_inv (α ^ m)⁻¹ δ'⁻¹, inv_inv]
  have hback (a : F) : d v ((β₀ ^ n)⁻¹ a • v) ≤
      d (h'^[m] v) (h'^[m] (a • v)) + 2 * d v (ε • h'^[m] v) := by
    have h5 := dist_smul_le_add hd hF ((β₀ ^ n)⁻¹ a) v (ε • h'^[m] v)
    have h6 : (β₀ ^ n)⁻¹ a • ε • h'^[m] v = ε • h'^[m] (a • v) := by
      rw [hinv, mul_smul, mul_smul, inv_smul_smul, ← iterate_smul hh']
    rwa [h6, hF.dist_smul] at h5
  set κ := 2 * d v (δ' • h^[m] v) + 2 * d v (ε • h'^[m] v) with hκ
  refine ⟨D₀ + 9 * R + κ + K₁ * R + K₂ * R, K₂ * R + d (h'^[m] v) (ε⁻¹ • v), fun x hx hxW ↦ ?_,
    ε⁻¹ • v, fun x hx ↦ ?_⟩
  · obtain ⟨a, ha, hxa⟩ := hR x hx
    have h5 := hd.triangle v (a • v) x
    have h6 := hd.comm x (a • v)
    have h7 := hD₀ q ⟨a, ha⟩ (show D₀ ≤ d v (a • v) by omega)
    simp only [← hn, hβ, hβ'] at h7
    have h8 : 8 * d v (a • v) ≤ 2 ^ q * d v (a • v) :=
      Nat.mul_le_mul_right _ (Nat.pow_le_pow_right (n := 2) (by omega) hq)
    have h9 := hfor a
    have h10 := hback a
    have h11 := (hK₁ x (a • v)).trans (Nat.mul_le_mul_left K₁ hxa)
    have h12 := (hK₂ x (a • v)).trans (Nat.mul_le_mul_left K₂ hxa)
    have h13 := hd.triangle (h^[m] v) (h^[m] x) (h^[m] (a • v))
    have h14 := hd.triangle (h'^[m] v) (h'^[m] x) (h'^[m] (a • v))
    rcases le_max_iff.mp h7 with h7 | h7
    · exact le_max_of_le_left (by omega)
    · exact le_max_of_le_right (by omega)
  · obtain ⟨a, ha, hxa⟩ := hR x hx
    refine ⟨ε⁻¹ • ((β₀ ^ n)⁻¹ a • v), ?_, ?_⟩
    · rw [he.smul]
      have := (((β ^ n)⁻¹ ⟨a, ha⟩).2 : _ ∈ fiberStab he hd v)
      rw [hβ'] at this
      exact this
    · have h11 := (hK₂ x (a • v)).trans (Nat.mul_le_mul_left K₂ hxa)
      have h12 := hd.triangle (h'^[m] x) (h'^[m] (a • v)) (ε⁻¹ • ((β₀ ^ n)⁻¹ a • v))
      have h13 : d (h'^[m] (a • v)) (ε⁻¹ • ((β₀ ^ n)⁻¹ a • v)) = d (h'^[m] v) (ε⁻¹ • v) := by
        rw [hinv, mul_smul, mul_smul, inv_smul_smul, iterate_smul hh', hF.dist_smul]
      omega

/-- The segments in all fibers grow. -/
theorem IsTopStratum.exists_fiberGrows [Group.FG F] [Group.ResiduallyFinite F]
    (hT : IsTopStratum α d e h) (hα : IsAtoroidal α)
    (hh' : ∀ (γ : F) x, h' (γ • x) = α⁻¹ γ • h' x)
    (IH : ∀ v, ∀ β : MulAut (fiberStab hT.count hT.dist v), IsAtoroidal β →
      Expands β fun a ↦ d v ((a : F) • v)) :
    ∃ M, 1 ≤ M ∧ ∀ q, 3 ≤ q → ∃ W D, FiberGrows d e h^[M * q] h'^[M * q] W ∧
      NearFiber d e h'^[M * q] D := by
  classical
  have hF := hT.action
  have he := hT.count
  choose M hM hM' using fun v ↦ hT.exists_growsAt hα hh' v (IH v)
  obtain ⟨S, hS, hS'⟩ := hF.exists_finite
  -- A common multiple for the finitely many orbits.
  have hall (s : V) (hs : s ∈ S) : GrowsAt d e h h' s (∏ s ∈ hS.toFinset, M s) := by
    have h1 := Finset.mul_prod_erase hS.toFinset M (hS.mem_toFinset.mpr hs)
    rw [← h1]
    exact (hM' s).mul (Finset.one_le_prod fun i _ ↦ hM i)
  refine ⟨∏ s ∈ hS.toFinset, M s, Finset.one_le_prod fun i _ ↦ hM i, fun q hq ↦ ?_⟩
  set m := (∏ s ∈ hS.toFinset, M s) * q with hm
  choose! W D h1 w h2 using fun s hs ↦ hall s hs q hq
  obtain ⟨W', hW'⟩ := (hS.image W).bddAbove
  obtain ⟨D', hD'⟩ := (hS.image D).bddAbove
  refine ⟨W', D', fun x y hxy hW ↦ ?_, fun x y hxy ↦ ?_⟩
  · obtain ⟨γ, hγ⟩ := hS' x
    have h3 := h1 _ hγ (γ • y) ((he.smul γ x y).trans hxy)
      ((hW' ⟨_, hγ, rfl⟩).trans (hW.trans_eq (hF.dist_smul γ x y).symm))
    simpa only [iterate_smul hT.smul, iterate_smul hh', hF.dist_smul] using h3
  · obtain ⟨γ, hγ⟩ := hS' x
    obtain ⟨p, hp, hp'⟩ := h2 _ hγ (γ • x) (he.self hT.dist _)
    obtain ⟨p', hq, hq'⟩ := h2 _ hγ (γ • y) ((he.smul γ x y).trans hxy)
    have h3 := hD' ⟨_, hγ, rfl⟩
    refine ⟨((α⁻¹ ^ m) γ)⁻¹ • p, ((α⁻¹ ^ m) γ)⁻¹ • p', ?_, ?_, ?_⟩
    · have := he.triangle hT.dist p (w (γ • x)) p'
      have := he.comm p (w (γ • x))
      rw [he.smul]; omega
    · rw [← hF.dist_smul ((α⁻¹ ^ m) γ), smul_inv_smul, ← iterate_smul hh']; exact hp'.trans h3
    · rw [← hF.dist_smul ((α⁻¹ ^ m) γ), smul_inv_smul, ← iterate_smul hh']; exact hq'.trans h3

end Gersten.Brinkmann
