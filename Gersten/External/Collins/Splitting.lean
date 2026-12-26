module

public import Gersten.External.Collins.Elliptic
public import Gersten.Magnus.Statement
import Mathlib.Tactic.Group
import Mathlib.Tactic.Ring

/-!
# The Magnus splitting

Let `m` be a weight and `y` a letter. For each other letter `x` we take the letters `x_j` with
`lo x ≤ j ≤ hi x`, which stand for `y ^ j * x * y ^ (-j - m x)`. A relator `r₀` in these letters
gives a relator `flat r₀` in the old letters, whose group is an HNN extension of `⟨x_j | r₀⟩` with
stable letter `y`.
-/

public section

open HNNExtension

namespace Gersten.Collins

variable {ι : Type} (m : ι → ℤ) (y : ι) (lo hi : ι → ℤ)

/-- The letters `x_j` of the vertex group. -/
abbrev Layer : Type := {p : ι × ℤ // p.1 ≠ y ∧ lo p.1 ≤ p.2 ∧ p.2 ≤ hi p.1}

/-- The letters `x_j` such that `x_{j+1}` is also a letter of the vertex group. -/
abbrev LowerLayer : Type := {p : ι × ℤ // p.1 ≠ y ∧ lo p.1 ≤ p.2 ∧ p.2 < hi p.1}

variable {y lo hi}

/-- The letter `x_{j+1}`. -/
@[expose] def up (p : LowerLayer y lo hi) : Layer y lo hi :=
  ⟨(p.1.1, p.1.2 + 1), p.2.1, by have := p.2.2.1; dsimp only; omega, p.2.2.2⟩

/-- The letter `x_j`. -/
@[expose] def down (p : LowerLayer y lo hi) : Layer y lo hi := ⟨p.1, p.2.1, p.2.2.1, p.2.2.2.le⟩

/-- Replace `x_j` by `y ^ j * x * y ^ (-j - m x)`. -/
@[expose] def flat : FreeGroup (Layer y lo hi) →* FreeGroup ι :=
  FreeGroup.lift fun p ↦ .of y ^ p.1.2 * .of p.1.1 * .of y ^ (-p.1.2 - m p.1.1)

@[simp] lemma flat_of (p : Layer y lo hi) : flat m (.of p) =
    .of y ^ p.1.2 * .of p.1.1 * .of y ^ (-p.1.2 - m p.1.1) := FreeGroup.lift_apply_of

variable {m} {r₀ : FreeGroup (Layer y lo hi)}

/-- The homomorphism that sends letters to letters. -/
@[expose] def letters (e : LowerLayer y lo hi → Layer y lo hi) :
    FreeGroup (LowerLayer y lo hi) →* PresentedGroup {r₀} :=
  (PresentedGroup.mk _).comp (FreeGroup.map e)

lemma letters_of (e : LowerLayer y lo hi → Layer y lo hi) (p) :
    letters (r₀ := r₀) e (.of p) = .of (e p) := by simp [letters, PresentedGroup.of]

/-- The HNN extension of `mag:splitting` for a weight. -/
theorem exists_mulEquiv_hnnExtension {r : FreeGroup ι} (hr : flat m r₀ = r)
    (hlohi : ∀ x, lo x ≤ hi x)
    (h : (letters (r₀ := r₀) down).ker = (letters (r₀ := r₀) up).ker) :
    ∃ F : HNNExtension (PresentedGroup {r₀}) (letters down).range (letters up).range
        ((letters down).rangeEquivRange (letters up) h) ≃* PresentedGroup {r},
      F t = .of y ∧ ∀ w, F (of (.mk _ w)) = .mk _ (flat m w) := by
  subst hr
  let E := HNNExtension (PresentedGroup {r₀}) (letters down).range (letters up).range
    ((letters down).rangeEquivRange (letters up) h)
  -- the homomorphism from the HNN extension
  let f : PresentedGroup {r₀} →* PresentedGroup {flat m r₀} :=
    QuotientGroup.map _ _ (flat m) <| Subgroup.normalClosure_le_normal <| by
      rintro _ rfl
      exact Subgroup.subset_normalClosure rfl
  have hf (w) : f (.mk _ w) = .mk _ (flat m w) := rfl
  let Ψ : E →* PresentedGroup {flat m r₀} := HNNExtension.lift f (.of y) fun a ↦ by
    obtain ⟨w, rfl⟩ := (letters down).rangeRestrict_surjective a
    rw [MonoidHom.rangeEquivRange_rangeRestrict, MonoidHom.coe_rangeRestrict,
      MonoidHom.coe_rangeRestrict]
    have : ((MulAut.conj (.of y)).toMonoidHom.comp f).comp (letters down) =
        f.comp (letters up) := by
      ext p
      change MulAut.conj (.of y) (.mk _ (flat m (FreeGroup.map down (.of p)))) =
        PresentedGroup.mk _ (flat m (FreeGroup.map up (.of p)))
      simp only [FreeGroup.map.of, flat_of, down, up, map_mul, map_zpow,
        PresentedGroup.of, MulAut.conj_apply]
      group
    have := DFunLike.congr_fun this w
    simp only [MonoidHom.comp_apply, MulEquiv.coe_toMonoidHom, MulAut.conj_apply] at this
    rw [← this]
    group
  -- the homomorphism to the HNN extension
  let Θ₀ : FreeGroup ι →* E := by
    classical
    exact FreeGroup.lift fun x ↦ if hx : x = y then t else
      t ^ (-lo x) * of (.of ⟨(x, lo x), hx, le_rfl, hlohi x⟩) * t ^ (lo x + m x)
  have hΘy : Θ₀ (.of y) = t := by simp [Θ₀]
  have hshift (x) (hx : x ≠ y) (n : ℕ) (hn : lo x + n ≤ hi x) :
      (t ^ n * of (.of ⟨(x, lo x), hx, le_rfl, hlohi x⟩) * (t ^ n)⁻¹ : E) =
        of (.of ⟨(x, lo x + n), hx, by dsimp only; omega, hn⟩) := by
    induction n with
    | zero => simp
    | succ n ih =>
      push_cast at hn
      let p : LowerLayer y lo hi := ⟨(x, lo x + n), hx, by dsimp only; omega, by dsimp only; omega⟩
      have h1 := t_mul_of (φ := (letters down).rangeEquivRange (letters up) h)
        ((letters down).rangeRestrict (.of p))
      rw [MonoidHom.rangeEquivRange_rangeRestrict, MonoidHom.coe_rangeRestrict,
        MonoidHom.coe_rangeRestrict, letters_of, letters_of] at h1
      have h2 : (t * of (.of (down p)) : E) = of (.of (up p)) * t := h1
      rw [pow_succ', mul_inv_rev, mul_assoc t, mul_assoc t, ← mul_assoc _ _ t⁻¹, ih (by omega)]
      rw [← mul_assoc]
      refine mul_inv_eq_iff_eq_mul.mpr (h2.trans ?_)
      congr 3
      refine Subtype.ext (Prod.ext rfl ?_)
      simp [p, up, add_assoc]
  have hΘ (w) : Θ₀ (flat m w) = of (.mk _ w) := by
    refine DFunLike.congr_fun (f := Θ₀.comp (flat m)) (g := of.comp (PresentedGroup.mk _))
      (FreeGroup.ext_hom _ _ fun p ↦ ?_) w
    obtain ⟨⟨x, j⟩, hx, hj, hj'⟩ := p
    dsimp only at hx hj hj'
    obtain ⟨n, rfl⟩ := Int.le.dest hj
    have h1 : Θ₀ (.of x) = t ^ (-lo x) * of (.of ⟨(x, lo x), hx, le_rfl, hlohi x⟩) *
        t ^ (lo x + m x) := by simp [Θ₀, show x ≠ y from hx]
    have h2 := hshift x hx n hj'
    simp only [MonoidHom.comp_apply, flat_of, map_mul, map_zpow, hΘy, h1]
    refine Eq.trans ?_ h2
    group
  let Θ : PresentedGroup {flat m r₀} →* E := QuotientGroup.lift _ Θ₀ <|
    Subgroup.normalClosure_le_normal <| by
      rintro _ rfl
      rw [SetLike.mem_coe, MonoidHom.mem_ker, hΘ, PresentedGroup.mk_eq_one_iff.mpr
        (Subgroup.subset_normalClosure rfl), map_one]
  have hΘ' (w) : Θ (.mk _ w) = Θ₀ w := rfl
  have hΨt : Ψ t = .of y := HNNExtension.lift_t ..
  have hΨ (w) : Ψ (of (.mk _ w)) = .mk _ (flat m w) := HNNExtension.lift_of ..
  refine ⟨MonoidHom.toMulEquiv Ψ Θ ?_ ?_, hΨt, hΨ⟩
  · refine HNNExtension.hom_ext ?_ ?_
    · refine MonoidHom.ext fun x ↦ ?_
      obtain ⟨w, rfl⟩ := PresentedGroup.mk_surjective _ x
      exact (congrArg Θ (hΨ w)).trans (hΘ w)
    · exact (congrArg Θ hΨt).trans hΘy
  · refine PresentedGroup.ext fun x ↦ ?_
    change Ψ (Θ₀ (.of x)) = .of x
    by_cases hx : x = y
    · rw [hx, hΘy, hΨt]
    · have h1 : Θ₀ (.of x) = t ^ (-lo x) * of (.of ⟨(x, lo x), hx, le_rfl, hlohi x⟩) *
          t ^ (lo x + m x) := by simp [Θ₀, hx]
      have h2 := hΨ (.of ⟨(x, lo x), hx, le_rfl, hlohi x⟩)
      rw [flat_of] at h2
      rw [h1, map_mul, map_mul, map_zpow, map_zpow, hΨt]
      refine (congrArg (fun z ↦ PresentedGroup.of y ^ (-lo x) * z * PresentedGroup.of y ^
        (lo x + m x)) h2).trans ?_
      simp only [map_mul, map_zpow, PresentedGroup.of]
      group

/-- The letters `x_j` with `x ∈ X`. -/
@[expose] def layerSet (X : Set ι) : Set (Layer y lo hi) := {p | p.1.1 ∈ X}

/-- The splitting is compatible with the subgroups generated by letters. -/
theorem map_withStable {r : FreeGroup ι} (hr : flat m r₀ = r) (hlohi : ∀ x, lo x ≤ hi x)
    {A B : Subgroup (PresentedGroup {r₀})} {φ : A ≃* B}
    (F : HNNExtension (PresentedGroup {r₀}) A B φ ≃* PresentedGroup {r})
    (hFt : F t = .of y) (hF : ∀ w, F (of (.mk _ w)) = .mk _ (flat m w)) {X : Set ι} (hy : y ∈ X) :
    (withStable φ (letterSubgroup r₀ (layerSet X))).map F.toMonoidHom =
      letterSubgroup r X := by
  subst hr
  have hyX : (.of y : PresentedGroup {flat m r₀}) ∈ letterSubgroup (flat m r₀) X :=
    Subgroup.subset_closure ⟨y, hy, rfl⟩
  have hp (p : Layer y lo hi) : F (of (.of p)) =
      .of y ^ p.1.2 * .of p.1.1 * .of y ^ (-p.1.2 - m p.1.1) :=
    (hF (.of p)).trans (by simp only [flat_of, map_mul, map_zpow]; rfl)
  refine le_antisymm ?_ ?_
  · rw [Subgroup.map_le_iff_le_comap, withStable, sup_le_iff, Subgroup.map_le_iff_le_comap,
      letterSubgroup, Subgroup.closure_le, Subgroup.zpowers_le]
    refine ⟨?_, by simpa [hFt] using hyX⟩
    rintro _ ⟨p, hpX, rfl⟩
    change F (of (.of p)) ∈ letterSubgroup (flat m r₀) X
    rw [hp]
    exact mul_mem (mul_mem (zpow_mem hyX _) (Subgroup.subset_closure ⟨_, hpX, rfl⟩))
      (zpow_mem hyX _)
  · rw [letterSubgroup, Subgroup.closure_le]
    rintro _ ⟨x, hx, rfl⟩
    have ht : (.of y : PresentedGroup {flat m r₀}) ∈
        (withStable φ (letterSubgroup r₀ (layerSet X))).map F.toMonoidHom := ⟨t, t_mem, hFt⟩
    by_cases hxy : x = y
    · exact hxy ▸ ht
    · have h1 := hp ⟨(x, lo x), hxy, le_rfl, hlohi x⟩
      have h2 : F (of (.of ⟨(x, lo x), hxy, le_rfl, hlohi x⟩)) ∈
          (withStable φ (letterSubgroup r₀ (layerSet X))).map F.toMonoidHom :=
        ⟨_, of_mem (Subgroup.subset_closure ⟨_, hx, rfl⟩), rfl⟩
      rw [h1] at h2
      have h3 := mul_mem (mul_mem (zpow_mem ht (-lo x)) h2) (zpow_mem ht (lo x + m x))
      convert! h3 using 1
      dsimp only
      group

end Gersten.Collins
