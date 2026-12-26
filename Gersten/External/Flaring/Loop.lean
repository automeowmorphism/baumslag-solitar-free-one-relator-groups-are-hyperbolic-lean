module

public import Gersten.Annulus.Basic
public import Mathlib.GroupTheory.HNNExtension
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.GroupTheory.Coset.Defs
import Mathlib.Tactic.Group
import Mathlib.Tactic.Linarith

/-!
# Loops in an HNN extension

A closed path in an HNN extension crosses every edge of the Bass–Serre tree equally often in both
directions. So its crossings can be matched in pairs, and each pair determines an element of the
edge group.
-/

@[expose] public section

open HNNExtension

namespace Gersten

variable {H : Type*} [Group H] {A B : Subgroup H} {φ : A ≃* B} {ι : Type*} {e : FreeGroup ι ≃* A}

variable (φ) in
/-- The stable letter for `true` and its inverse for `false`. -/
def stableLetter : Bool → HNNExtension H A B φ
  | true => t
  | false => t⁻¹

lemma stableLetter_not (ε : Bool) : stableLetter φ (!ε) = (stableLetter φ ε)⁻¹ := by
  cases ε <;> simp [stableLetter]

lemma edge_mul_stableLetter (ε : Bool) (c : FreeGroup ι) :
    (of (edge φ e (!ε) c) : HNNExtension H A B φ) * stableLetter φ ε =
      stableLetter φ ε * of (edge φ e ε c) := by
  cases ε
  · exact of_mul_inv_t (e c)
  · exact (t_mul_of (e c)).symm

open Classical in
/-- The number of times that a path crosses the edge of `x`, as a function of its endpoint. -/
lemma exists_height (x : HNNExtension H A B φ) :
    ∃ χ : HNNExtension H A B φ → ℤ, (∀ g h, χ (g * of h) = χ g) ∧
      ∀ g, χ (g * t) = χ g + if x⁻¹ * g ∈ B.map of then 1 else 0 := by
  let f : H →* Equiv.Perm (HNNExtension H A B φ × ℤ) :=
    { toFun h := ⟨fun p ↦ (p.1 * (of h)⁻¹, p.2), fun p ↦ (p.1 * of h, p.2), fun p ↦ by simp,
        fun p ↦ by simp⟩
      map_one' := by ext <;> simp
      map_mul' h k := by ext <;> simp [mul_assoc] }
  let T : Equiv.Perm (HNNExtension H A B φ × ℤ) :=
    ⟨fun p ↦ (p.1 * t⁻¹, p.2 + if x⁻¹ * (p.1 * t⁻¹) ∈ B.map of then 1 else 0),
      fun p ↦ (p.1 * t, p.2 - if x⁻¹ * p.1 ∈ B.map of then 1 else 0), fun p ↦ by simp,
      fun p ↦ by simp⟩
  have hT (a : A) : T * f a = f (φ a) * T := by
    have h₁ : (of (a : H) : HNNExtension H A B φ)⁻¹ * t⁻¹ = t⁻¹ * (of (φ a : H))⁻¹ := by
      rw [← mul_inv_rev, ← mul_inv_rev, t_mul_of]
    ext p
    · simp [f, T, mul_assoc, h₁]
    · have h₂ : x⁻¹ * (p.1 * (of (a : H))⁻¹ * t⁻¹) = x⁻¹ * (p.1 * t⁻¹) * of ((φ a : H)⁻¹) := by
        rw [mul_assoc p.1, h₁, map_inv]
        simp only [mul_assoc]
      have h₃ : (of ((φ a : H)⁻¹) : HNNExtension H A B φ) ∈ B.map of :=
        Subgroup.mem_map_of_mem _ (inv_mem (φ a).2)
      simp only [f, T, Equiv.Perm.mul_apply, Equiv.coe_fn_mk, MonoidHom.coe_mk, OneHom.coe_mk, h₂,
        Subgroup.mul_mem_cancel_right _ h₃]
  let ψ : HNNExtension H A B φ →* Equiv.Perm (HNNExtension H A B φ × ℤ) := lift f T hT
  have hψ (g : HNNExtension H A B φ) (p : HNNExtension H A B φ × ℤ) : (ψ g p).1 = p.1 * g⁻¹ := by
    induction g using HNNExtension.induction_on generalizing p with
    | of h => simp [ψ, f]
    | t => simp [ψ, T]
    | mul g k hg hk => simp [hg, hk, mul_assoc]
    | inv g hg =>
      have := hg ((ψ g).symm p)
      rw [Equiv.apply_symm_apply] at this
      rw [map_inv]
      change ((ψ g).symm p).1 = _
      rw [this]
      simp
  refine ⟨fun g ↦ -(ψ g⁻¹ (1, 0)).2, fun g h ↦ ?_, fun g ↦ ?_⟩
  · have h₁ : ψ (of h) = f h := lift_of ..
    dsimp only
    rw [mul_inv_rev, map_mul, map_inv ψ (of h), h₁]
    rfl
  · have h₁ : (ψ t)⁻¹ = T⁻¹ := by simp [ψ]
    dsimp only
    rw [mul_inv_rev, map_mul, map_inv ψ t, h₁]
    change -((ψ g⁻¹ (1, 0)).2 - if x⁻¹ * (ψ g⁻¹ (1, 0)).1 ∈ B.map of then 1 else 0) = _
    rw [hψ, one_mul, inv_inv]
    ring

variable {D : Type*}

/-- A family of closed paths in the HNN extension. The point `γ d` is followed by `γ (s d)`. The
step is the stable letter if `σ d = some true`, its inverse if `σ d = some false`, and an element
of `S` if `σ d = none`. -/
structure IsLoop (S : Set H) (s : Equiv.Perm D) (γ : D → HNNExtension H A B φ)
    (σ : D → Option Bool) : Prop where
  of_none : ∀ d, σ d = none → ∃ h ∈ S, γ (s d) = γ d * of h
  of_some : ∀ d ε, σ d = some ε → γ (s d) = γ d * stableLetter φ ε

variable (e) in
/-- `μ` matches the crossings of an edge of the tree in opposite directions, and `c d` is the
element of the edge group between `d` and `μ d`. -/
structure IsPairing (s : Equiv.Perm D) (γ : D → HNNExtension H A B φ) (σ : D → Option Bool)
    (μ : D → D) (c : D → FreeGroup ι) : Prop where
  invol : ∀ d, μ (μ d) = d
  of_none : ∀ d, σ d = none → μ d = d ∧ c d = 1
  of_some : ∀ d ε, σ d = some ε → σ (μ d) = some (!ε) ∧
    γ (s (μ d)) = γ d * of (edge φ e (!ε) (c d))

/-- Two matched crossings: the element between them does not depend on the side of the edge. -/
lemma IsLoop.cross_symm {S : Set H} {s : Equiv.Perm D} {γ : D → HNNExtension H A B φ}
    {σ : D → Option Bool} (h : IsLoop S s γ σ) {d d' : D} {ε : Bool} {c : FreeGroup ι}
    (hd : σ d = some ε) (hd' : σ d' = some (!ε))
    (hc : γ (s d') = γ d * of (edge φ e (!ε) c)) : γ (s d) = γ d' * of (edge φ e ε c⁻¹) := by
  have h₁ := h.of_some d ε hd
  have h₂ := h.of_some d' _ hd'
  rw [stableLetter_not, eq_mul_inv_iff_mul_eq] at h₂
  rw [← h₂, hc, h₁, mul_assoc, mul_assoc, ← mul_assoc (of _), edge_mul_stableLetter, map_inv,
    map_inv, mul_inv_cancel_right]

lemma IsPairing.apply_mu {S : Set H} {s : Equiv.Perm D} {γ : D → HNNExtension H A B φ}
    {σ : D → Option Bool} {μ : D → D} {c : D → FreeGroup ι} (hμ : IsPairing e s γ σ μ c)
    (h : IsLoop S s γ σ) (d : D) : c (μ d) = (c d)⁻¹ := by
  match hd : σ d with
  | none => rw [(hμ.of_none d hd).1, (hμ.of_none d hd).2, inv_one]
  | some ε =>
    obtain ⟨h₁, h₂⟩ := hμ.of_some d ε hd
    have h₃ := (hμ.of_some (μ d) _ h₁).2
    rw [hμ.invol, h.cross_symm hd h₁ h₂, mul_right_inj, Bool.not_not] at h₃
    exact ((edge_injective φ e ε) (of_injective _ h₃)).symm

end Gersten
