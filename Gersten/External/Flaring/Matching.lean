module

public import Gersten.External.Flaring.Loop
public import Mathlib.Data.Fintype.Card
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Logic.Equiv.Fintype
import Mathlib.Tactic.Group

/-!
# Matching the crossings of a loop

A closed path in an HNN extension has a matching of its crossings, and there is one for which the
total length of the elements between matched crossings is minimal.
-/

public section

open HNNExtension Finset

namespace Gersten

variable {H : Type*} [Group H] {A B : Subgroup H} {φ : A ≃* B} {ι : Type*} {e : FreeGroup ι ≃* A}
  {D : Type*} [Fintype D] {S : Set H} {s : Equiv.Perm D} {γ : D → HNNExtension H A B φ}
  {σ : D → Option Bool}

/-- The endpoint of a crossing on the side of `B`. -/
private def origin (s : Equiv.Perm D) (γ : D → HNNExtension H A B φ) (σ : D → Option Bool)
    (d : D) : HNNExtension H A B φ := if σ d = some true then γ d else γ (s d)

open Classical in
private lemma card_eq (h : IsLoop S s γ σ) (x : HNNExtension H A B φ) :
    #{d | σ d = some true ∧ x⁻¹ * origin s γ σ d ∈ B.map of} =
      #{d | σ d = some false ∧ x⁻¹ * origin s γ σ d ∈ B.map of} := by
  obtain ⟨χ, h₁, h₂⟩ := exists_height x
  have key (d) : χ (γ (s d)) - χ (γ d) =
      (if σ d = some true ∧ x⁻¹ * origin s γ σ d ∈ B.map of then 1 else 0) -
        if σ d = some false ∧ x⁻¹ * origin s γ σ d ∈ B.map of then 1 else 0 := by
    match hd : σ d with
    | none =>
      obtain ⟨k, -, hk⟩ := h.of_none d hd
      simp [hk, h₁]
    | some true =>
      have := h.of_some d true hd
      simp [origin, hd, this, stableLetter, h₂]
    | some false =>
      have := h.of_some d false hd
      have h₃ : γ d = γ (s d) * t := by simp [this, stableLetter]
      rw [h₃, h₂]
      simp [origin, hd]
  have : ∑ d, (χ (γ (s d)) - χ (γ d)) = 0 := by
    rw [sum_sub_distrib, Equiv.sum_comp s fun d ↦ χ (γ d), sub_self]
  simp only [key, sum_sub_distrib, sum_boole] at this
  exact_mod_cast sub_eq_zero.mp this

variable (e) in
/-- The crossings of a loop can be matched. -/
lemma IsLoop.exists_isPairing (h : IsLoop S s γ σ) : ∃ μ c, IsPairing e s γ σ μ c := by
  classical
  let P := {d // σ d = some true}
  let M := {d // σ d = some false}
  let q (d : D) : HNNExtension H A B φ ⧸ B.map of := origin s γ σ d
  have hq (c) : Nonempty ({p : P // q p = c} ≃ {p : M // q p = c}) := by
    obtain ⟨x, rfl⟩ := QuotientGroup.mk_surjective c
    refine Fintype.card_eq.mp ?_
    have := card_eq h x
    simp only [← Fintype.card_subtype] at this
    have key (b : Bool) : {p : {d // σ d = some b} // q p = QuotientGroup.mk x} ≃
        {d // σ d = some b ∧ x⁻¹ * origin s γ σ d ∈ B.map of} :=
      (Equiv.subtypeSubtypeEquivSubtypeInter _ (fun d ↦ q d = QuotientGroup.mk x)).trans
        (Equiv.subtypeEquivRight fun d ↦ and_congr_right fun _ ↦ by
          rw [eq_comm]; exact QuotientGroup.eq)
    rw [Fintype.card_congr (key true), Fintype.card_congr (key false), this]
  let β : P ≃ M := Equiv.ofFiberEquiv fun c ↦ (hq c).some
  have hβ (p : P) : ∃ c, γ (s (β p)) = γ p * of (edge φ e false c) := by
    have h₁ : q (β p) = q p :=
      Equiv.ofFiberEquiv_map (f := fun p : P ↦ q p) (g := fun p : M ↦ q p) _ p
    have h₂ := QuotientGroup.eq.mp h₁.symm
    simp only [origin, p.2, (β p).2, ite_true, Option.some.injEq, Bool.false_eq_true,
      ite_false] at h₂
    obtain ⟨b, hb, h₃⟩ := h₂
    obtain ⟨c, rfl⟩ : b ∈ (edge φ e false).range := by rw [range_edge_false]; exact hb
    exact ⟨c, by rw [h₃, mul_inv_cancel_left]⟩
  let μ (d : D) : D := if h : σ d = some true then β ⟨d, h⟩ else
    if h : σ d = some false then β.symm ⟨d, h⟩ else d
  have h₁ (d) (hd : σ d = some true) : μ d = β ⟨d, hd⟩ := dite_eq_left hd
  have h₂ (d) (hd : σ d = some false) : μ d = β.symm ⟨d, hd⟩ := by
    simp [μ, hd]
  have h₃ (d) (hd : σ d = none) : μ d = d := by simp [μ, hd]
  have hc (d) : ∃ c : FreeGroup ι, (σ d = none → c = 1) ∧ ∀ ε, σ d = some ε →
      γ (s (μ d)) = γ d * of (edge φ e (!ε) c) := by
    match hd : σ d with
    | none => exact ⟨1, fun _ ↦ rfl, fun _ h ↦ by simp at h⟩
    | some true =>
      obtain ⟨c, hc⟩ := hβ ⟨d, hd⟩
      refine ⟨c, fun h ↦ by simp at h, fun ε hε ↦ ?_⟩
      obtain rfl : true = ε := by simpa using hε
      rw [h₁ d hd, hc]
      rfl
    | some false =>
      obtain ⟨c, hc⟩ := hβ (β.symm ⟨d, hd⟩)
      refine ⟨c⁻¹, fun h ↦ by simp at h, fun ε hε ↦ ?_⟩
      obtain rfl : false = ε := by simpa using hε
      rw [Equiv.apply_symm_apply] at hc
      have h₄ := h.of_some _ _ (β.symm ⟨d, hd⟩).2
      have h₅ := h.of_some d false hd
      have h₆ := edge_mul_stableLetter (φ := φ) (e := e) true c
      simp only [stableLetter, Bool.not_true] at h₄ h₅ h₆
      rw [h₂ d hd, h₄, Bool.not_false, map_inv, map_inv, eq_mul_inv_iff_mul_eq, mul_assoc, ← h₆,
        ← mul_assoc, ← hc, h₅, inv_mul_cancel_right]
  choose c hc using hc
  refine ⟨μ, c, fun d ↦ ?_, fun d hd ↦ ⟨h₃ d hd, (hc d).1 hd⟩,
    fun d ε hd ↦ ⟨?_, (hc d).2 ε hd⟩⟩
  · match hd : σ d with
    | none => rw [h₃ d hd, h₃ d hd]
    | some true => rw [h₁ d hd, h₂ _ (β ⟨d, hd⟩).2]; simp
    | some false => rw [h₂ d hd, h₁ _ (β.symm ⟨d, hd⟩).2]; simp
  · cases ε
    · rw [h₂ d hd]; exact (β.symm ⟨d, hd⟩).2
    · rw [h₁ d hd]; exact (β ⟨d, hd⟩).2

variable (e) in
/-- There is a matching with minimal total length. -/
lemma IsLoop.exists_isPairing_min [DecidableEq ι] (h : IsLoop S s γ σ) :
    ∃ μ c, IsPairing e s γ σ μ c ∧
      ∀ μ' c', IsPairing e s γ σ μ' c' → ∑ d, (c d).norm ≤ ∑ d, (c' d).norm := by
  obtain ⟨μ, c, hμ⟩ := h.exists_isPairing e
  obtain ⟨⟨μ, c⟩, h₁, h₂⟩ := (InvImage.wf (fun p : (D → D) × (D → FreeGroup ι) ↦
    ∑ d, (p.2 d).norm) Nat.lt_wfRel.wf).has_min {p | IsPairing e s γ σ p.1 p.2} ⟨(μ, c), hμ⟩
  exact ⟨μ, c, h₁, fun μ' c' h' ↦ not_lt.mp (h₂ (μ', c') h')⟩

end Gersten
