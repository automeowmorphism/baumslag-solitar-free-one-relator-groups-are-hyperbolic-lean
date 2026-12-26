module

public import Gersten.Annulus.Basic
public import Gersten.Current.Map

/-!
# Transitions between currents

A bridge `a` between two edges matches some elements of the edge group with others. The matched
pairs form a free group with two embeddings `θ₀` and `θ₁` in the edge group. A transition between
two currents is a current on this group that induces both.
-/

@[expose] public section

open MeasureTheory Filter Topology
open scoped ENNReal NNReal Pointwise

namespace Gersten

variable {H : Type*} [Group H] {A B : Subgroup H} {ι : Type*} [Finite ι] [DecidableEq ι]
  (φ : A ≃* B) (e : FreeGroup ι ≃* A) (ε δ : Bool) (a : H)

/-- `θ₀` and `θ₁` parametrize the pairs of elements that the bridge `a` matches. -/
structure IsMatching {k : ℕ} (θ₀ θ₁ : FreeGroup (Fin k) →* FreeGroup ι) : Prop where
  injective_left : Function.Injective θ₀
  injective_right : Function.Injective θ₁
  eq x : edge φ e ε (θ₀ x) = a * edge φ e (!δ) (θ₁ x) * a⁻¹
  exists_eq {c c' : FreeGroup ι} (h : edge φ e ε c = a * edge φ e (!δ) c' * a⁻¹) :
    ∃ x, θ₀ x = c ∧ θ₁ x = c'

/-- The current `μ'` follows `μ` across the bridge `a`. -/
def IsTransition (μ μ' : Current ι) : Prop :=
  ∃ (k : ℕ) (θ₀ θ₁ : FreeGroup (Fin k) →* FreeGroup ι) (h : IsMatching φ e ε δ a θ₀ θ₁)
    (ν : Current (Fin k)), ν.IsLine ∧ ν.map θ₀ h.injective_left = μ ∧
      ν.map θ₁ h.injective_right = μ'

variable {φ e ε δ a}

private lemma map_eq_of_comp_eq {κ κ' : Type*} [Finite κ] [DecidableEq κ] [Finite κ']
    [DecidableEq κ'] {θ : FreeGroup κ →* FreeGroup ι} (hθ : Function.Injective θ)
    {ψ : FreeGroup κ' →* FreeGroup κ} (hψ : Function.Injective ψ) {θ' : FreeGroup κ' →* FreeGroup ι}
    (hθ' : Function.Injective θ') (h : θ.comp ψ = θ') (ν : Current κ') :
    (ν.map ψ hψ).map θ hθ = ν.map θ' hθ' := by
  subst h
  exact Current.map_map hψ hθ ν

/-- Two parametrizations of the matched pairs differ by an isomorphism, so either can be used. -/
lemma IsTransition.exists_eq {μ μ' : Current ι} (h : IsTransition φ e ε δ a μ μ') {k : ℕ}
    {θ₀ θ₁ : FreeGroup (Fin k) →* FreeGroup ι} (hθ : IsMatching φ e ε δ a θ₀ θ₁) :
    ∃ ν : Current (Fin k), ν.IsLine ∧ ν.map θ₀ hθ.injective_left = μ ∧
      ν.map θ₁ hθ.injective_right = μ' := by
  obtain ⟨k', θ₀', θ₁', hθ', ν, hν, rfl, rfl⟩ := h
  choose y hy₀ hy₁ using fun i : Fin k' ↦ hθ.exists_eq (hθ'.eq (.of i))
  have h₀ : θ₀.comp (FreeGroup.lift y) = θ₀' := by ext1 i; simpa using hy₀ i
  have h₁ : θ₁.comp (FreeGroup.lift y) = θ₁' := by ext1 i; simpa using hy₁ i
  have hψ : Function.Injective (FreeGroup.lift y) := by
    have := hθ'.injective_left
    rw [← h₀] at this
    exact Function.Injective.of_comp this
  exact ⟨ν.map _ hψ, (Current.isLine_map _ _).mpr hν, map_eq_of_comp_eq _ _ _ h₀ _,
    map_eq_of_comp_eq _ _ _ h₁ _⟩

omit [Finite ι] [DecidableEq ι] in
/-- The intersection of the edge groups along a bridge has a basis if it is finitely generated. -/
lemma exists_isMatching
    (h : ((edge φ e ε).range ⊓ MulAut.conj a • (edge φ e (!δ)).range).FG) :
    ∃ (k : ℕ) (θ₀ θ₁ : FreeGroup (Fin k) →* FreeGroup ι), IsMatching φ e ε δ a θ₀ θ₁ := by
  classical
  set f := edge φ e ε
  set g := edge φ e (!δ)
  have hf : Function.Injective f := edge_injective φ e ε
  have hg : Function.Injective g := edge_injective φ e _
  have hmem {x : H} (hx : x ∈ f.range ⊓ MulAut.conj a • g.range) :
      ∃ c c', f c = x ∧ x = a * g c' * a⁻¹ := by
    obtain ⟨⟨c, rfl⟩, hx⟩ := hx
    obtain ⟨-, ⟨c', rfl⟩, hc'⟩ := hx
    exact ⟨c, c', rfl, hc'.symm⟩
  have hfg : ((f.range ⊓ MulAut.conj a • g.range).comap f).FG := by
    have h' : (((f.range ⊓ MulAut.conj a • g.range).comap f).map f).FG := by
      rwa [Subgroup.map_comap_eq, inf_eq_right.mpr inf_le_left]
    let k := (((f.range ⊓ MulAut.conj a • g.range).comap f).equivMapOfInjective f hf).symm
    exact IsMulFG.of_surjective k.toMonoidHom k.surjective
  obtain ⟨k, θ₀, hθ₀, hr⟩ := exists_injective_range_eq hfg
  have hθ x : ∃ c', f (θ₀ x) = a * g c' * a⁻¹ := by
    obtain ⟨c, c', -, h⟩ := hmem (hr.le ⟨x, rfl⟩ : f (θ₀ x) ∈ _)
    exact ⟨c', h⟩
  choose y hy using fun i : Fin k ↦ hθ (.of i)
  have heq x : f (θ₀ x) = a * g (FreeGroup.lift y x) * a⁻¹ := by
    have : f.comp θ₀ = (MulAut.conj a).toMonoidHom.comp (g.comp (FreeGroup.lift y)) := by
      ext1 i; simpa using hy i
    exact DFunLike.congr_fun this x
  refine ⟨k, θ₀, FreeGroup.lift y, hθ₀, fun x x' hx ↦ ?_, heq, fun {c c'} h ↦ ?_⟩
  · exact hθ₀ (hf (by rw [heq, heq, hx]))
  · have hc : c ∈ θ₀.range := by
      rw [hr]
      exact ⟨⟨c, rfl⟩, g c', ⟨c', rfl⟩, h.symm⟩
    obtain ⟨x, rfl⟩ := hc
    refine ⟨x, rfl, hg ?_⟩
    exact mul_left_cancel (mul_right_cancel ((heq x).symm.trans h))

lemma IsTransition.isLine {μ μ' : Current ι} (h : IsTransition φ e ε δ a μ μ') :
    μ.IsLine ∧ μ'.IsLine := by
  obtain ⟨k, θ₀, θ₁, hθ, ν, hν, rfl, rfl⟩ := h
  exact ⟨(Current.isLine_map _ _).mpr hν, (Current.isLine_map _ _).mpr hν⟩

/-- Changing the bridge within its double coset does not change the transitions. -/
lemma IsTransition.of_mul {μ μ' : Current ι} (p q : FreeGroup ι)
    (h : IsTransition φ e ε δ (edge φ e ε p * a * edge φ e (!δ) q) μ μ') :
    IsTransition φ e ε δ a μ μ' := by
  obtain ⟨k, θ₀, θ₁, hθ, ν, hν, rfl, rfl⟩ := h
  have h' : IsMatching φ e ε δ a ((MulAut.conj p⁻¹).toMonoidHom.comp θ₀)
      ((MulAut.conj q).toMonoidHom.comp θ₁) := by
    refine ⟨(MulAut.conj p⁻¹).injective.comp hθ.injective_left,
      (MulAut.conj q).injective.comp hθ.injective_right, fun x ↦ ?_, fun {c c'} h ↦ ?_⟩
    · change edge φ e ε (p⁻¹ * θ₀ x * p⁻¹⁻¹) = a * edge φ e (!δ) (q * θ₁ x * q⁻¹) * a⁻¹
      simp only [map_mul, map_inv, hθ.eq x]
      group
    · obtain ⟨x, hx₀, hx₁⟩ := hθ.exists_eq (c := p * c * p⁻¹) (c' := q⁻¹ * c' * q) (by
        simp only [map_mul, map_inv, h]
        group)
      exact ⟨x, by simp [hx₀, mul_assoc], by simp [hx₁, mul_assoc]⟩
  exact ⟨k, _, _, h', ν, hν, Current.map_conj _ hν _, Current.map_conj _ hν _⟩

/-- The norm comparison `ann:uniform-transition-bounds` for one bridge. -/
lemma exists_mass_le (φ : A ≃* B) (e : FreeGroup ι ≃* A) (ε δ : Bool) (a : H) :
    ∃ C : ℝ≥0, ∀ μ μ', IsTransition φ e ε δ a μ μ' → μ'.mass ≤ C * μ.mass ∧ μ.mass ≤ C * μ'.mass := by
  by_cases h : ∃ (k : ℕ) (θ₀ θ₁ : FreeGroup (Fin k) →* FreeGroup ι), IsMatching φ e ε δ a θ₀ θ₁
  · obtain ⟨k, θ₀, θ₁, hθ⟩ := h
    obtain ⟨C₀, hC₀⟩ := Current.exists_mass_map_le hθ.injective_left
    obtain ⟨C₁, hC₁⟩ := Current.exists_mass_map_le hθ.injective_right
    refine ⟨C₀ * C₁, fun μ μ' h ↦ ?_⟩
    obtain ⟨ν, -, rfl, rfl⟩ := h.exists_eq hθ
    rw [ENNReal.coe_mul]
    constructor
    · rw [mul_comm (C₀ : ℝ≥0∞), mul_assoc]
      exact (hC₁ ν).1.trans (mul_le_mul_right (hC₀ ν).2 _)
    · rw [mul_assoc]
      exact (hC₀ ν).1.trans (mul_le_mul_right (hC₁ ν).2 _)
  · exact ⟨0, fun μ μ' ⟨k, θ₀, θ₁, hθ, _⟩ ↦ (h ⟨k, θ₀, θ₁, hθ⟩).elim⟩

/-- Transitions across a fixed bridge pass to limits. -/
lemma IsTransition.of_tendsTo {α : Type*} {u : Ultrafilter α} {μ μ' : α → Current ι}
    {ν ν' : Current ι} (h : ∀ᶠ n in u, IsTransition φ e ε δ a (μ n) (μ' n))
    (hμ : Current.TendsTo μ u ν) (hμ' : Current.TendsTo μ' u ν') (hν : ν.IsLine) :
    IsTransition φ e ε δ a ν ν' := by
  obtain ⟨n, k, θ₀, θ₁, hθ, -⟩ := h.exists
  have h' : ∀ n, ∃ η : Current (Fin k), IsTransition φ e ε δ a (μ n) (μ' n) →
      η.map θ₀ hθ.injective_left = μ n ∧ η.map θ₁ hθ.injective_right = μ' n := fun n ↦ by
    by_cases hn : IsTransition φ e ε δ a (μ n) (μ' n)
    · obtain ⟨η, -, hη⟩ := hn.exists_eq hθ
      exact ⟨η, fun _ ↦ hη⟩
    · exact ⟨(Current.ofWord 1), fun h ↦ (hn h).elim⟩
  choose η hη using h'
  obtain ⟨C, hC⟩ := Current.exists_mass_map_le hθ.injective_left
  obtain ⟨M, hM⟩ : ∃ M : ℝ≥0, ν.mass < M := ENNReal.lt_iff_exists_nnreal_btwn.mp ν.mass_lt_top |>.imp
    fun _ h ↦ h.1
  obtain ⟨ρ, hρ⟩ := Current.exists_tendsTo u η (C := C * M) (by
    filter_upwards [h, hμ.mass.eventually_lt_const hM] with n hn hn'
    rw [ENNReal.coe_mul, ← (hη n hn).1] at *
    exact (hC _).2.trans (mul_le_mul_right hn'.le _))
  have h₀ : ρ.map θ₀ hθ.injective_left = ν :=
    ((hρ.map hθ.injective_left).congr (h.mono fun n hn ↦ (hη n hn).1)).unique hμ
  have h₁ : ρ.map θ₁ hθ.injective_right = ν' :=
    ((hρ.map hθ.injective_right).congr (h.mono fun n hn ↦ (hη n hn).2)).unique hμ'
  exact ⟨k, θ₀, θ₁, hθ, ρ, (Current.isLine_map hθ.injective_left ρ).mp (h₀ ▸ hν), h₀, h₁⟩

lemma IsTransition.smul {μ μ' : Current ι} (h : IsTransition φ e ε δ a μ μ') (r : ℝ≥0) :
    IsTransition φ e ε δ a (μ.smul r) (μ'.smul r) := by
  obtain ⟨k, θ₀, θ₁, hθ, ν, hν, rfl, rfl⟩ := h
  exact ⟨k, θ₀, θ₁, hθ, ν.smul r, hν.smul r, Current.map_smul' .., Current.map_smul' ..⟩

end Gersten
