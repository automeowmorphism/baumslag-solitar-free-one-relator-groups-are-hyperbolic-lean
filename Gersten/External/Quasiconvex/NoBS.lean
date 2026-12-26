module

public import Gersten.Combination
import Gersten.Pre.Commensurator
import Mathlib.Tactic.FieldSimp

/-!
# Hyperbolic groups contain no Baumslag–Solitar groups

We only need the torsion-free case. It follows from the theorem that the commensurator of an
infinite cyclic subgroup is cyclic.
-/

public section

namespace Gersten

/-- A torsion-free hyperbolic group contains no Baumslag–Solitar groups. -/
theorem IsHyperbolic.bsFree {G : Type*} [Group G] (hG : IsHyperbolic G)
    (htf : ∀ g : G, IsOfFinOrder g → g = 1) : BSFree G := by
  rintro m n hm hn ⟨f, hf⟩
  let a : BaumslagSolitar m n := .of 0
  let t : BaumslagSolitar m n := .of 1
  have hrel : t * a ^ m * t⁻¹ = a ^ n := by
    have := PresentedGroup.one_of_mem (Set.mem_singleton
      (.of 1 * .of 0 ^ m * (.of 1)⁻¹ * (.of 0 ^ n)⁻¹ : FreeGroup (Fin 2)))
    simpa [mul_inv_eq_one, a, t, PresentedGroup.of] using this
  -- `a` is not trivial, because it acts on `ℚ` as a translation
  have ha : a ≠ 1 := by
    have hm' : (m : ℚ) ≠ 0 := by exact_mod_cast hm
    have hn' : (n : ℚ) ≠ 0 := by exact_mod_cast hn
    let α : Equiv.Perm ℚ := Equiv.addRight 1
    let τ : Equiv.Perm ℚ := Equiv.mulRight₀ (n / m : ℚ) (div_ne_zero hn' hm')
    have hα (k : ℤ) (x : ℚ) : (α ^ k) x = x + k := by
      have hα' (x : ℚ) : α⁻¹ x = x - 1 := Equiv.Perm.inv_eq_iff_eq.mpr (by simp [α])
      induction k using Int.induction_on generalizing x with
      | zero => simp
      | succ k ih => rw [zpow_add_one, Equiv.Perm.mul_apply, ih]; simp [α]; ring
      | pred k ih => rw [zpow_sub_one, Equiv.Perm.mul_apply, ih, hα']; push_cast; ring
    let ρ : BaumslagSolitar m n →* Equiv.Perm ℚ := PresentedGroup.toGroup (f := ![α, τ]) (by
      rintro _ rfl
      simp only [map_mul, map_inv, map_zpow, FreeGroup.lift_apply_of, Matrix.cons_val_zero,
        Matrix.cons_val_one]
      rw [mul_inv_eq_one, mul_inv_eq_iff_eq_mul]
      ext x
      simp only [Equiv.Perm.mul_apply, hα, τ, Equiv.mulRight₀_apply]
      field_simp)
    intro h
    have h₁ : ρ a = 1 := by rw [h, map_one]
    have h₂ : ρ a = α := by simp [ρ, a]
    have h₃ : (1 : Equiv.Perm ℚ) 0 = α 0 := by rw [← h₁, h₂]
    simp [α] at h₃
  -- the whole group commensurates `⟨a⟩`
  have hcyc : IsCyclic f.range := by
    refine isCyclic_commensurator hG htf (c := f a) (fun h ↦ ha (hf (h.trans f.map_one.symm))) _ ?_
    rintro _ ⟨x, rfl⟩
    suffices ∃ p q : ℤ, p ≠ 0 ∧ q ≠ 0 ∧ x * a ^ p * x⁻¹ = a ^ q by
      obtain ⟨p, q, hp, hq, h⟩ := this
      exact ⟨p, q, hp, hq, by simp only [← map_zpow, ← map_mul, ← map_inv, h]⟩
    have hx : x ∈ Subgroup.closure (Set.range PresentedGroup.of) :=
      (PresentedGroup.closure_range_of _).symm ▸ Subgroup.mem_top x
    induction hx using Subgroup.closure_induction with
    | mem x hx =>
      obtain ⟨i, rfl⟩ := hx
      fin_cases i
      · exact ⟨1, 1, one_ne_zero, one_ne_zero, by change a * a ^ (1 : ℤ) * a⁻¹ = _; group⟩
      · exact ⟨m, n, hm, hn, hrel⟩
    | one => exact ⟨1, 1, one_ne_zero, one_ne_zero, by group⟩
    | mul x y _ _ hx hy =>
      obtain ⟨p, q, hp, hq, h⟩ := hx
      obtain ⟨p', q', hp', hq', h'⟩ := hy
      refine ⟨p' * p, q * q', mul_ne_zero hp' hp, mul_ne_zero hq hq', ?_⟩
      calc x * y * a ^ (p' * p) * (x * y)⁻¹ = x * (y * a ^ p' * y⁻¹) ^ p * x⁻¹ := by
            rw [conj_zpow, zpow_mul]; group
        _ = (x * a ^ p * x⁻¹) ^ q' := by
            rw [h', conj_zpow, ← zpow_mul, ← zpow_mul, mul_comm q']
        _ = a ^ (q * q') := by rw [h, zpow_mul]
    | inv x _ hx =>
      obtain ⟨p, q, hp, hq, h⟩ := hx
      exact ⟨q, p, hq, hp, by rw [← h]; group⟩
  -- so a power of `t` is a power of `a`
  obtain ⟨⟨_, z, rfl⟩, hz⟩ := hcyc
  obtain ⟨i, hi⟩ := hz ⟨f a, a, rfl⟩
  obtain ⟨j, hj⟩ := hz ⟨f t, t, rfl⟩
  have hi : z ^ i = a := hf (by rw [map_zpow]; exact congrArg Subtype.val hi)
  have hj : z ^ j = t := hf (by rw [map_zpow]; exact congrArg Subtype.val hj)
  have hta : t ^ i = a ^ j := by rw [← hi, ← hj, ← zpow_mul, ← zpow_mul, mul_comm]
  let σ : BaumslagSolitar m n →* Multiplicative ℤ :=
    PresentedGroup.toGroup (f := ![1, .ofAdd 1]) (by
      rintro _ rfl
      simp)
  have h₁ := congrArg σ hta
  have hσa : σ a = 1 := by simp [σ, a]
  have hσt : σ t = .ofAdd 1 := by simp [σ, t]
  rw [map_zpow, map_zpow, hσa, hσt, one_zpow, ← ofAdd_zsmul] at h₁
  obtain rfl : i = 0 := by simpa using h₁
  exact ha (by rw [← hi, zpow_zero])

end Gersten
