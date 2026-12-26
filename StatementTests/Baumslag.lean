module

public import Gersten
import Gersten.BaumslagSolitar
import Mathlib

/-!
# Tests of the hypothesis

The theorem does not use this file. It checks that `BaumslagSolitar` is the group that is meant, and that
the hypothesis of the conjecture can hold and can fail.
-/

public section

namespace Gersten.StatementTests

/-- The defining relation. -/
theorem bs_relation (m n : ℤ) :
    (PresentedGroup.of 1 * PresentedGroup.of 0 ^ m * (PresentedGroup.of 1)⁻¹ : BaumslagSolitar m n) =
      PresentedGroup.of 0 ^ n := by
  have h := PresentedGroup.one_of_mem (rels := {(.of 1 * .of 0 ^ m * (.of 1)⁻¹ * (.of 0 ^ n)⁻¹ :
    FreeGroup (Fin 2))}) (Set.mem_singleton _)
  rw [map_mul, map_mul, map_mul, map_inv, map_inv, map_zpow, map_zpow, mul_inv_eq_one] at h
  exact h

/-- `BS(m, n)` maps to every group with elements that satisfy the relation. -/
theorem exists_hom {H : Type*} [Group H] {m n : ℤ} (a t : H) (h : t * a ^ m * t⁻¹ = a ^ n) :
    ∃ f : BaumslagSolitar m n →* H, f (PresentedGroup.of 0) = a ∧ f (PresentedGroup.of 1) = t := by
  have hr : ∀ r ∈ ({(.of 1 * .of 0 ^ m * (.of 1)⁻¹ * (.of 0 ^ n)⁻¹ : FreeGroup (Fin 2))} :
      Set (FreeGroup (Fin 2))), FreeGroup.lift ![a, t] r = 1 := by
    rintro _ rfl
    simp [h]
  exact ⟨PresentedGroup.toGroup hr, PresentedGroup.toGroup.of hr, PresentedGroup.toGroup.of hr⟩

/-- `a` has infinite order in `BS(m, n)`, by the action `a x = x + 1`, `t x = (n / m) x` on `ℚ`. -/
theorem a_infinite {m n : ℤ} (hm : m ≠ 0) (hn : n ≠ 0) (k : ℤ)
    (h : (PresentedGroup.of 0 : BaumslagSolitar m n) ^ k = 1) : k = 0 := by
  have hm' : (m : ℚ) ≠ 0 := by exact_mod_cast hm
  have hn' : (n : ℚ) ≠ 0 := by exact_mod_cast hn
  let s : Multiplicative ℚ →* Equiv.Perm ℚ := MulAction.toPermHom (Multiplicative ℚ) ℚ
  have hz (j : ℤ) (x : ℚ) : ((s (.ofAdd 1)) ^ j) x = j + x := by
    rw [← map_zpow, ← ofAdd_zsmul]
    change (j • (1 : ℚ)) + x = j + x
    simp
  let e : Equiv.Perm ℚ := Equiv.mulLeft₀ (n / m : ℚ) (div_ne_zero hn' hm')
  have he (x : ℚ) : e x = n / m * x := rfl
  obtain ⟨f, ha, -⟩ := exists_hom (H := Equiv.Perm ℚ) (m := m) (n := n) (s (.ofAdd 1)) e (by
      rw [mul_inv_eq_iff_eq_mul]
      ext x
      rw [Equiv.Perm.mul_apply, Equiv.Perm.mul_apply, hz, hz, he, he]
      field_simp)
  have h' : (s (.ofAdd 1)) ^ k = 1 := by
    rw [← ha, ← map_zpow f]
    exact (congrArg f h).trans (map_one f)
  have h0 : ((s (.ofAdd 1)) ^ k) 0 = (1 : Equiv.Perm ℚ) 0 := by rw [h']
  rw [hz, Equiv.Perm.one_apply, add_zero] at h0
  exact_mod_cast h0

/-- No `BS(m, n)` embeds in the infinite cyclic group. -/
theorem not_embeds_int {m n : ℤ} (hm : m ≠ 0) (hn : n ≠ 0)
    (f : BaumslagSolitar m n →* Multiplicative ℤ) : ¬Function.Injective f := by
  intro hf
  obtain ⟨g, hga, hgt⟩ := exists_hom (H := Multiplicative ℤ) (m := m) (n := n) 1 (.ofAdd 1) (by simp)
  set a : BaumslagSolitar m n := PresentedGroup.of 0
  set t : BaumslagSolitar m n := PresentedGroup.of 1
  have h : a ^ (f t).toAdd = t ^ (f a).toAdd := hf <| by
    rw [map_zpow, map_zpow]
    apply Multiplicative.toAdd.injective
    simp [mul_comm]
  have h0 : (f a).toAdd = 0 := by
    have := congrArg g h
    rw [map_zpow, map_zpow, hga, hgt, one_zpow] at this
    simpa using (congrArg Multiplicative.toAdd this).symm
  have h1 : a = 1 := hf (by rw [map_one]; exact Multiplicative.toAdd.injective h0)
  simpa using a_infinite hm hn 1 (by simpa using h1)

/-- The hypothesis holds for `⟨a | 1⟩ = ℤ`, an infinite group. -/
theorem hypothesis_holds (m n : ℤ) (hm : m ≠ 0) (hn : n ≠ 0) :
    ¬∃ H : Subgroup (PresentedGroup {(1 : FreeGroup (Fin 1))}), Nonempty (H ≃* BaumslagSolitar m n) := by
  rw [exists_subgroup_iff]
  rintro ⟨f, hf⟩
  let u : FreeGroup (Fin 1) →* Multiplicative ℤ := FreeGroup.lift fun _ ↦ .ofAdd 1
  have hu : Function.Injective u := by
    rw [injective_iff_map_eq_one]
    intro x hx
    obtain ⟨k, rfl⟩ : ∃ k : ℤ, x = .of 0 ^ k := by
      induction x using FreeGroup.induction_on with
      | one => exact ⟨0, by simp⟩
      | of i => exact ⟨1, by simp [Subsingleton.elim i 0]⟩
      | inv_of i _ => exact ⟨-1, by simp [Subsingleton.elim i 0]⟩
      | mul x y hx' hy' =>
        have hk (z : FreeGroup (Fin 1)) : ∃ k : ℤ, z = .of 0 ^ k := by
          induction z using FreeGroup.induction_on with
          | one => exact ⟨0, by simp⟩
          | of i => exact ⟨1, by simp [Subsingleton.elim i 0]⟩
          | inv_of i _ => exact ⟨-1, by simp [Subsingleton.elim i 0]⟩
          | mul x y hx hy =>
            obtain ⟨i, rfl⟩ := hx
            obtain ⟨j, rfl⟩ := hy
            exact ⟨i + j, by rw [zpow_add]⟩
        exact hk _
    have : k = 0 := by simpa [u] using congrArg Multiplicative.toAdd hx
    simp [this]
  let v : PresentedGroup {(1 : FreeGroup (Fin 1))} →* Multiplicative ℤ :=
    PresentedGroup.toGroup (f := fun _ ↦ .ofAdd 1) (by rintro _ rfl; simp)
  have hv : Function.Injective v := by
    rw [injective_iff_map_eq_one]
    intro x hx
    obtain ⟨y, rfl⟩ := PresentedGroup.mk_surjective _ x
    have : y = 1 := hu (by rw [map_one]; exact hx)
    simp [this]
  exact not_embeds_int hm hn (v.comp f) (hv.comp hf)

theorem exists_form {G : Type*} [Group G] {a t : G} (hc : Commute t a)
    (hg : Subgroup.closure {a, t} = ⊤) (x : G) : ∃ i j : ℤ, x = a ^ i * t ^ j := by
  have hx : x ∈ Subgroup.closure {a, t} := hg ▸ Subgroup.mem_top x
  induction hx using Subgroup.closure_induction with
  | mem x hx =>
    rcases hx with rfl | rfl
    · exact ⟨1, 0, by simp⟩
    · exact ⟨0, 1, by simp⟩
  | one => exact ⟨0, 0, by simp⟩
  | mul x y _ _ hx hy =>
    obtain ⟨i, j, rfl⟩ := hx
    obtain ⟨k, l, rfl⟩ := hy
    refine ⟨i + k, j + l, ?_⟩
    rw [zpow_add, zpow_add, mul_assoc, mul_assoc, ← mul_assoc (t ^ j), (hc.zpow_zpow j k).eq,
      mul_assoc]
  | inv x _ hx =>
    obtain ⟨i, j, rfl⟩ := hx
    exact ⟨-i, -j, by rw [mul_inv_rev, ← zpow_neg, ← zpow_neg, (hc.zpow_zpow _ _).eq]⟩

/-- `BS(1, 1)` is `ℤ²`. -/
theorem bs_one_one : Nonempty (BaumslagSolitar 1 1 ≃* Multiplicative ℤ × Multiplicative ℤ) := by
  obtain ⟨f, ha, ht⟩ := exists_hom (m := 1) (n := 1) (H := Multiplicative ℤ × Multiplicative ℤ)
    (.ofAdd 1, 1) (1, .ofAdd 1) (by simp)
  have hc : Commute (PresentedGroup.of 1 : BaumslagSolitar 1 1) (PresentedGroup.of 0) := by
    have := bs_relation 1 1
    exact mul_inv_eq_iff_eq_mul.mp ((congrArg (_ * · * _) (zpow_one _).symm).trans
      (this.trans (zpow_one _)))
  have hform := exists_form hc (by
    rw [← PresentedGroup.closure_range_of]
    congr 1
    ext x
    simp [Fin.exists_fin_two, eq_comm])
  have hf (i j : ℤ) : f (PresentedGroup.of 0 ^ i * PresentedGroup.of 1 ^ j) =
      (.ofAdd i, .ofAdd j) := by
    rw [map_mul, map_zpow, map_zpow, ha, ht]
    ext <;> simp [← ofAdd_zsmul]
  refine ⟨MulEquiv.ofBijective f ⟨?_, ?_⟩⟩
  · rw [injective_iff_map_eq_one]
    intro x hx
    obtain ⟨i, j, rfl⟩ := hform x
    rw [hf] at hx
    obtain ⟨h1, h2⟩ := Prod.ext_iff.mp hx
    have h1' : i = 0 := h1
    have h2' : j = 0 := h2
    simp [h1', h2']
  · rintro ⟨x, y⟩
    exact ⟨_, hf x.toAdd y.toAdd⟩

/-- The group with the relator of `BS(m, n)` contains `BS(m, n)`. So the hypothesis fails for it, as
it should, if `m` and `n` are nonzero. -/
theorem hypothesis_fails (m n : ℤ) : ∃ H : Subgroup
    (PresentedGroup {(.of 1 * .of 0 ^ m * (.of 1)⁻¹ * (.of 0 ^ n)⁻¹ : FreeGroup (Fin 2))}),
    Nonempty (H ≃* BaumslagSolitar m n) := ⟨⊤, ⟨Subgroup.topEquiv⟩⟩

end Gersten.StatementTests
