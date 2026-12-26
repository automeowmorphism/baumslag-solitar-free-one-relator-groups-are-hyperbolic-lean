module

public import Gersten.System.Special
import Gersten.System.Cylinder
import Gersten.System.Lag

/-!
# There is no stationary current

The transfer along the trajectory of a special end `ξ` produces special ends. There are finitely
many, so for some `v` of nonzero height the transfer by `v` fixes a special end. By `ray:lag` this
transfer or its inverse moves the ray to the end towards the end, which contradicts
`IsStationary.false_of_lag`.
-/

public section

open Filter

namespace Gersten

variable {ι G : Type*} [Finite ι] [DecidableEq ι] [Group G] {f : FreeGroup ι →* G} {t : G}
  {height : G →* Multiplicative ℤ} {μ : Current ι} {E : ℤ → G ⧸ f.range}

open Flow

/-- Transfer along a trajectory maps a special end to a special end, for a suitable frame. -/
private lemma IsSystem.exists_special_transfer (hS : IsSystem f t height) (hμ : μ.IsLine)
    {ζ ζ' ξ : Flow ι} (hE : IsTrajectoryOf t μ E (ζ, ξ)) (hE' : IsTrajectoryOf t μ E (ζ', ξ))
    (hne : ζ ≠ ζ') (s : ℤ) : ∃ (g : G) (p : Flow ι × Flow ι), E s = g ∧ Transfer f g ζ p.1 ∧
      Transfer f g ξ p.2 ∧ p.2 ∈ specialEnds μ ∧ 1 ∈ hull p.1 p.2 := by
  obtain ⟨h, hh⟩ := QuotientGroup.mk_surjective (E s)
  have hs : s ∈ Set.Icc (-(s.natAbs : ℕ) : ℤ) (s.natAbs : ℕ) := ⟨by omega, by omega⟩
  obtain ⟨ζ₁, h₁⟩ := hS.exists_transfer (hE.isPath _) hs hh.symm (hE.mem_limitSet _).1
  obtain ⟨ζ₂, h₂⟩ := hS.exists_transfer (hE.isPath _) hs hh.symm (hE'.mem_limitSet _).1
  obtain ⟨ξ₁, h₃⟩ := hS.exists_transfer (hE.isPath _) hs hh.symm (hE.mem_limitSet _).2
  have hp₁ := hE.transfer_mem (p' := (ζ₁, ξ₁)) hh.symm h₁ h₃
  have hp₂ := hE'.transfer_mem (p' := (ζ₂, ξ₁)) hh.symm h₂ h₃
  obtain ⟨v, h4, h5, h6⟩ := exists_apply_ne h₁.isEnd.2 h₂.isEnd.2 h₃.isEnd.2
    (fun h ↦ hne (h₁.symm.unique hS.injective (h ▸ h₂.symm)))
    (isLine_of_mem_supportLines hμ hp₁).2.2 (isLine_of_mem_supportLines hμ hp₂).2.2
  refine ⟨h * f v, v⁻¹ • (ζ₁, ξ₁), ?_, h₁.trans (.apply f v h₁.isEnd.2),
    h₃.trans (.apply f v h₃.isEnd.2), ⟨v⁻¹ • ζ₁, v⁻¹ • ζ₂, smul_mem_supportLines _ hp₁,
      smul_mem_supportLines _ hp₂, by simpa using h4, by simpa using h5, by simpa using h6⟩,
    .inr (by simpa using h4)⟩
  rw [← hh, QuotientGroup.eq]
  simp

omit [Finite ι] [DecidableEq ι] in
/-- A finitely generated subgroup that `v` conjugates into `F` can be parametrized together with
its image. -/
private lemma exists_param (hf : Function.Injective f) {K : Subgroup (FreeGroup ι)} (hK : K.FG)
    {v : G} (hKv : ∀ x ∈ K, ∃ y, f x = v * f y * v⁻¹) :
    ∃ (k : ℕ) (θ θ' : FreeGroup (Fin k) →* FreeGroup ι), Function.Injective θ ∧
      Function.Injective θ' ∧ (∀ x, f (θ x) = v * f (θ' x) * v⁻¹) ∧ θ.range = K := by
  obtain ⟨k, θ, hθ, rfl⟩ := exists_injective_range_eq hK
  choose θ' h using fun x ↦ hKv (θ x) ⟨x, rfl⟩
  refine ⟨k, θ, .mk' θ' fun x y ↦ hf ?_, hθ, fun x y hxy ↦ hθ (hf ?_), h, rfl⟩
  · have := h (x * y)
    rw [map_mul, map_mul, h, h] at this
    rw [map_mul, ← mul_right_inj v, ← mul_left_inj v⁻¹, ← this]
    group
  · rw [h, h]
    exact congrArg (fun z ↦ v * f z * v⁻¹) hxy

/-- There is no stationary current. -/
theorem IsStationary.false (hbr : BrinkmannExpansion) (hS : IsSystem f t height)
    (hμ : IsStationary f t μ) : False := by
  obtain ⟨ξ₀, ζ, ζ', hζ, hζ', -, -, hne⟩ := hμ.nonempty_specialEnds hbr hS
  obtain ⟨E, hE⟩ := hμ.exists_isTrajectoryOf hS hζ
  obtain ⟨E', hE'⟩ := hμ.exists_isTrajectoryOf hS hζ'
  obtain rfl := hμ.trajectory_unique hbr hS hζ hE hE' rfl
  -- Two of the transferred ends agree.
  choose g p hg h₁ h₂ hp h1 using fun s : ℕ ↦
    hS.exists_special_transfer hμ.isLine hE hE' (fun h ↦ hne (by rw [h])) s
  obtain ⟨s, q, hq, hξ⟩ : ∃ s q : ℕ, 0 < q ∧ (p s).2 = (p (s + q)).2 := by
    obtain ⟨s, -, s', -, hne, h⟩ := Set.infinite_univ.exists_ne_map_eq_of_mapsTo
      (f := fun s ↦ (p s).2) (fun s _ ↦ hp s) (hμ.finite_specialEnds hbr hS)
    rcases hne.lt_or_gt with h' | h'
    · exact ⟨s, s' - s, by omega, by rwa [Nat.add_sub_cancel' h'.le]⟩
    · exact ⟨s', s - s', by omega, by rw [Nat.add_sub_cancel' h'.le]; exact h.symm⟩
  have hpμ s : p s ∈ supportLines μ := hE.transfer_mem (hg s) (h₁ s) (h₂ s)
  have hE₁ := hE.shiftPath hS (hg s) (h₁ s) (h₂ s)
  have hE₂ := hE.shiftPath hS (hg (s + q)) (h₁ (s + q)) (h₂ (s + q))
  have hEE := hμ.trajectory_unique hbr hS (hpμ s) hE₁ hE₂ hξ
  set E₁ := shiftPath (g s) s E
  set v := (g s)⁻¹ * g (s + q)
  have hTv : Transfer f v (p s).2 (p s).2 := (h₂ s).symm.trans (hξ ▸ h₂ (s + q))
  have hv : height v ≠ 1 := by
    rw [map_mul, map_inv, hS.height_eq hE.isPath _ _ (hg s), hS.height_eq hE.isPath _ _
      (hg (s + q)), ← ofAdd_neg, ← ofAdd_add]
    intro h
    have : -(s : ℤ) + (s + q : ℕ) = 0 := h
    omega
  -- The element `v` translates the path `E₁` by `q`.
  have hshift j : v • E₁ j = E₁ (j + q) := by
    conv_lhs => rw [hEE]
    simp only [E₁, v, shiftPath, mul_smul, smul_inv_smul]
    congr 2
    push_cast
    ring
  have hvq : E₁ q = v := by
    have := hshift 0
    rw [(hE₁.isPath 0).zero, zero_add] at this
    rw [← this]
    exact congrArg _ (mul_one v)
  have hconj {x : FreeGroup ι} {u : G} (h : f x • (u : G ⧸ f.range) = u) :
      ∃ y, f x = u * f y * u⁻¹ := by
    obtain ⟨y, hy⟩ := QuotientGroup.eq.mp (h.symm : (u : G ⧸ f.range) = (f x * u : G))
    exact ⟨y, by simp [hy, mul_assoc]⟩
  -- Parametrize the domain and the image of the transfer by `v`.
  have hw : IsWindow f t 0 q E₁ := ⟨(hE₁.isPath 0).zero, fun j _ ↦ hE₁.isPath.exists_step j⟩
  have hqmem : (q : ℤ) ∈ Set.Icc (-(0 : ℕ) : ℤ) q := ⟨by omega, le_rfl⟩
  obtain ⟨k, θ, θ', hθ, hθ', hθθ', hr⟩ := exists_param hS.injective (hS.fg_windowStab hw)
    fun x hx ↦ hconj (hvq ▸ hx q hqmem)
  have hr' : windowStab q 0 E₁ ≤ θ'.range := by
    intro y hy
    have hvi j : v⁻¹ • E₁ j = E₁ (j - q) := by rw [inv_smul_eq_iff, hshift, sub_add_cancel]
    have hfix j (hj : j ∈ Set.Icc (-(0 : ℕ) : ℤ) q) : (v * f y * v⁻¹) • E₁ j = E₁ j := by
      rw [mul_smul, mul_smul, hvi, hy _ ⟨by have := hj.1; omega, by have := hj.2; omega⟩, hshift,
        sub_add_cancel]
    obtain ⟨x, hx⟩ : v * f y * v⁻¹ ∈ f.range := by
      have := hfix 0 (by simp)
      rw [hw.zero, MulAction.Quotient.smul_mk, eq_comm, QuotientGroup.eq] at this
      simpa using this
    obtain ⟨z, rfl⟩ : x ∈ θ.range := hr ▸ fun j hj ↦ hx ▸ hfix j hj
    refine ⟨z, hS.injective ?_⟩
    rw [hθθ'] at hx
    simpa using hx
  have hcomap := hμ.comap_eq hS hw hqmem hvq hθ hθ' hθθ' hr.le
  obtain ⟨η, hη, hηξ⟩ : (p s).2 ∈ map θ hθ '' {ξ | ξ.IsEnd} := by
    rw [← limitSet_range hθ, hr]
    exact limitSet_mono (windowStab_anti (Nat.zero_le q) le_rfl) (hE₁.mem_limitSet q).2
  have hηξ' : η.map θ' hθ' = (p s).2 :=
    Transfer.unique hS.injective ⟨k, θ, θ', hθ, hθ', hθθ', η, hη, hηξ, rfl⟩ hTv
  have hne x (hx : x ≠ 1) : θ x ≠ θ' x := fun h ↦ by
    refine hS.not_commensurates ((map_ne_one_iff θ hθ).mpr hx) hv one_ne_zero one_ne_zero ?_
    rw [zpow_one]
    conv_lhs => rw [h]
    exact (hθθ' x).symm
  -- One of the two embeddings runs ahead of the other.
  obtain ⟨D, i, hi, hsurj⟩ := exists_index hθ hηξ
  obtain ⟨D', i', hi', hsurj'⟩ := exists_index hθ' hηξ'
  replace hi n := (hi n).trans (le_max_left D D')
  replace hi' n := (hi' n).trans (le_max_right D D')
  replace hsurj m := (hsurj m).imp fun _ h ↦ h.trans (le_max_left D D')
  replace hsurj' m := (hsurj' m).imp fun _ h ↦ h.trans (le_max_right D D')
  have hdom l r {K : Subgroup (FreeGroup ι)} (hK : windowStab l r E₁ ≤ K) s' :=
    (hμ.exists_forall_mem_limitSet hbr hS (hpμ s) hE₁ l r s').imp fun _ h N hN p hp hs hpN ↦
      (h N hN p hp hs hpN).imp (fun h ↦ limitSet_mono hK h) fun h ↦ limitSet_mono hK h
  rcases lag (h₂ s).isEnd.2 hη hne hi hi' with hlag | hlag
  · exact hμ.false_of_lag hbr hS (hpμ s) (h1 s) hθ hθ' hcomap (hdom 0 q hr.ge) hi hsurj hi' hlag
  · exact hμ.false_of_lag hbr hS (hpμ s) (h1 s) hθ' hθ hcomap.symm (hdom q 0 hr') hi' hsurj' hi
      hlag

end Gersten
