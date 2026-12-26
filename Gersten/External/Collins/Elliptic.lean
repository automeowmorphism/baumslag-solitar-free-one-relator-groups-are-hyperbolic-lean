module

public import Gersten.External.Collins.Vertex
public import TauCeti.Algebra.Group.Subgroup.Ker
import TauCeti.GroupTheory.GTree.Axis
import TauCeti.GroupTheory.GTree.FixedPoint
import TauCeti.GroupTheory.GraphOfGroups.BassSerre.OneEdge
import Mathlib.Tactic.Group

/-!
# Two subgroups that meet in a conjugate of the base group

Let `X` and `Y` be subgroups of an HNN extension that contain the stable letter. We show that a
noncyclic subgroup of `X ∩ gYg⁻¹` that lies in a conjugate of the base group comes from the base
group. We also derive from Serre's lemma that some pairs of elements lie in one conjugate of the
base group.
-/

public section

open HNNExtension
open scoped Pointwise

namespace Gersten.Collins

/-- If `x`, `x'` and `xx'` have nonzero powers in conjugates of the base group, then one conjugate
contains `x` and `x'`. -/
theorem exists_common_conj {K C : Type} [Group K] [Group C] {f g : C →* K}
    (hf : Function.Injective f) (hg : Function.Injective g) (hfg : f.ker = g.ker)
    {x x' : HNNExtension K f.range g.range (f.rangeEquivRange g hfg)}
    (h : ∀ y ∈ ({x, x', x * x'} : Set _), ∃ n : ℤ, n ≠ 0 ∧ ∃ w,
      w⁻¹ * y ^ n * w ∈ (of : K →* HNNExtension K f.range g.range _).range) :
    ∃ w, ∀ y ∈ Subgroup.closure {x, x'},
      w⁻¹ * y * w ∈ (of : K →* HNNExtension K f.range g.range _).range := by
  obtain ⟨b⟩ : Nonempty (TauCeti.SerreGraph.rose Unit).V := ⟨()⟩
  let e := TauCeti.GraphOfGroups.π₁.equivHNNExtension f g hf hg b
  let T := TauCeti.GraphOfGroups.bassSerreTree (TauCeti.GraphOfGroups.loop f g hf hg) b
  have key (H : Subgroup (HNNExtension K f.range g.range (f.rangeEquivRange g hfg))) :
      T.IsEllipticSubgroup (H.comap e.toMonoidHom) ↔
        ∃ w, H ≤ (of : K →* _).range.map (MulAut.conj w).toMonoidHom :=
    TauCeti.GraphOfGroups.bassSerreTree_loop_isEllipticSubgroup_comap_iff
  have hconj {w y : HNNExtension K f.range g.range (f.rangeEquivRange g hfg)} :
      y ∈ (of : K →* HNNExtension K f.range g.range (f.rangeEquivRange g hfg)).range.map
        (MulAut.conj w).toMonoidHom ↔ w⁻¹ * y * w ∈ (of : K →* _).range := by
    rw [← mem_conj_smul]; rfl
  have hell (y) (hy : y ∈ ({x, x', x * x'} : Set _)) : T.IsElliptic (e.symm y) := by
    obtain ⟨n, hn, w, hw⟩ := h y hy
    have := ((key (.zpowers (y ^ n))).mpr ⟨w, by
      rw [Subgroup.zpowers_le]; exact hconj.mpr hw⟩).isElliptic (g := e.symm (y ^ n)) (by simp)
    rw [map_zpow, TauCeti.GTree.isElliptic_zpow_iff] at this
    exact this.resolve_right hn
  obtain ⟨v, hv, hv'⟩ := TauCeti.GTree.exists_smul_eq_and_smul_eq_of_isElliptic_mul
    (hell x (by simp)) (hell x' (by simp)) (by simpa using hell (x * x') (by simp))
  obtain ⟨w, hw⟩ := (key (Subgroup.closure {x, x'})).mp <| by
    rw [TauCeti.GTree.isEllipticSubgroup_iff]
    refine ⟨v, fun y hy ↦ ?_⟩
    have hle : Subgroup.closure {x, x'} ≤
        (MulAction.stabilizer _ v).comap e.symm.toMonoidHom := by
      rw [Subgroup.closure_le]
      rintro _ (rfl | rfl)
      · exact hv
      · exact hv'
    simpa using hle hy
  exact ⟨w, fun y hy ↦ hconj.mp (hw hy)⟩

variable {K : Type*} [Group K] {A B : Subgroup K} {φ : A ≃* B} {S₀ T₀ : Subgroup K}

/-- The three hypotheses `hS'`, `hT'`, `hST` are Collins's theorem on conjugates in the base
group. The conclusion is that `g ∈ XY`, and that `N` is conjugate into `S₀ ∩ T₀`. -/
theorem exists_conj_le_inf (hS : ∀ a : A, (a : K) ∈ S₀ ↔ (φ a : K) ∈ S₀)
    (hT : ∀ a : A, (a : K) ∈ T₀ ↔ (φ a : K) ∈ T₀)
    (hS' : ∀ (u : ℤˣ) (v : K), IsCyclic ↥(S₀ ⊓ MulAut.conj v • toSubgroup A B u) ∨
      v ∈ (S₀ : Set K) * toSubgroup A B u)
    (hT' : ∀ (u : ℤˣ) (v : K), IsCyclic ↥(T₀ ⊓ MulAut.conj v • toSubgroup A B u) ∨
      v ∈ (T₀ : Set K) * toSubgroup A B u)
    (hST : ∀ v : K, IsCyclic ↥(S₀ ⊓ MulAut.conj v • T₀) ∨ v ∈ (S₀ : Set K) * T₀)
    {g : HNNExtension K A B φ} {N : Subgroup (HNNExtension K A B φ)} (hN : N ≤ withStable φ S₀)
    (hN' : N ≤ MulAut.conj g • withStable φ T₀) (hcyc : ¬IsCyclic N)
    {k : HNNExtension K A B φ} (hk : ∀ h ∈ N, k⁻¹ * h * k ∈ (of : K →* _).range) :
    ∃ d ∈ withStable φ S₀, ∃ d' ∈ withStable φ T₀, d = g * d' ∧
      ∀ h ∈ N, ∃ c ∈ S₀ ⊓ T₀, d⁻¹ * h * d = of c := by
  obtain ⟨α, hα, v, hv⟩ := exists_eq_mul_of hS hS' hN hcyc hk
  obtain ⟨β, hβ, v', hv'⟩ := exists_eq_mul_of hT hT' (N := MulAut.conj g⁻¹ • N) (k := g⁻¹ * k)
    (fun h hh ↦ by
      rw [mem_conj_smul] at hh
      convert! mem_conj_smul.mp (hN' hh) using 1
      group) (fun h ↦ hcyc <|
      isCyclic_of_conj (MonoidHom.id _) h (x := g) fun h hh ↦ ⟨g⁻¹ * h * g, by
        rw [mem_conj_smul, show g⁻¹⁻¹ * (g⁻¹ * h * g) * g⁻¹ = h by group]
        exact hh, rfl⟩) fun h hh ↦ by
      rw [mem_conj_smul] at hh
      convert! hk _ hh using 1
      group
  have hg : α⁻¹ * g * β = of (v * v'⁻¹) := by
    rw [map_mul, map_inv, show (of v : HNNExtension K A B φ) = α⁻¹ * k by rw [hv]; group,
      show (of v' : HNNExtension K A B φ) = β⁻¹ * (g⁻¹ * k) by rw [hv']; group]
    group
  have hbase (h) (hh : h ∈ N) : ∃ a ∈ S₀, α⁻¹ * h * α = of a ∧
      (v * v'⁻¹)⁻¹ * a * (v * v'⁻¹) ∈ T₀ := by
    obtain ⟨c, hc⟩ := hk h hh
    have h1 : α⁻¹ * h * α = of (v * c * v⁻¹) := by
      rw [map_mul, map_mul, hc, hv, map_inv]; group
    refine ⟨_, mem_of_of_mem hS (h1 ▸ mul_mem (mul_mem (inv_mem hα) (hN hh)) hα), h1,
      mem_of_of_mem hT ?_⟩
    rw [map_mul, map_mul, map_inv, ← h1, ← hg,
      show (α⁻¹ * g * β)⁻¹ * (α⁻¹ * h * α) * (α⁻¹ * g * β) = β⁻¹ * (g⁻¹ * h * g) * β by group]
    exact mul_mem (mul_mem (inv_mem hβ) (mem_conj_smul.mp (hN' hh))) hβ
  rcases hST (v * v'⁻¹) with h | ⟨α₀, hα₀, β₀, hβ₀, h⟩
  · refine (hcyc (isCyclic_of_conj of h (x := α) fun h hh ↦ ?_)).elim
    obtain ⟨a, ha, hha, haT⟩ := hbase h hh
    exact ⟨a, ⟨ha, mem_conj_smul.mpr haT⟩, hha⟩
  · dsimp only at h
    rw [SetLike.mem_coe] at hα₀ hβ₀
    refine ⟨α * of α₀, mul_mem hα (of_mem hα₀), β * of β₀⁻¹, mul_mem hβ (of_mem (inv_mem hβ₀)),
      ?_, fun x hx ↦ ?_⟩
    · rw [← h, map_mul] at hg
      rw [map_inv, ← mul_assoc, eq_mul_inv_iff_mul_eq, mul_assoc, ← hg]
      group
    · obtain ⟨a, ha, hha, haT⟩ := hbase x hx
      refine ⟨α₀⁻¹ * a * α₀, Subgroup.mem_inf.mpr
        ⟨mul_mem (mul_mem (inv_mem hα₀) ha) hα₀, ?_⟩, ?_⟩
      · rw [← h] at haT
        have := T₀.mul_mem (T₀.mul_mem hβ₀ haT) (T₀.inv_mem hβ₀)
        convert! this using 1
        group
      · rw [map_mul, map_mul, map_inv, ← hha]
        group

end Gersten.Collins
