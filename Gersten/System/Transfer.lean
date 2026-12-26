module

public import Gersten.System.Window
import TauCeti.GroupTheory.FreeGroup.Howson

/-!
# Transfer of ends between frames

An element `h` of `G` conjugates part of `F` into `F`. This gives a map between parts of the
boundary of `F`, which we describe by the relation `Transfer f h ξ ξ'`: the end `ξ'` is what `ξ`
looks like from the frame `h`.
-/

@[expose] public section

open Filter Topology
open scoped Pointwise

namespace Gersten

variable {ι G : Type*} [Finite ι] [DecidableEq ι] [Group G]

/-- `ξ'` is the image of `ξ` under the partial conjugation `x ↦ h⁻¹ * x * h`. The partial
conjugation is defined on a finitely generated subgroup, parametrized by `a`, whose limit set
contains `ξ`. -/
def Transfer (f : FreeGroup ι →* G) (h : G) (ξ ξ' : Flow ι) : Prop :=
  ∃ (k : ℕ) (a b : FreeGroup (Fin k) →* FreeGroup ι) (ha : Function.Injective a)
    (hb : Function.Injective b), (∀ x, f (a x) = h * f (b x) * h⁻¹) ∧
      ∃ η : Flow (Fin k), η.IsEnd ∧ η.map a ha = ξ ∧ η.map b hb = ξ'

variable {f : FreeGroup ι →* G} {t : G} {height : G →* Multiplicative ℤ} {h h' : G}
  {ξ ξ' ξ'' : Flow ι}

omit [Finite ι] [DecidableEq ι] in
/-- A parametrization of a subgroup of the range of `a` factors through `a`. -/
private lemma exists_comp_eq {κ κ' : Type*} {a : FreeGroup κ →* FreeGroup ι}
    {c : FreeGroup κ' →* FreeGroup ι} (ha : Function.Injective a) (hc : Function.Injective c)
    (h : c.range ≤ a.range) :
    ∃ u : FreeGroup κ' →* FreeGroup κ, Function.Injective u ∧ a.comp u = c := by
  have hu : a.comp ((a.ofInjective ha).symm.toMonoidHom.comp
      (c.codRestrict a.range fun x ↦ h ⟨x, rfl⟩)) = c := by
    ext1 x
    exact congrArg Subtype.val ((a.ofInjective ha).apply_symm_apply ⟨c (.of x), h ⟨_, rfl⟩⟩)
  refine ⟨_, .of_comp (f := a) ?_, hu⟩
  rwa [← MonoidHom.coe_comp, hu]

omit [Finite ι] [DecidableEq ι] in
/-- A finitely generated subgroup that `h` conjugates into `F` can be parametrized together with
its image. -/
private lemma exists_param (hf : Function.Injective f) {K : Subgroup (FreeGroup ι)} (hK : K.FG)
    (hKh : ∀ x ∈ K, ∃ y, f x = h * f y * h⁻¹) :
    ∃ (k : ℕ) (a b : FreeGroup (Fin k) →* FreeGroup ι) (_ : Function.Injective a)
      (_ : Function.Injective b), (∀ x, f (a x) = h * f (b x) * h⁻¹) ∧ a.range = K := by
  obtain ⟨k, a, ha, rfl⟩ := exists_injective_range_eq hK
  choose b hb using fun x ↦ hKh (a x) ⟨x, rfl⟩
  refine ⟨k, a, .mk' b fun x y ↦ hf ?_, ha, fun x y hxy ↦ ha (hf ?_), hb, rfl⟩
  · have := hb (x * y)
    rw [map_mul, map_mul, hb, hb] at this
    rw [map_mul, ← mul_right_inj h, ← mul_left_inj h⁻¹, ← this]
    group
  · rw [hb, hb]
    exact congrArg (fun z ↦ h * f z * h⁻¹) hxy

namespace Transfer

lemma isEnd (hT : Transfer f h ξ ξ') : ξ.IsEnd ∧ ξ'.IsEnd := by
  obtain ⟨k, a, b, ha, hb, -, η, hη, rfl, rfl⟩ := hT
  exact ⟨(Flow.isEnd_map ha).mpr hη, (Flow.isEnd_map hb).mpr hη⟩

lemma isRational_iff (hT : Transfer f h ξ ξ') : ξ.IsRational ↔ ξ'.IsRational := by
  obtain ⟨k, a, b, ha, hb, -, η, -, rfl, rfl⟩ := hT
  rw [Flow.isRational_map, Flow.isRational_map]

lemma apply (f : FreeGroup ι →* G) (p : FreeGroup ι) (hξ : ξ.IsEnd) :
    Transfer f (f p) ξ (p⁻¹ • ξ) := by
  obtain ⟨k, a, ha, hr⟩ := exists_injective_range_eq
    ((Group.fg_iff_subgroup_fg (⊤ : Subgroup (FreeGroup ι))).mp inferInstance)
  have hmem : ξ ∈ Flow.limitSet a.range := by
    rw [hr]
    exact ⟨hξ, by simpa using Flow.denseRange_ofVertex ξ⟩
  rw [Flow.limitSet_range ha] at hmem
  obtain ⟨η, hη, rfl⟩ := hmem
  exact ⟨k, a, (MulAut.conj p⁻¹).toMonoidHom.comp a, ha, (MulAut.conj p⁻¹).injective.comp ha,
    fun x ↦ by simp [mul_assoc], η, hη, rfl, Flow.map_conj ha p⁻¹ hη⟩

lemma symm (hT : Transfer f h ξ ξ') : Transfer f h⁻¹ ξ' ξ := by
  obtain ⟨k, a, b, ha, hb, hab, η, hη, h1, h2⟩ := hT
  exact ⟨k, b, a, hb, ha, fun x ↦ by simp [hab, mul_assoc], η, hη, h2, h1⟩

lemma trans (hT : Transfer f h ξ ξ') (hT' : Transfer f h' ξ' ξ'') : Transfer f (h * h') ξ ξ'' := by
  obtain ⟨k, a, b, ha, hb, hab, η, hη, rfl, rfl⟩ := hT
  obtain ⟨k', a', b', ha', hb', hab', η', hη', h1, rfl⟩ := hT'
  -- Restrict both maps to the intersection of the two subgroups in the middle.
  have hfg {n : ℕ} (c : FreeGroup (Fin n) →* FreeGroup ι) : c.range.FG :=
    (Group.fg_iff_subgroup_fg _).mp inferInstance
  obtain ⟨n, c, hc, hr⟩ := exists_injective_range_eq
    ((hfg b).inf_of_isFreeGroup (hfg a'))
  have hmem : η.map b hb ∈ Flow.limitSet c.range := by
    rw [hr, Flow.limitSet_inf (hfg b) (hfg a'), Flow.limitSet_range hb, Flow.limitSet_range ha']
    exact ⟨⟨η, hη, rfl⟩, η', hη', h1⟩
  rw [Flow.limitSet_range hc] at hmem
  obtain ⟨ζ, hζ, h2⟩ := hmem
  obtain ⟨u, hu, rfl⟩ := exists_comp_eq hb hc (hr.trans_le inf_le_left)
  obtain ⟨u', hu', h3⟩ := exists_comp_eq ha' hc (hr.trans_le inf_le_right)
  obtain rfl : ζ.map u hu = η := Flow.map_injective hb ((Flow.map_map hu hb ζ).trans h2)
  obtain rfl : ζ.map u' hu' = η' := by
    refine Flow.map_injective ha' ((Flow.map_map hu' ha' ζ).trans ?_)
    rw [h1, ← h2]
    congr 1
  refine ⟨n, a.comp u, b'.comp u', ha.comp hu, hb'.comp hu', fun x ↦ ?_, ζ, hζ,
    (Flow.map_map hu ha ζ).symm, (Flow.map_map hu' hb' ζ).symm⟩
  have h4 : a' (u' x) = b (u x) := DFunLike.congr_fun h3 x
  simp only [MonoidHom.comp_apply, hab, ← h4, hab']
  group

lemma unique (hf : Function.Injective f) (hT : Transfer f h ξ ξ') (hT' : Transfer f h ξ ξ'') :
    ξ' = ξ'' := by
  obtain ⟨k, a, b, ha, hb, hab, η, -, rfl, rfl⟩ := hT.symm.trans hT'
  obtain rfl : a = b := by
    ext1 x
    exact hf (by simpa using hab (.of x))
  rfl

/-- Translation by an element that is itself conjugated into `F` commutes with the transfer. -/
lemma smul {x y : FreeGroup ι} (hT : Transfer f h ξ ξ') (hxy : f x = h * f y * h⁻¹) :
    Transfer f h (x • ξ) (y • ξ') := by
  have h1 := apply f x (Flow.isEnd_smul (g := x).mpr hT.isEnd.1)
  have h2 := apply f y⁻¹ hT.isEnd.2
  rw [inv_smul_smul] at h1
  rw [inv_inv] at h2
  convert (h1.trans hT).trans h2 using 1
  simp [hxy]

end Transfer

/-- An end in the limit set of a window stabilizer can be transferred to each edge of the window. -/
lemma IsSystem.exists_transfer (hS : IsSystem f t height) {l r : ℕ} {E : ℤ → G ⧸ f.range}
    (hE : IsWindow f t l r E) {s : ℤ} (hs : s ∈ Set.Icc (-l : ℤ) r) (hEs : E s = h)
    (hξ : ξ ∈ Flow.limitSet (windowStab l r E)) : ∃ ξ', Transfer f h ξ ξ' := by
  obtain ⟨k, a, b, ha, hb, hab, hr⟩ := exists_param (h := h) hS.injective (hS.fg_windowStab hE)
    fun x hx ↦ by
      have := hx s hs
      rw [hEs] at this
      obtain ⟨y, hy⟩ := QuotientGroup.eq.mp this.symm
      exact ⟨y, by simp [hy, mul_assoc]⟩
  rw [← hr, Flow.limitSet_range ha] at hξ
  obtain ⟨η, hη, rfl⟩ := hξ
  exact ⟨_, k, a, b, ha, hb, hab, η, hη, rfl, rfl⟩

/-- On a fixed finitely generated subgroup the transfer is continuous. -/
lemma Transfer.tendsto (hf : Function.Injective f) {K : Subgroup (FreeGroup ι)} (hK : K.FG)
    (hKh : ∀ x ∈ K, ∃ y, f x = h * f y * h⁻¹) {α : Type*} {u : Filter α} {x x' : α → Flow ι}
    (hx : ∀ᶠ n in u, x n ∈ Flow.limitSet K ∧ Transfer f h (x n) (x' n)) (hξ : Tendsto x u (𝓝 ξ))
    (hξK : ξ ∈ Flow.limitSet K) (hT : Transfer f h ξ ξ') : Tendsto x' u (𝓝 ξ') := by
  obtain ⟨k, a, b, ha, hb, hab, rfl⟩ := exists_param hf hK hKh
  have key {ζ ζ' : Flow ι} (hζ : ζ ∈ Flow.limitSet a.range) (hT : Transfer f h ζ ζ') :
      ∃ η : Flow (Fin k), η.map a ha = ζ ∧ η.map b hb = ζ' := by
    rw [Flow.limitSet_range ha] at hζ
    obtain ⟨η, hη, rfl⟩ := hζ
    exact ⟨η, rfl, Transfer.unique hf ⟨k, a, b, ha, hb, hab, η, hη, rfl, rfl⟩ hT⟩
  obtain ⟨η, rfl, rfl⟩ := key hξK hT
  have : ∀ n, ∃ y : Flow (Fin k), (x n ∈ Flow.limitSet a.range ∧ Transfer f h (x n) (x' n)) →
      y.map a ha = x n ∧ y.map b hb = x' n := fun n ↦ by
    by_cases hn : x n ∈ Flow.limitSet a.range ∧ Transfer f h (x n) (x' n)
    · obtain ⟨y, hy⟩ := key hn.1 hn.2
      exact ⟨y, fun _ ↦ hy⟩
    · exact ⟨η, fun h ↦ absurd h hn⟩
  choose y hy using this
  have ht : Tendsto y u (𝓝 η) := by
    rw [((Flow.continuous_map ha).isClosedEmbedding (Flow.map_injective ha)).tendsto_nhds_iff]
    exact hξ.congr' (hx.mono fun n hn ↦ (hy n hn).1.symm)
  exact (((Flow.continuous_map hb).tendsto η).comp ht).congr' (hx.mono fun n hn ↦ (hy n hn).2)

/-- The path `E` seen from a frame `h` of its edge `s`. -/
def shiftPath (h : G) (s : ℤ) (E : ℤ → G ⧸ f.range) : ℤ → G ⧸ f.range := fun j ↦ h⁻¹ • E (s + j)

omit [Finite ι] [DecidableEq ι] in
lemma IsPath.shiftPath {E : ℤ → G ⧸ f.range} (hE : IsPath f t E) {s : ℤ} (hs : E s = h) :
    IsPath f t (shiftPath h s E) := by
  refine fun n ↦ ⟨?_, fun j hj ↦ ?_⟩
  · rw [Gersten.shiftPath, add_zero, hs]
    exact congrArg _ (inv_mul_cancel h)
  · obtain ⟨g, p, h1, h2⟩ := (hE (n + s.natAbs)).step (s + j)
      (by simp only [Set.mem_Ico] at hj ⊢; omega)
    refine ⟨h⁻¹ * g, p, ?_, ?_⟩
    · rw [Gersten.shiftPath, h1]
      rfl
    · rw [Gersten.shiftPath, ← add_assoc, h2]
      change ((h⁻¹ * (g * f p * t) : G) : G ⧸ f.range) = _
      simp only [mul_assoc]

end Gersten
