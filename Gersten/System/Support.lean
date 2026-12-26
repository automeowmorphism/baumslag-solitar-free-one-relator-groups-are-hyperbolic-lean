module

public import Gersten.Current.Comap
public import Gersten.System.Stationary
public import Gersten.System.Transfer
public import Mathlib.MeasureTheory.Measure.Support
import TauCeti.GroupTheory.FreeGroup.Howson

/-!
# Trajectories of the lines in the support

Let `μ` be a stationary current. This file proves the parts of `stat:transfers`, `stat:windows` and
`car:window-cores` that we use: every line in the support of `μ` follows a two-sided path, along
which it is transferred to other lines in the support, and the transfers preserve `μ`.
-/

@[expose] public section

open MeasureTheory Filter Topology
open scoped Pointwise

namespace Gersten

variable {ι G : Type*} [Finite ι] [DecidableEq ι] [Group G] {f : FreeGroup ι →* G} {t : G}
  {height : G →* Multiplicative ℤ} {μ : Current ι}

/-- The lines in the support of a current. -/
def supportLines (μ : Current ι) : Set (Flow ι × Flow ι) :=
  {p ∈ μ.toMeasure.support | ∃ v, p ∈ Flow.through v}

private instance : Countable (FreeGroup ι) := inferInstanceAs (Countable (Quot _))

omit [Finite ι] [DecidableEq ι] in
lemma isLine_of_mem_supportLines (hμ : μ.IsLine) {p} (hp : p ∈ supportLines μ) :
    Flow.IsLine p := by
  obtain ⟨hp, v, hv⟩ := hp
  have h : p ∈ {q : Flow ι × Flow ι | q.1.IsEnd ∧ q.2.IsEnd} :=
    Measure.support_subset_of_isClosed ((Flow.isClosed_setOf_isEnd.preimage continuous_fst).inter
      (Flow.isClosed_setOf_isEnd.preimage continuous_snd)) (hμ.mono fun _ h ↦ ⟨h.1, h.2.1⟩) hp
  exact ⟨h.1, h.2, fun he ↦ hv.elim (h.1 v) fun hne ↦ hne (by rw [he])⟩

omit [DecidableEq ι] in
/-- The support is invariant under homeomorphisms that preserve the measure. -/
private lemma mem_support_of_map_eq {T : Flow ι × Flow ι → Flow ι × Flow ι} (hT : Continuous T)
    (h : μ.toMeasure.map T = μ.toMeasure) {p} (hp : p ∈ μ.toMeasure.support) :
    T p ∈ μ.toMeasure.support := by
  rw [Measure.mem_support_iff_forall] at hp ⊢
  intro U hU
  obtain ⟨V, hVU, hV, hpV⟩ := mem_nhds_iff.mp hU
  refine lt_of_lt_of_le ?_ (measure_mono hVU)
  rw [← h, Measure.map_apply hT.measurable hV.measurableSet]
  exact hp _ ((hV.preimage hT).mem_nhds hpV)

omit [DecidableEq ι] in
lemma smul_mem_supportLines (g : FreeGroup ι) {p} (hp : p ∈ supportLines μ) :
    g • p ∈ supportLines μ := by
  obtain ⟨hp, v, hv⟩ := hp
  refine ⟨mem_support_of_map_eq (continuous_const_smul g) (μ.map_smul g) hp, g * v, ?_⟩
  exact (Flow.smul_through g v).ge hv

omit [DecidableEq ι] in
lemma swap_mem_supportLines {p} (hp : p ∈ supportLines μ) : p.swap ∈ supportLines μ := by
  obtain ⟨hp, v, hv⟩ := hp
  exact ⟨mem_support_of_map_eq continuous_swap μ.map_swap hp, v, (Flow.hull_comm p.1 p.2).le hv⟩

omit [Finite ι] [DecidableEq ι] in
lemma mem_supportLines_of_tendsto {α : Type*} {u : Filter α} [u.NeBot] {x : α → Flow ι × Flow ι}
    {p} (hx : ∀ᶠ n in u, x n ∈ supportLines μ) (h : Tendsto x u (𝓝 p)) {v}
    (hv : p ∈ Flow.through v) : p ∈ supportLines μ :=
  ⟨Measure.isClosed_support.mem_of_tendsto h (hx.mono fun _ h ↦ h.1), v, hv⟩

omit [Finite ι] [DecidableEq ι] in
lemma measure_pos_of_mem_supportLines {p} (hp : p ∈ supportLines μ) {K : Set (Flow ι × Flow ι)}
    (hK : IsClopen K) (hpK : p ∈ K) : 0 < μ.toMeasure K :=
  (Measure.mem_support_iff_forall p).mp hp.1 K (hK.isOpen.mem_nhds hpK)

omit [DecidableEq ι] in
lemma ae_mem_supportLines (μ : Current ι) : ∀ᵐ p ∂μ.toMeasure, p ∈ supportLines μ := by
  filter_upwards [μ.ae_mem_through, Measure.support_mem_ae (μ := μ.toMeasure)] with p h h'
  exact ⟨h', h⟩

/-- The path `E` is a trajectory of the line `p`: both ends of `p` lie in the limit set of the
stabilizer of every finite window, and the transfers of `p` along the path stay in the support. -/
structure IsTrajectoryOf (t : G) (μ : Current ι) (E : ℤ → G ⧸ f.range) (p : Flow ι × Flow ι) :
    Prop where
  isPath : IsPath f t E
  mem_limitSet n : p.1 ∈ Flow.limitSet (windowStab n n E) ∧ p.2 ∈ Flow.limitSet (windowStab n n E)
  not_isCyclic n : ¬IsCyclic (windowStab n n E)
  transfer_mem {s : ℤ} {h : G} {p' : Flow ι × Flow ι} (hs : E s = h)
    (h₁ : Transfer f h p.1 p'.1) (h₂ : Transfer f h p.2 p'.2) : p' ∈ supportLines μ

/-! ### Transfer preserves the current -/

/-- A homomorphism from a free group with values in the image of `φ` factors through `φ`. -/
private lemma exists_comp_eq {κ A B : Type*} [Group A] [Group B] (φ : A →* B)
    (a : FreeGroup κ →* B) (h : ∀ x, ∃ y, φ y = a x) :
    ∃ c : FreeGroup κ →* A, ∀ x, φ (c x) = a x := by
  choose c hc using fun i ↦ h (.of i)
  exact ⟨FreeGroup.lift c, DFunLike.congr_fun
    (FreeGroup.ext_hom (φ.comp (FreeGroup.lift c)) a fun i ↦ by simp [hc])⟩

omit [Finite ι] [DecidableEq ι] in
private lemma smul_mk_eq_iff {h : G} {x : FreeGroup ι} :
    f x • (h : G ⧸ f.range) = h ↔ ∃ y, h * f y * h⁻¹ = f x := by
  change (f x * h : G ⧸ f.range) = h ↔ _
  rw [eq_comm, QuotientGroup.eq]
  exact exists_congr fun y ↦ ⟨fun h ↦ by simp [h, mul_assoc], fun h ↦ by simp [← h, mul_assoc]⟩

/-- The homomorphisms `α` and `β` parametrize the overlap of the edge group with its neighbour
`u * F`, seen from both edges. -/
private structure IsOverlap (f : FreeGroup ι →* G) (u : G) {m : ℕ}
    (α β : FreeGroup (Fin m) →* FreeGroup ι) : Prop where
  left : Function.Injective α
  right : Function.Injective β
  eq x : f (α x) = u * f (β x) * u⁻¹
  exists_eq {x y} (h : f x = u * f y * u⁻¹) : ∃ z, α z = x

namespace IsOverlap

variable {u : G} {m : ℕ} {α β : FreeGroup (Fin m) →* FreeGroup ι}

omit [Finite ι] [DecidableEq ι] in
private lemma symm (hf : Function.Injective f) (h : IsOverlap f u α β) : IsOverlap f u⁻¹ β α := by
  refine ⟨h.right, h.left, fun x ↦ by simp [h.eq, mul_assoc], fun {x y} hxy ↦ ?_⟩
  obtain ⟨z, rfl⟩ := h.exists_eq (x := y) (y := x) (by simp [hxy, mul_assoc])
  exact ⟨z, hf (by simp [hxy, h.eq, mul_assoc])⟩

omit [Finite ι] [DecidableEq ι] in
/-- Every partial conjugation by `u` factors through the overlap. -/
private lemma exists_factor (hf : Function.Injective f) (h : IsOverlap f u α β) {k : ℕ}
    {a b : FreeGroup (Fin k) →* FreeGroup ι} (hab : ∀ x, f (a x) = u * f (b x) * u⁻¹) :
    ∃ c, a = α.comp c ∧ b = β.comp c := by
  obtain ⟨c, hc⟩ := exists_comp_eq α a fun x ↦ h.exists_eq (hab x)
  refine ⟨c, MonoidHom.ext fun x ↦ (hc x).symm, MonoidHom.ext fun x ↦ hf ?_⟩
  have := h.eq (c x)
  rw [hc, hab] at this
  exact mul_left_cancel (mul_right_cancel this)

private lemma exists_map_eq (hf : Function.Injective f) (h : IsOverlap f u α β) {ξ ξ' : Flow ι}
    (hT : Transfer f u ξ ξ') : ∃ η, Flow.map α h.left η = ξ ∧ Flow.map β h.right η = ξ' := by
  obtain ⟨k, a, b, ha, hb, hab, η, -, rfl, rfl⟩ := hT
  obtain ⟨c, rfl, rfl⟩ := h.exists_factor hf hab
  have hc : Function.Injective c := .of_comp ha
  exact ⟨Flow.map c hc η, Flow.map_map .., Flow.map_map ..⟩

private lemma transfer (h : IsOverlap f u α β) {η : Flow (Fin m)} (hη : η.IsEnd) :
    Transfer f u (Flow.map α h.left η) (Flow.map β h.right η) :=
  ⟨m, α, β, h.left, h.right, h.eq, η, hη, rfl, rfl⟩

/-- Different translates of the limit set of the overlap have only rational ends in common. The
window consists of the edge `j`, which is the neighbour, and the edge `F`. -/
private lemma exists_eq_of_mem_limitSet (hS : IsSystem f t height) (h : IsOverlap f u α β)
    {l r : ℕ} {j : ℤ} (hj : j ∈ Set.Icc (-l : ℤ) r)
    (hw : ∀ g, IsWindow f t l r fun s ↦ if s = j then (f g * u : G) else (1 : G))
    {g : FreeGroup ι} {ξ : Flow ι} (hξ : ¬ξ.IsRational) (h₁ : ξ ∈ Flow.limitSet α.range)
    (h₂ : g⁻¹ • ξ ∈ Flow.limitSet α.range) : ∃ z, α z = g := by
  have hsub (g : FreeGroup ι) : α.range.map (MulAut.conj g).toMonoidHom ≤
      windowStab l r fun s ↦ if s = j then ((f g * u : G) : G ⧸ f.range) else (1 : G) := by
    rintro _ ⟨_, ⟨z, rfl⟩, rfl⟩ s -
    dsimp only
    split_ifs
    · exact smul_mk_eq_iff.mpr ⟨β z, by simp [h.eq, mul_assoc]⟩
    · exact smul_mk_eq_iff.mpr ⟨g * α z * g⁻¹, by simp⟩
  have h1 := Flow.limitSet_mono (hsub 1) (Flow.smul_mem_limitSet_conj 1 h₁)
  have h2 := Flow.limitSet_mono (hsub g) (Flow.smul_mem_limitSet_conj g h₂)
  rw [one_smul] at h1
  rw [smul_inv_smul] at h2
  have := hS.eq_of_mem_limitSet (hw 1) (hw g) hξ h1 h2 j hj
  simp only [ite_true, map_one, one_mul] at this
  obtain ⟨y, hy⟩ := QuotientGroup.eq.mp this
  exact h.exists_eq (y := y) (by simp [hy, mul_assoc])

/-- Restriction undoes induction from the overlap, up to rational ends. -/
private lemma comap_map (h : IsOverlap f u α β) {ρ : Current (Fin m)} (hρ : ρ.IsLine)
    (hirr : ∀ᵐ p ∂(ρ.map α h.left).toMeasure, ¬p.1.IsRational)
    (hsep : ∀ {g : FreeGroup ι} {ξ : Flow ι}, ¬ξ.IsRational → ξ ∈ Flow.limitSet α.range →
      g⁻¹ • ξ ∈ Flow.limitSet α.range → ∃ z, α z = g) :
    (ρ.map α h.left).comap α h.left = ρ := by
  have he := Current.measurableEmbedding_map h.left
  have hm (g : FreeGroup ι) : Measurable fun p : Flow (Fin m) × Flow (Fin m) ↦
      g • p.map (Flow.map α h.left) (Flow.map α h.left) := he.measurable.const_smul g
  refine Current.ext_of_isClopen fun v K hK _ ↦ ?_
  have hK := hK.isOpen.measurableSet
  rw [Current.comap_apply]
  change Measure.sum _ _ = _
  rw [Measure.sum_apply _ (he.measurableSet_image.mpr hK),
    tsum_eq_single ((1 : FreeGroup ι) : FreeGroup ι ⧸ α.range) fun c hc ↦ ?_]
  · obtain ⟨⟨_, x, rfl⟩, hx⟩ := QuotientGroup.mk_out_eq_mul α.range 1
    rw [Measure.map_apply (hm _) (he.measurableSet_image.mpr hK), hx, ← ρ.map_smul x,
      Measure.map_apply (by fun_prop) hK, ρ.map_smul x]
    congr 1 with p
    have : (1 * α x) • p.map (Flow.map α h.left) (Flow.map α h.left) =
        (x • p).map (Flow.map α h.left) (Flow.map α h.left) := by
      simp [Prod.ext_iff, Flow.map_smul]
    rw [Set.mem_preimage, this, he.injective.mem_set_image]
    rfl
  · rw [Measure.map_apply (hm _) (he.measurableSet_image.mpr hK), measure_eq_zero_iff_ae_notMem]
    filter_upwards [hρ, ae_of_ae_map (hm _).aemeasurable (Measure.ae_sum_iff.mp hirr c)]
      with p hp hrat
    rintro ⟨q, -, hq⟩
    have hq : Flow.map α h.left q.1 = c.out • Flow.map α h.left p.1 := congrArg Prod.fst hq
    have hmem {η : Flow (Fin m)} (hη : η.IsEnd) : Flow.map α h.left η ∈ Flow.limitSet α.range :=
      Flow.limitSet_range h.left ▸ Set.mem_image_of_mem _ hη
    have hqe : q.1.IsEnd := (Flow.isEnd_map h.left).mp
      (hq ▸ Flow.isEnd_smul.mpr ((Flow.isEnd_map h.left).mpr hp.1))
    have h1 := hmem hqe
    rw [hq] at h1
    have h2 := hmem hp.1
    rw [← inv_smul_smul c.out (Flow.map α h.left p.1)] at h2
    obtain ⟨z, hz⟩ := hsep hrat h1 h2
    exact hc (by rw [← c.out_eq', ← hz]; exact QuotientGroup.eq.mpr ⟨z⁻¹, by simp⟩)

end IsOverlap

/-- A stationary current is induced in two ways from a current on the whole overlap. -/
private lemma IsStationary.exists_isOverlap (hS : IsSystem f t height) (hμ : IsStationary f t μ) :
    ∃ (m : ℕ) (α β : FreeGroup (Fin m) →* FreeGroup ι) (h : IsOverlap f t α β)
      (ρ : Current (Fin m)), ρ.map α h.left = μ ∧ ρ.map β h.right = μ := by
  obtain ⟨m, α, hα, hr⟩ := exists_injective_range_eq hS.inert_left.1
  have hr' (x : FreeGroup ι) : (∃ z, α z = x) ↔ ∃ y, t * f y * t⁻¹ = f x := by
    rw [← MonoidHom.mem_range, hr]
    simp [Subgroup.mem_pointwise_smul_iff_inv_smul_mem, mul_assoc, eq_inv_mul_iff_mul_eq,
      ← eq_mul_inv_iff_mul_eq]
  obtain ⟨β, hβ⟩ := exists_comp_eq ((MulAut.conj t).toMonoidHom.comp f) (f.comp α) fun x ↦
    (hr' _).mp ⟨x, rfl⟩
  replace hβ x : f (α x) = t * f (β x) * t⁻¹ := (hβ x).symm
  have h : IsOverlap f t α β := by
    refine ⟨hα, fun x y hxy ↦ hα (hS.injective ?_), hβ, fun {x y} hxy ↦ (hr' x).mpr ⟨y, hxy.symm⟩⟩
    rw [hβ, hβ, hxy]
  obtain ⟨k, i, j, hi, hj, ν, hij, h1, h2⟩ := hμ.exists_eq_map
  obtain ⟨c, rfl, rfl⟩ := h.exists_factor hS.injective hij
  have hc : Function.Injective c := .of_comp hi
  exact ⟨m, α, β, h, ν.map c hc, (Current.map_map ..).trans h1, (Current.map_map ..).trans h2⟩

/-- Conjugation by `h` preserves the current, wherever it is defined. -/
private def Preserves (f : FreeGroup ι →* G) (μ : Current ι) (h : G) : Prop :=
  ∀ ⦃k : ℕ⦄ ⦃a b : FreeGroup (Fin k) →* FreeGroup ι⦄ (ha : Function.Injective a)
    (hb : Function.Injective b), (∀ x, f (a x) = h * f (b x) * h⁻¹) → μ.comap a ha = μ.comap b hb

private lemma comap_conj (hμ : μ.IsLine) (g : FreeGroup ι) {k : ℕ}
    {b : FreeGroup (Fin k) →* FreeGroup ι} (hb : Function.Injective b) :
    μ.comap ((MulAut.conj g).toMonoidHom.comp b) ((MulAut.conj g).injective.comp hb) =
      μ.comap b hb := by
  have h : μ.comap (MulAut.conj g).toMonoidHom (MulAut.conj g).injective = μ := by
    have h1 := Current.map_conj (θ := .id _) Function.injective_id hμ g⁻¹
    rw [Current.map_id] at h1
    rw [Current.comap_mulEquiv]
    refine Eq.trans ?_ h1
    congr 1
    ext x
    simp
  exact (Current.comap_comap (MulAut.conj g).injective hb μ).symm.trans (by rw [h])

private lemma Preserves.mul (hμ : μ.IsLine) {h : G} (H : Preserves f μ h) (p q : FreeGroup ι) :
    Preserves f μ (f p * h * f q) := by
  intro k a b ha hb hab
  rw [← comap_conj hμ p⁻¹ ha, ← comap_conj hμ q hb]
  exact H _ _ fun x ↦ by simp [hab, mul_assoc]

private lemma Preserves.symm {h : G} (H : Preserves f μ h) : Preserves f μ h⁻¹ :=
  fun _ _ _ ha hb hab ↦ (H hb ha fun x ↦ by simp [hab, mul_assoc]).symm

omit [Finite ι] [DecidableEq ι] in
private lemma isWindow_right (f : FreeGroup ι →* G) (t : G) (g : FreeGroup ι) :
    IsWindow f t 0 1 fun s ↦ if s = 1 then (f g * t : G) else (1 : G) := by
  refine ⟨by simp, fun s hs ↦ ⟨1, g, ?_⟩⟩
  obtain rfl : s = 0 := by simp at hs; omega
  simp

omit [Finite ι] [DecidableEq ι] in
private lemma isWindow_left (f : FreeGroup ι →* G) (t : G) (g : FreeGroup ι) :
    IsWindow f t 1 0 fun s ↦ if s = -1 then (f g * t⁻¹ : G) else (1 : G) := by
  refine ⟨by simp, fun s hs ↦ ⟨f g * t⁻¹, 1, ?_⟩⟩
  obtain rfl : s = -1 := by simp at hs; omega
  simpa using (QuotientGroup.eq.mpr ⟨g, by simp⟩ : ((1 : G) : G ⧸ f.range) = (f g : G))

private lemma IsStationary.preserves (hS : IsSystem f t height) (hμ : IsStationary f t μ) :
    Preserves f μ t := by
  obtain ⟨m, α, β, h, ρ, h1, h2⟩ := hμ.exists_isOverlap hS
  have hρ : ρ.IsLine := (Current.isLine_map h.left ρ).mp (h1 ▸ hμ.isLine)
  have hirr := Current.ae_not_isRational hμ.isLine hμ.measure_singleton
  have hα : μ.comap α h.left = ρ := by
    have := h.comap_map hρ (by rw [h1]; exact hirr.mono fun _ h ↦ h.1)
      (h.exists_eq_of_mem_limitSet hS (by simp) (isWindow_right f t))
    rwa [h1] at this
  have hβ : μ.comap β h.right = ρ := by
    have := (h.symm hS.injective).comap_map hρ (by rw [h2]; exact hirr.mono fun _ h ↦ h.1)
      ((h.symm hS.injective).exists_eq_of_mem_limitSet hS (by simp) (isWindow_left f t))
    rwa [h2] at this
  intro k a b ha hb hab
  obtain ⟨c, rfl, rfl⟩ := h.exists_factor hS.injective hab
  have hc : Function.Injective c := .of_comp ha
  rw [← Current.comap_comap h.left hc, ← Current.comap_comap h.right hc, hα, hβ]

omit [Finite ι] [DecidableEq ι] in
private lemma exists_eq_mul {h h' : G} (e : (h : G ⧸ f.range) = h') : ∃ q, h' = h * f q := by
  obtain ⟨q, hq⟩ := QuotientGroup.eq.mp e
  exact ⟨q, by simp [hq]⟩

private lemma Preserves.congr (hμ : μ.IsLine) {h h' : G} (H : Preserves f μ h)
    (e : (h : G ⧸ f.range) = h') : Preserves f μ h' := by
  obtain ⟨q, rfl⟩ := exists_eq_mul e
  simpa using H.mul hμ 1 q

/-- The equality of restricted currents in `stat:transfers`, for the edge `s` of the window `E`. -/
private def PreservesEdge (μ : Current ι) (l r : ℕ) (E : ℤ → G ⧸ f.range) (s : ℤ) : Prop :=
  ∀ ⦃h : G⦄, E s = h → ∀ ⦃k : ℕ⦄ ⦃a b : FreeGroup (Fin k) →* FreeGroup ι⦄
    (ha : Function.Injective a) (hb : Function.Injective b),
    (∀ x, f (a x) = h * f (b x) * h⁻¹) → a.range ≤ windowStab l r E → μ.comap a ha = μ.comap b hb

private lemma PreservesEdge.step (hf : Function.Injective f) (hμ : μ.IsLine) {l r : ℕ}
    {E : ℤ → G ⧸ f.range} {s s' : ℤ} (H : PreservesEdge μ l r E s) (hs : s ∈ Set.Icc (-l : ℤ) r)
    {h₀ v : G} (h₀s : E s = h₀) (hv : Preserves f μ v) (hs' : E s' = (h₀ * v : G)) :
    PreservesEdge μ l r E s' := by
  intro h hEs k a b ha hb hab hr
  obtain ⟨c, hc⟩ := exists_comp_eq ((MulAut.conj h₀).toMonoidHom.comp f) (f.comp a) fun x ↦
    smul_mk_eq_iff.mp (h₀s ▸ hr ⟨x, rfl⟩ s hs)
  replace hc x : f (a x) = h₀ * f (c x) * h₀⁻¹ := (hc x).symm
  have hc' : Function.Injective c := fun x y hxy ↦ ha (hf (by rw [hc, hc, hxy]))
  obtain ⟨q, rfl⟩ := exists_eq_mul (hs'.symm.trans hEs)
  rw [H h₀s ha hc' hc hr]
  refine (by simpa using hv.mul hμ 1 q : Preserves f μ (v * f q)) hc' hb fun x ↦ ?_
  have := (hc x).symm.trans (hab x)
  rw [mul_inv_eq_iff_eq_mul, ← eq_inv_mul_iff_mul_eq] at this
  rw [this]
  group

/-- Part of `stat:transfers`. Transfer along a window preserves a stationary current. -/
theorem IsStationary.comap_eq (hS : IsSystem f t height) (hμ : IsStationary f t μ) {l r : ℕ}
    {E : ℤ → G ⧸ f.range} (hE : IsWindow f t l r E) {s : ℤ} (hs : s ∈ Set.Icc (-l : ℤ) r) {h : G}
    (hEs : E s = h) {k : ℕ} {a b : FreeGroup (Fin k) →* FreeGroup ι} (ha : Function.Injective a)
    (hb : Function.Injective b) (hab : ∀ x, f (a x) = h * f (b x) * h⁻¹)
    (hrange : a.range ≤ windowStab l r E) : μ.comap a ha = μ.comap b hb := by
  have hf := hS.injective
  have hl := hμ.isLine
  have ht := hμ.preserves hS
  have zero : PreservesEdge μ l r E 0 := by
    intro h hE0 k a b ha hb hab _
    have h1 : Preserves f μ 1 := fun k a b ha hb hab ↦ by
      obtain rfl : a = b := MonoidHom.ext fun x ↦ hf (by simpa using hab x)
      rfl
    exact h1.congr hl (hE.zero.symm.trans hE0) ha hb hab
  have up (n : ℕ) (hn : (n : ℤ) ≤ r) : PreservesEdge μ l r E n := by
    induction n with
    | zero => exact zero
    | succ n ih =>
      push_cast at hn ⊢
      obtain ⟨h, p, h1, h2⟩ := hE.step n (by simp only [Set.mem_Ico]; omega)
      refine (ih (by omega)).step hf hl (by simp only [Set.mem_Icc]; omega) h1
        (v := f p * t) (by simpa using ht.mul hl p 1) (by rw [h2, mul_assoc])
  have down (n : ℕ) (hn : (n : ℤ) ≤ l) : PreservesEdge μ l r E (-n) := by
    induction n with
    | zero => simpa using zero
    | succ n ih =>
      push_cast at hn ⊢
      obtain ⟨h, p, h1, h2⟩ := hE.step (-(n + 1)) (by simp only [Set.mem_Ico]; omega)
      rw [show -(n + 1 : ℤ) + 1 = -n by ring] at h2
      exact (ih (by omega)).step hf hl (by simp only [Set.mem_Icc]; omega) h2
        (v := t⁻¹ * f p⁻¹) (by simpa using ht.symm.mul hl 1 p⁻¹)
        (by rw [h1]; congr 1; simp [mul_assoc])
  simp only [Set.mem_Icc] at hs
  obtain ⟨n, rfl | rfl⟩ := s.eq_nat_or_neg
  · exact up n hs.2 hEs ha hb hab hrange
  · exact down n (by omega) hEs ha hb hab hrange

/-! ### Trajectories of almost every line -/

namespace IsOverlap

variable {u : G} {m : ℕ} {α β : FreeGroup (Fin m) →* FreeGroup ι}

/-- What holds for almost every line holds for almost every transferred line. -/
private lemma ae_transfer (hf : Function.Injective f) (h : IsOverlap f u α β)
    (hμ : Preserves f μ u) {Q : Set (Flow ι × Flow ι)} (hQ : ∀ᵐ p ∂μ.toMeasure, p ∈ Q) :
    ∀ᵐ p ∂μ.toMeasure, ∀ p' : Flow ι × Flow ι, Transfer f u p.1 p'.1 → Transfer f u p.2 p'.2 →
      p' ∈ Q := by
  have h0 : μ.toMeasure (Prod.map (Flow.map α h.left) (Flow.map α h.left) ''
      (Prod.map (Flow.map β h.right) (Flow.map β h.right) ⁻¹' Qᶜ)) = 0 := by
    rw [← Current.comap_apply, hμ h.left h.right h.eq, Current.comap_apply]
    exact measure_mono_null (Set.image_preimage_subset _ _) hQ
  refine measure_mono_null (fun p hp ↦ ?_) h0
  simp only [Set.mem_compl_iff, Set.mem_ofPred_eq, not_forall] at hp
  obtain ⟨p', h₁, h₂, hp⟩ := hp
  obtain ⟨η₁, h1, h1'⟩ := h.exists_map_eq hf h₁
  obtain ⟨η₂, h2, h2'⟩ := h.exists_map_eq hf h₂
  refine ⟨(η₁, η₂), ?_, Prod.ext h1 h2⟩
  rwa [Set.mem_preimage, Prod.map_apply, h1', h2']

private lemma ae_exists_transfer (h : IsOverlap f u α β) {ρ : Current (Fin m)} (hρ : ρ.IsLine) :
    ∀ᵐ p ∂(ρ.map α h.left).toMeasure, ∃ (g : FreeGroup ι) (p' : Flow ι × Flow ι),
      Transfer f (f g * u) p.1 p'.1 ∧ Transfer f (f g * u) p.2 p'.2 := by
  refine Measure.ae_sum_iff.mpr fun c ↦ ?_
  have he := (Homeomorph.smul (α := Flow ι × Flow ι) c.out).measurableEmbedding.comp
    (Current.measurableEmbedding_map h.left)
  refine he.ae_map_iff.mpr (hρ.mono fun q hq ↦
    ⟨c.out, q.map (Flow.map β h.right) (Flow.map β h.right), ?_⟩)
  have key {η : Flow (Fin m)} (hη : η.IsEnd) : Transfer f (f c.out * u)
      (c.out • Flow.map α h.left η) (Flow.map β h.right η) := by
    have := Transfer.apply f c.out
      (Flow.isEnd_smul (g := c.out).mpr ((Flow.isEnd_map h.left).mpr hη))
    rw [inv_smul_smul] at this
    exact this.trans (h.transfer hη)
  exact ⟨key hq.1, key hq.2.1⟩

end IsOverlap

/-- The set `U` of the paper: a set of full measure that is invariant under translation and
transfer. -/
private lemma IsStationary.exists_invariant (hS : IsSystem f t height) (hμ : IsStationary f t μ) :
    ∃ U : Set (Flow ι × Flow ι), (∀ᵐ p ∂μ.toMeasure, p ∈ U) ∧ U ⊆ supportLines μ ∧
      (∀ p ∈ U, ¬p.1.IsRational) ∧ (∀ g : FreeGroup ι, ∀ p ∈ U, g • p ∈ U) ∧
      ∀ u ∈ ({t, t⁻¹} : Set G), ∀ p ∈ U, ∃ (g : FreeGroup ι) (p' : Flow ι × Flow ι), p' ∈ U ∧
        Transfer f (f g * u) p.1 p'.1 ∧ Transfer f (f g * u) p.2 p'.2 := by
  obtain ⟨m, α, β, h, ρ, h1, h2⟩ := hμ.exists_isOverlap hS
  have hρ : ρ.IsLine := (Current.isLine_map h.left ρ).mp (h1 ▸ hμ.isLine)
  have ht := hμ.preserves hS
  have h' := h.symm hS.injective
  let S (n : ℕ) : Set (Flow ι × Flow ι) := n.rec
    {p | p ∈ supportLines μ ∧ ¬p.1.IsRational ∧ ∀ u ∈ ({t, t⁻¹} : Set G),
      ∃ (g : FreeGroup ι) (p' : Flow ι × Flow ι),
        Transfer f (f g * u) p.1 p'.1 ∧ Transfer f (f g * u) p.2 p'.2}
    fun _ S ↦ {p | (∀ g : FreeGroup ι, g • p ∈ S) ∧ ∀ u ∈ ({t, t⁻¹} : Set G),
      ∀ p' : Flow ι × Flow ι, Transfer f u p.1 p'.1 → Transfer f u p.2 p'.2 → p' ∈ S}
  have hae (n : ℕ) : ∀ᵐ p ∂μ.toMeasure, p ∈ S n := by
    induction n with
    | zero =>
      have h3 := h.ae_exists_transfer hρ
      have h4 := h'.ae_exists_transfer hρ
      rw [h1] at h3
      rw [h2] at h4
      filter_upwards [ae_mem_supportLines μ,
        Current.ae_not_isRational hμ.isLine hμ.measure_singleton, h3, h4] with p hp hp' h3 h4
      refine ⟨hp, hp'.1, ?_⟩
      rintro u (rfl | rfl)
      exacts [h3, h4]
    | succ n ih =>
      have hsmul (g : FreeGroup ι) : ∀ᵐ p ∂μ.toMeasure, g • p ∈ S n := by
        rw [← μ.map_smul g] at ih
        exact ae_of_ae_map (by fun_prop) ih
      filter_upwards [ae_all_iff.mpr hsmul, h.ae_transfer hS.injective ht ih,
        h'.ae_transfer hS.injective ht.symm ih] with p h3 h4 h5
      refine ⟨h3, ?_⟩
      rintro u (rfl | rfl)
      exacts [h4, h5]
  refine ⟨⋂ n, S n, ?_, fun p hp ↦ (Set.mem_iInter.mp hp 0).1, fun p hp ↦
    (Set.mem_iInter.mp hp 0).2.1, fun g p hp ↦ Set.mem_iInter.mpr fun n ↦
    (Set.mem_iInter.mp hp (n + 1)).1 g, fun u hu p hp ↦ ?_⟩
  · simpa only [Set.mem_iInter] using ae_all_iff.mpr hae
  · obtain ⟨g, p', h3, h4⟩ := (Set.mem_iInter.mp hp 0).2.2 u hu
    refine ⟨g, p', Set.mem_iInter.mpr fun n ↦ ?_, h3, h4⟩
    have key {ξ ξ' : Flow ι} (hT : Transfer f (f g * u) ξ ξ') : Transfer f u (g⁻¹ • ξ) ξ' := by
      simpa using (Transfer.apply f g hT.isEnd.1).symm.trans hT
    exact ((Set.mem_iInter.mp hp (n + 2)).1 g⁻¹).2 u hu p' (key h3) (key h4)

/-- One half of a trajectory. -/
private lemma exists_seq {U : Set (Flow ι × Flow ι)} {u : G}
    (hU : ∀ p ∈ U, ∃ (g : FreeGroup ι) (p' : Flow ι × Flow ι), p' ∈ U ∧
      Transfer f (f g * u) p.1 p'.1 ∧ Transfer f (f g * u) p.2 p'.2)
    {p : Flow ι × Flow ι} (hp : p ∈ U) (h₁ : p.1.IsEnd) (h₂ : p.2.IsEnd) :
    ∃ h : ℕ → G, h 0 = 1 ∧ (∀ n, ∃ g, h (n + 1) = h n * (f g * u)) ∧
      ∀ n, ∃ p' ∈ U, Transfer f (h n) p.1 p'.1 ∧ Transfer f (h n) p.2 p'.2 := by
  choose! g next hU using hU
  let x (n : ℕ) : G × (Flow ι × Flow ι) :=
    n.rec (1, p) fun _ y ↦ (y.1 * (f (g y.2) * u), next y.2)
  refine ⟨fun n ↦ (x n).1, rfl, fun n ↦ ⟨g (x n).2, rfl⟩, fun n ↦ ⟨(x n).2, ?_⟩⟩
  induction n with
  | zero =>
    have key {ξ : Flow ι} (hξ : ξ.IsEnd) : Transfer f (1 : G) ξ ξ := by
      simpa using Transfer.apply f 1 hξ
    exact ⟨hp, key h₁, key h₂⟩
  | succ n ih =>
    obtain ⟨h1, h2, h3⟩ := hU _ ih.1
    exact ⟨h1, ih.2.1.trans h2, ih.2.2.trans h3⟩

/-- If an end can be transferred to every edge of a window, then it lies in the limit set of the
stabilizer. -/
private lemma mem_limitSet_windowStab {l r : ℕ} {E : ℤ → G ⧸ f.range} {ξ : Flow ι} (hξ : ξ.IsEnd)
    (h : ∀ s ∈ Set.Icc (-l : ℤ) r, ∃ (h : G) (ξ' : Flow ι), E s = h ∧ Transfer f h ξ ξ') :
    ξ ∈ Flow.limitSet (windowStab l r E) := by
  have key (S : Finset ℤ) (hS : ∀ s ∈ S, ∃ (h : G) (ξ' : Flow ι), E s = h ∧ Transfer f h ξ ξ') :
      ∃ K : Subgroup (FreeGroup ι), K.FG ∧ ξ ∈ Flow.limitSet K ∧
        ∀ x ∈ K, ∀ s ∈ S, f x • E s = E s := by
    induction S using Finset.induction_on with
    | empty =>
      refine ⟨⊤, (Group.fg_iff_subgroup_fg _).mp inferInstance, ⟨hξ, ?_⟩, by simp⟩
      rw [Subgroup.coe_top, Set.image_univ]
      exact Flow.denseRange_ofVertex ξ
    | insert s S _ ih =>
      obtain ⟨K, hK, hξK, hKS⟩ := ih fun s hs ↦ hS s (Finset.mem_insert_of_mem hs)
      obtain ⟨g, ξ', hs, k, a, b, ha, hb, hab, η, hη, rfl, -⟩ := hS s (Finset.mem_insert_self s S)
      have hfg : a.range.FG := inferInstanceAs (IsMulFG _)
      refine ⟨K ⊓ a.range, hK.inf_of_isFreeGroup hfg, ?_, ?_⟩
      · rw [Flow.limitSet_inf hK hfg, Flow.limitSet_range ha]
        exact ⟨hξK, _, hη, rfl⟩
      · rintro x ⟨hx, z, rfl⟩ s' hs'
        obtain rfl | hs' := Finset.mem_insert.mp hs'
        · rw [hs]
          exact smul_mk_eq_iff.mpr ⟨b z, (hab z).symm⟩
        · exact hKS _ hx s' hs'
  obtain ⟨K, -, hξK, hK⟩ := key (Finset.Icc (-l : ℤ) r) (by simpa using h)
  exact Flow.limitSet_mono (fun x hx s hs ↦ hK x hx s (by simpa using hs)) hξK

/-- Part of `stat:windows` -/
private lemma IsStationary.ae_exists_isTrajectoryOf (hS : IsSystem f t height)
    (hμ : IsStationary f t μ) :
    ∀ᵐ p ∂μ.toMeasure, ∃ E : ℤ → G ⧸ f.range, IsTrajectoryOf t μ E p := by
  obtain ⟨U, hU, hUs, hirr, hsmul, hnext⟩ := hμ.exists_invariant hS
  filter_upwards [hU] with p hp
  obtain ⟨h₁, h₂, -⟩ := isLine_of_mem_supportLines hμ.isLine (hUs hp)
  obtain ⟨a, ha0, ha, haT⟩ := exists_seq (hnext t (by simp)) hp h₁ h₂
  obtain ⟨b, hb0, hb, hbT⟩ := exists_seq (hnext t⁻¹ (by simp)) hp h₁ h₂
  let E (s : ℤ) : G ⧸ f.range := if 0 ≤ s then a s.toNat else b (-s).toNat
  have hEa (n : ℕ) : E n = a n := by simp [E]
  have hEb (n : ℕ) : E (-n) = b n := by
    rcases n with _ | n
    · simp [E, ha0, hb0]
    · have : ¬(0 : ℤ) ≤ -(n + 1 : ℕ) := by omega
      simp only [E, this, ite_false, neg_neg, Int.toNat_natCast]
  have hT (s : ℤ) : ∃ (h : G) (p' : Flow ι × Flow ι), E s = h ∧ p' ∈ U ∧
      Transfer f h p.1 p'.1 ∧ Transfer f h p.2 p'.2 := by
    obtain ⟨n, rfl | rfl⟩ := s.eq_nat_or_neg
    · obtain ⟨p', h⟩ := haT n
      exact ⟨a n, p', hEa n, h⟩
    · obtain ⟨p', h⟩ := hbT n
      exact ⟨b n, p', hEb n, h⟩
  have hlim (n : ℕ) : p.1 ∈ Flow.limitSet (windowStab n n E) ∧
      p.2 ∈ Flow.limitSet (windowStab n n E) := by
    refine ⟨mem_limitSet_windowStab h₁ fun s _ ↦ ?_, mem_limitSet_windowStab h₂ fun s _ ↦ ?_⟩ <;>
      obtain ⟨h, p', h1, -, h2, h3⟩ := hT s
    exacts [⟨h, _, h1, h2⟩, ⟨h, _, h1, h3⟩]
  have hright (n : ℕ) : ∃ (h : G) (q : FreeGroup ι), E n = h ∧ E (n + 1) = (h * f q * t : G) := by
    obtain ⟨g, hg⟩ := ha n
    exact ⟨a n, g, hEa n, by rw [mul_assoc, ← hg]; exact_mod_cast hEa (n + 1)⟩
  refine ⟨E, fun n ↦ ⟨by simpa [ha0] using hEa 0, fun s _ ↦ ?_⟩, hlim, fun n hc ↦
    hirr p hp (Flow.isRational_of_mem_limitSet (hlim n).1), fun {s h p'} hs h₁ h₂ ↦ ?_⟩
  · obtain ⟨n, rfl | rfl⟩ := s.eq_nat_or_neg
    · exact hright n
    rcases n with _ | n
    · simpa using hright 0
    obtain ⟨g, hg⟩ := hb n
    refine ⟨b (n + 1), 1, hEb _, ?_⟩
    rw [show (-(n + 1 : ℕ) + 1 : ℤ) = -n by push_cast; ring, hEb, hg]
    exact QuotientGroup.eq.mpr ⟨g, by simp [mul_assoc]⟩
  · obtain ⟨h₀, p₀, hE, hp₀, h1, h2⟩ := hT s
    obtain ⟨q, rfl⟩ := exists_eq_mul (hE.symm.trans hs)
    have : p' = q⁻¹ • p₀ := Prod.ext
      (h₁.unique hS.injective (h1.trans (Transfer.apply f q h1.isEnd.2)))
      (h₂.unique hS.injective (h2.trans (Transfer.apply f q h2.isEnd.2)))
    exact this ▸ hUs (hsmul _ _ hp₀)

/-! ### Trajectories of all support lines -/

omit [Finite ι] [DecidableEq ι] in
private lemma IsWindow.congr {l r : ℕ} {E E' : ℤ → G ⧸ f.range}
    (hE : IsWindow f t l r E) (h : ∀ s ∈ Set.Icc (-l : ℤ) r, E s = E' s) : IsWindow f t l r E' := by
  refine ⟨h 0 (by simp) ▸ hE.zero, fun s hs ↦ ?_⟩
  simp only [Set.mem_Ico, Set.mem_Icc] at h hs
  rw [← h s (by omega), ← h (s + 1) (by omega)]
  exact hE.step s hs

omit [Finite ι] [DecidableEq ι] in
private lemma windowStab_congr {l r : ℕ} {E E' : ℤ → G ⧸ f.range}
    (h : ∀ s ∈ Set.Icc (-l : ℤ) r, E s = E' s) : windowStab l r E = windowStab l r E' :=
  Subgroup.ext fun x ↦ forall₂_congr fun s hs ↦ by rw [h s hs]

omit [Finite ι] [DecidableEq ι] in
/-- A support line is a limit of lines from any set of full measure. -/
private lemma mem_closure_of_ae {p} (hp : p ∈ supportLines μ) {A : Set (Flow ι × Flow ι)}
    (hA : ∀ᵐ p ∂μ.toMeasure, p ∈ A) : p ∈ closure A := by
  refine mem_closure_iff_nhds.mpr fun V hV ↦ ?_
  by_contra hne
  refine ((Measure.mem_support_iff_forall p).mp hp.1 V hV).ne'
    (measure_mono_null (fun q hq ↦ ?_) hA)
  exact fun hqA ↦ hne ⟨q, hq, hqA⟩


/-- Every line in the support has a trajectory. For almost every line this is part of
`stat:windows`, and the other lines are limits of these. -/
theorem IsStationary.exists_isTrajectoryOf (hS : IsSystem f t height) (hμ : IsStationary f t μ)
    {p : Flow ι × Flow ι} (hp : p ∈ supportLines μ) :
    ∃ E : ℤ → G ⧸ f.range, IsTrajectoryOf t μ E p := by
  obtain ⟨-, -, hne⟩ := isLine_of_mem_supportLines hμ.isLine hp
  obtain ⟨u, huA, hu⟩ := mem_closure_iff_ultrafilter.mp
    (mem_closure_of_ae (A := {q | ∃ E : ℤ → G ⧸ f.range, IsTrajectoryOf t μ E q}) hp
      (hμ.ae_exists_isTrajectoryOf hS))
  obtain ⟨-, v, hv⟩ := hp
  choose! E hE using fun q (hq : q ∈ {q | ∃ E : ℤ → G ⧸ f.range, IsTrajectoryOf t μ E q}) ↦ hq
  replace huA : ∀ᶠ q in u, IsTrajectoryOf t μ (E q) q := mem_of_superset huA hE
  -- each window of the approximating lines is constant along the ultrafilter
  have hwin (n : ℕ) : ∃ E₀ : ℤ → G ⧸ f.range, ∀ᶠ q in u, ∀ s ∈ Set.Icc (-n : ℤ) n,
      E q s = E₀ s := by
    obtain ⟨T, hT⟩ := hS.exists_finset_window n n v
    have : ∀ᶠ q in u, ∃ E' ∈ (T : Set (ℤ → G ⧸ f.range)), ∀ s ∈ Set.Icc (-n : ℤ) n,
        E q s = E' s := by
      filter_upwards [huA, hu ((Flow.isClopen_through v).isOpen.mem_nhds hv)] with q hq hqv
      exact hT _ (hq.isPath n) (hq.not_isCyclic n)
        ⟨_, (hq.mem_limitSet n).1, _, (hq.mem_limitSet n).2, hqv⟩
    obtain ⟨E', -, h⟩ := (Ultrafilter.eventually_exists_mem_iff T.finite_toSet).mp this
    exact ⟨E', h⟩
  choose E₀ hE₀ using hwin
  let L (s : ℤ) : G ⧸ f.range := E₀ s.natAbs s
  have hL (n : ℕ) : ∀ᶠ q in u, IsTrajectoryOf t μ (E q) q ∧ ∀ s ∈ Set.Icc (-n : ℤ) n,
      E q s = L s := by
    refine huA.and ((Set.finite_Icc _ _).eventually_all.mpr fun s _ ↦
      (hE₀ s.natAbs).mono fun q hq ↦ hq s ?_)
    simp only [Set.mem_Icc]
    omega
  have hpath : IsPath f t L := fun n ↦ by
    obtain ⟨q, hq, h⟩ := (hL n).exists
    exact (hq.isPath n).congr h
  have hmem (n : ℕ) : ∀ᶠ q : Flow ι × Flow ι in u, q.1 ∈ Flow.limitSet (windowStab n n L) ∧
      q.2 ∈ Flow.limitSet (windowStab n n L) :=
    (hL n).mono fun q ⟨hq, h⟩ ↦ windowStab_congr h ▸ hq.mem_limitSet n
  have h1 : Tendsto (fun q : Flow ι × Flow ι ↦ q.1) u (𝓝 p.1) :=
    (continuous_fst.tendsto p).mono_left hu
  have h2 : Tendsto (fun q : Flow ι × Flow ι ↦ q.2) u (𝓝 p.2) :=
    (continuous_snd.tendsto p).mono_left hu
  have hlim (n : ℕ) : p.1 ∈ Flow.limitSet (windowStab n n L) ∧
      p.2 ∈ Flow.limitSet (windowStab n n L) :=
    ⟨(Flow.isClosed_limitSet _).mem_of_tendsto h1 ((hmem n).mono fun _ h ↦ h.1),
      (Flow.isClosed_limitSet _).mem_of_tendsto h2 ((hmem n).mono fun _ h ↦ h.2)⟩
  refine ⟨L, hpath, hlim, fun n ↦ ?_, fun {s h p'} hs h₁ h₂ ↦ ?_⟩
  · obtain ⟨q, hq, h⟩ := (hL n).exists
    exact windowStab_congr h ▸ hq.not_isCyclic n
  -- the transfer to the edge `s` is continuous on the limit set of a window that contains `s`
  have hsn : s ∈ Set.Icc (-s.natAbs : ℤ) s.natAbs := by
    simp only [Set.mem_Icc]
    omega
  have hx : ∀ᶠ q : Flow ι × Flow ι in u, ∃ q' : Flow ι × Flow ι, q' ∈ supportLines μ ∧
      Transfer f h q.1 q'.1 ∧ Transfer f h q.2 q'.2 := by
    filter_upwards [hL s.natAbs, hmem s.natAbs] with q ⟨hq, h⟩ hqm
    obtain ⟨ξ, hξ⟩ := hS.exists_transfer (hpath _) hsn hs hqm.1
    obtain ⟨ζ, hζ⟩ := hS.exists_transfer (hpath _) hsn hs hqm.2
    exact ⟨(ξ, ζ), hq.transfer_mem ((h s hsn).trans hs) hξ hζ, hξ, hζ⟩
  have : Nonempty (Flow ι × Flow ι) := ⟨p⟩
  obtain ⟨x, hx⟩ := hx.choice
  have hK := hS.fg_windowStab (hpath s.natAbs)
  have hKh : ∀ y ∈ windowStab s.natAbs s.natAbs L, ∃ z, f y = h * f z * h⁻¹ := fun y hy ↦ by
    obtain ⟨z, hz⟩ := smul_mk_eq_iff.mp (hs ▸ hy s hsn)
    exact ⟨z, hz.symm⟩
  have h1' := Transfer.tendsto hS.injective hK hKh
    (((hmem _).and hx).mono fun q h ↦ ⟨h.1.1, h.2.2.1⟩) h1 (hlim _).1 h₁
  have h2' := Transfer.tendsto hS.injective hK hKh
    (((hmem _).and hx).mono fun q h ↦ ⟨h.1.2, h.2.2.2⟩) h2 (hlim _).2 h₂
  obtain ⟨w, hw⟩ : ∃ w, p'.1 w ≠ p'.2 w := by
    by_contra! hc
    have hc : p'.1 = p'.2 := Flow.ext' hc
    exact hne (h₁.symm.unique hS.injective (hc ▸ h₂.symm))
  exact mem_supportLines_of_tendsto (hx.mono fun _ h ↦ h.1) (h1'.prodMk_nhds h2')
    (v := w) (.inr hw)

/-- The rest of a trajectory is a trajectory of the transferred line. -/
theorem IsTrajectoryOf.shiftPath (hS : IsSystem f t height) {E : ℤ → G ⧸ f.range}
    {p p' : Flow ι × Flow ι} (hE : IsTrajectoryOf t μ E p) {s : ℤ} {h : G} (hs : E s = h)
    (h₁ : Transfer f h p.1 p'.1) (h₂ : Transfer f h p.2 p'.2) :
    IsTrajectoryOf t μ (shiftPath h s E) p' := by
  have hsub (n : ℕ) {j : ℤ} (hj : j ∈ Set.Icc (-n : ℤ) n) :
      s + j ∈ Set.Icc (-(n + s.natAbs : ℕ) : ℤ) (n + s.natAbs : ℕ) := by
    simp only [Set.mem_Icc] at hj ⊢
    omega
  have hlim {ξ ξ' : Flow ι} (hξ : ∀ n, ξ ∈ Flow.limitSet (windowStab n n E))
      (hT : Transfer f h ξ ξ') (n : ℕ) :
      ξ' ∈ Flow.limitSet (windowStab n n (Gersten.shiftPath h s E)) := by
    refine mem_limitSet_windowStab hT.isEnd.2 fun j hj ↦ ?_
    obtain ⟨g, hg⟩ := QuotientGroup.mk_surjective (E (s + j))
    obtain ⟨ζ, hζ⟩ := hS.exists_transfer (hE.isPath _) (hsub n hj) hg.symm (hξ _)
    exact ⟨h⁻¹ * g, ζ, by rw [Gersten.shiftPath, ← hg]; rfl, hT.symm.trans hζ⟩
  refine ⟨hE.isPath.shiftPath hs, fun n ↦ ⟨hlim (fun n ↦ (hE.mem_limitSet n).1) h₁ n,
    hlim (fun n ↦ (hE.mem_limitSet n).2) h₂ n⟩, fun n hc ↦ ?_, fun {j g p''} hj h₁' h₂' ↦ ?_⟩
  · refine hE.not_isCyclic (n + s.natAbs) ?_
    have hle : (windowStab (n + s.natAbs) (n + s.natAbs) E).map f ≤
        MulAut.conj h • (windowStab n n (Gersten.shiftPath h s E)).map f := by
      rintro _ ⟨x, hx, rfl⟩
      obtain ⟨y, hy⟩ := smul_mk_eq_iff.mp (hs ▸ hx s (by simpa using hsub n (j := 0) (by simp)))
      refine Subgroup.mem_smul_pointwise_iff_exists _ _ _ |>.mpr ⟨f y, ⟨y, fun j hj ↦ ?_, rfl⟩, hy⟩
      have h1 := hx _ (hsub n hj)
      rw [← hy, mul_smul, mul_smul, ← eq_inv_smul_iff] at h1
      exact h1
    have hc' : IsCyclic ((windowStab n n (Gersten.shiftPath h s E)).map f) :=
      (Subgroup.equivMapOfInjective _ f hS.injective).isCyclic.mp hc
    have := (Subgroup.equivSMul (MulAut.conj h) _).isCyclic.mp hc'
    exact (Subgroup.equivMapOfInjective _ f hS.injective).isCyclic.mpr (Subgroup.isCyclic_of_le hle)
  · refine hE.transfer_mem (s := s + j) (h := h * g) ?_ (h₁.trans h₁') (h₂.trans h₂')
    rw [Gersten.shiftPath, inv_smul_eq_iff] at hj
    exact hj

/-- If one end of a support line lies in the limit set of `K`, then moving along the line towards
this end produces a support line with both ends in the limit set. -/
theorem exists_mem_supportLines_of_mem_limitSet (hμ : μ.IsLine) {K : Subgroup (FreeGroup ι)}
    (hK : K.FG) {p : Flow ι × Flow ι} (hp : p ∈ supportLines μ) (h : p.2 ∈ Flow.limitSet K) :
    ∃ p' ∈ supportLines μ, p'.1 ∈ Flow.limitSet K ∧ p'.2 ∈ Flow.limitSet K := by
  obtain ⟨h₁, h₂, hne⟩ := isLine_of_mem_supportLines hμ hp
  -- elements `e k` of `K` close to the ray towards `p.2`
  obtain ⟨D, hD⟩ := Flow.exists_len_le_of_mem_hull hK
  let r (k : ℕ) : FreeGroup ι := Flow.ray p.2 1 k
  have he (k : ℕ) : ∃ e ∈ K, len (r k) e ≤ D :=
    hD _ (.inr ⟨1, K.one_mem, rfl⟩) _ (.inl h) _ (Flow.ray_mem_hull _ _ k)
  choose e heK he using he
  -- vertices at bounded distance from `r k` converge to `p.2`
  have hnear {C : ℕ} {x : ℕ → FreeGroup ι} (hx : ∀ k, len (r k) (x k) ≤ C) :
      Tendsto (fun k ↦ Flow.ofVertex (x k)) atTop (𝓝 p.2) := by
    refine Flow.tendsto_iff.mpr fun b ↦ ?_
    have := (finite_setOf_len_le b C).preimage (h₂.ray_injective 1).injOn
    filter_upwards [Flow.eventually_dir_ray p.2 1 b,
      Nat.cofinite_eq_atTop ▸ this.eventually_cofinite_notMem] with k h1 h2
    rw [Flow.ofVertex_apply, ← h1]
    exact (dir_eq_of_len_lt ((hx k).trans_lt (not_le.mp h2))).symm
  -- so they do not lie on the ray towards `p.1`
  have hfar {C : ℕ} {x : ℕ → FreeGroup ι} (hx : ∀ k, len (r k) (x k) ≤ C) :
      ∀ᶠ k in atTop, p.1 (x k) = dir (x k) 1 := by
    by_contra hc
    have hc : ∃ᶠ k in atTop, x k ∈ Flow.hull (.ofVertex 1) p.1 :=
      (not_eventually.mp hc).mono fun k hk ↦ .inr (Ne.symm hk)
    refine hne (Flow.ext' fun b ↦ ?_)
    have hlt : ∀ᶠ k in atTop, len 1 b < len 1 (x k) := by
      refine (((finite_setOf_len_le 1 (len 1 b)).eventually_all (l := atTop)
        (p := fun c k ↦ dir c (x k) = p.2 c)).mpr
        fun c _ ↦ Flow.tendsto_iff.mp (hnear hx) c).mono fun k hk ↦ not_le.mp fun hle ↦ ?_
      exact h₂ (x k) ((hk _ hle).symm.trans (dir_self _))
    obtain ⟨k, h1, h2, h3⟩ := (hc.and_eventually
      (hlt.and (Flow.tendsto_iff.mp (hnear hx) b))).exists
    rw [← h3, Flow.ofVertex_apply, ← Flow.dir_ray h2, Flow.ray_len_of_mem_hull h1]
  -- the vertices `r k` lie on the line, and `(e k)⁻¹` moves them to finitely many vertices
  obtain ⟨-, v, hv⟩ := id hp
  have hr : ∀ᶠ k in atTop, r k ∈ Flow.hull p.1 p.2 := by
    filter_upwards [hfar (x := r) (C := 0) (by simp)] with k hk
    refine .inr fun heq ↦ ?_
    exact (Flow.ray_mem_hull p.2 1 k).elim (fun h ↦ h₁ (r k) (hk.trans h)) fun h ↦
      h (hk.symm.trans heq)
  let u : Ultrafilter ℕ := hyperfilter ℕ
  have hu : (u : Filter ℕ) ≤ atTop := Nat.hyperfilter_le_atTop
  obtain ⟨p', -, hp'⟩ := isCompact_univ.ultrafilter_le_nhds
    (u.map fun k ↦ (e k)⁻¹ • p) (by simp)
  have hp' : Tendsto (fun k ↦ (e k)⁻¹ • p) u (𝓝 p') := hp'
  obtain ⟨w, -, hw⟩ := (Ultrafilter.eventually_exists_mem_iff (finite_setOf_len_le 1 D)).mp
    (.of_forall fun k ↦ ⟨(e k)⁻¹ * r k, by
      rw [Set.mem_ofPred_eq, ← len_mul_left (e k), mul_one, mul_inv_cancel_left, len_comm]
      exact he k, rfl⟩ : ∀ᶠ k in u, ∃ w ∈ {w | len 1 w ≤ D}, (e k)⁻¹ * r k = w)
  have hthrough : p' ∈ Flow.through w := by
    refine (Flow.isClopen_through w).1.mem_of_tendsto hp' ?_
    filter_upwards [hw, hr.filter_mono hu] with k hk hk'
    exact Flow.mem_hull_smul.mpr (by simpa [← hk] using hk')
  have hsupp : p' ∈ supportLines μ :=
    mem_supportLines_of_tendsto (.of_forall fun k ↦ smul_mem_supportLines _ hp) hp' hthrough
  refine ⟨p', hsupp, ⟨(isLine_of_mem_supportLines hμ hsupp).1, ?_⟩, ?_⟩
  · refine mem_closure_of_tendsto (f := fun k ↦ Flow.ofVertex (e k)⁻¹) (b := (u : Filter ℕ))
      (Flow.tendsto_iff.mpr fun b ↦ ?_) (.of_forall fun k ↦ ⟨_, K.inv_mem (heK k), rfl⟩)
    have h1 := Flow.tendsto_iff.mp ((continuous_fst.tendsto p').comp hp') b
    have h2 := hfar (x := fun k ↦ e k * b) (C := D + len 1 b) fun k ↦ by
      refine (len_triangle _ (e k) _).trans (add_le_add (he k) ?_)
      rw [← len_mul_left (e k) 1, mul_one]
    filter_upwards [h1, h2.filter_mono hu] with k h1 h2
    rw [← h1, Flow.ofVertex_apply, ← dir_mul_left (e k), mul_inv_cancel, ← h2]
    simp
  · exact (Flow.isClosed_limitSet K).mem_of_tendsto ((continuous_snd.tendsto p').comp hp')
      (.of_forall fun k ↦ Flow.smul_mem_limitSet (K.inv_mem (heK k)) h)

end Gersten
