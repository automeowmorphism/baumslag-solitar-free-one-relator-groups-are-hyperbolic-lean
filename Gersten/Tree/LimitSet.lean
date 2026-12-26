module

public import Gersten.Tree.Boundary
public import Mathlib.GroupTheory.Finiteness
public import Mathlib.GroupTheory.QuotientGroup.Defs
import Mathlib.Algebra.Group.TypeTags.Finite
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.ZMod.Defs
import Mathlib.GroupTheory.FreeGroup.NielsenSchreier

/-!
# Limit sets of subgroups of a free group

The limit set of a subgroup `E` consists of the ends that are limits of elements of `E`. A finitely
generated subgroup is the image of an injective homomorphism from a free group of finite rank, so
its limit set is the image of a boundary map.
-/

@[expose] public section

open Filter Topology
open scoped Pointwise

namespace Gersten

variable {κ ι : Type*} [DecidableEq ι]

/-- A finitely generated subgroup of a free group is the image of a free group of finite rank under
an injective homomorphism. -/
theorem exists_injective_range_eq {ι : Type*} {E : Subgroup (FreeGroup ι)} (hE : E.FG) :
    ∃ (n : ℕ) (θ : FreeGroup (Fin n) →* FreeGroup ι), Function.Injective θ ∧ θ.range = E := by
  obtain ⟨α, _, φ, hφ⟩ := Group.fg_iff_exists_freeGroup_hom_surjective_finite.mp
    ((Group.fg_iff_subgroup_fg E).mpr hE)
  let b := IsFreeGroup.basis E
  have hb : Finite (IsFreeGroup.Generators E) := by
    have : Finite (IsFreeGroup.Generators E → Multiplicative (ZMod 2)) := by
      refine .of_injective (fun v (a : α) ↦ b.lift v (φ (.of a))) fun v w h ↦ b.lift.injective ?_
      have : (b.lift v).comp φ = (b.lift w).comp φ := FreeGroup.ext_hom _ _ (congrFun h)
      ext x
      obtain ⟨y, rfl⟩ := hφ x
      exact DFunLike.congr_fun this y
    by_contra hc
    have := not_finite_iff_infinite.mp hc
    have : Nontrivial (Multiplicative (ZMod 2)) := ⟨.ofAdd 0, .ofAdd 1, by decide⟩
    exact not_finite (IsFreeGroup.Generators E → Multiplicative (ZMod 2))
  obtain ⟨n, ⟨e⟩⟩ := Finite.exists_equiv_fin (IsFreeGroup.Generators E)
  let ψ := (b.reindex e).repr.symm
  refine ⟨n, E.subtype.comp ψ.toMonoidHom, E.subtype_injective.comp ψ.injective, ?_⟩
  ext x
  simp only [MonoidHom.mem_range]
  exact ⟨by rintro ⟨y, rfl⟩; exact (ψ y).2, fun hx ↦ ⟨ψ.symm ⟨x, hx⟩, by simp⟩⟩

namespace Flow

variable {ξ : Flow ι} {E K L : Subgroup (FreeGroup ι)} {S T : Set (FreeGroup ι)}

/-- A flow is a limit of vertices in `S` if, from any finitely many vertices, it looks like an
element of `S`. -/
lemma mem_closure_ofVertex : ξ ∈ closure (ofVertex '' S) ↔
    ∀ A : Set (FreeGroup ι), A.Finite → ∃ s ∈ S, ∀ a ∈ A, dir a s = ξ a := by
  refine ⟨fun h A hA ↦ ?_, fun h ↦ ?_⟩
  · have : ∀ᶠ f in 𝓝 ξ, ∀ a ∈ A, f a = ξ a := (hA.eventually_all).mpr fun a _ ↦
      (isOpen_setOf_apply a {ξ a}).mem_nhds rfl
    obtain ⟨_, h1, s, hs, rfl⟩ := mem_closure_iff_nhds.mp h _ this
    exact ⟨s, hs, h1⟩
  · choose! s hs hs' using h
    refine mem_closure_of_tendsto (f := fun A : Finset (FreeGroup ι) ↦ ofVertex (s A))
      (b := atTop) (tendsto_iff.mpr fun v ↦ ?_) (.of_forall fun A ↦ ⟨_, hs _ A.finite_toSet, rfl⟩)
    filter_upwards [eventually_ge_atTop {v}] with A hA
    exact hs' _ A.finite_toSet v (hA (by simp))

/-- Moving the elements of `S` by a bounded distance does not lose any of the ends to which they
converge. -/
lemma IsEnd.mem_closure_of_near [Finite ι] (hξ : ξ.IsEnd) (h : ξ ∈ closure (ofVertex '' S)) (D : ℕ)
    (hST : ∀ s ∈ S, ∃ t ∈ T, len s t ≤ D) : ξ ∈ closure (ofVertex '' T) := by
  rw [mem_closure_ofVertex] at h ⊢
  intro A hA
  obtain ⟨s, hs, h⟩ := h (A ∪ ⋃ a ∈ A, {x | len a x ≤ D})
    (hA.union (hA.biUnion fun a _ ↦ finite_setOf_len_le a D))
  obtain ⟨t, ht, hst⟩ := hST s hs
  refine ⟨t, ht, fun a ha ↦ ?_⟩
  rw [← h a (.inl ha)]
  refine (dir_eq_of_len_lt (hst.trans_lt (not_le.mp fun hc ↦ ?_))).symm
  exact hξ s (h s (.inr (Set.mem_biUnion ha hc)) ▸ dir_self s)

/-- The ends that are limits of elements of `E`. -/
def limitSet (E : Subgroup (FreeGroup ι)) : Set (Flow ι) :=
  {ξ | ξ.IsEnd ∧ ξ ∈ closure (ofVertex '' (E : Set (FreeGroup ι)))}

lemma isClosed_limitSet (E : Subgroup (FreeGroup ι)) : IsClosed (limitSet E) :=
  isClosed_setOf_isEnd.inter isClosed_closure

lemma limitSet_mono : Monotone (limitSet (ι := ι)) := fun _ _ h _ hξ ↦
  ⟨hξ.1, closure_mono (Set.image_mono h) hξ.2⟩

lemma limitSet_bot : limitSet (⊥ : Subgroup (FreeGroup ι)) = ∅ := by
  refine Set.eq_empty_of_forall_notMem fun ξ hξ ↦ ?_
  have := hξ.2
  rw [Subgroup.coe_bot, Set.image_singleton, closure_singleton, Set.mem_singleton_iff] at this
  exact hξ.1 1 (by simp [this])

lemma smul_mem_limitSet_conj [Finite ι] (g : FreeGroup ι) (hξ : ξ ∈ limitSet E) :
    g • ξ ∈ limitSet (E.map (MulAut.conj g).toMonoidHom) := by
  refine ⟨isEnd_smul.mpr hξ.1, (isEnd_smul.mpr hξ.1).mem_closure_of_near
    (S := (g * ·) '' E) ?_ (len 1 g⁻¹) ?_⟩
  · refine closure_mono ?_ (smul_closure_subset g _ (Set.smul_mem_smul_set hξ.2))
    rintro _ ⟨_, ⟨x, hx, rfl⟩, rfl⟩
    exact ⟨g * x, ⟨x, hx, rfl⟩, by simp⟩
  · rintro _ ⟨x, hx, rfl⟩
    refine ⟨g * x * g⁻¹, ⟨x, hx, rfl⟩, ?_⟩
    rw [← len_mul_left (g * x) 1, mul_one]

/-- The limit set of a conjugate is a translate of the limit set. -/
lemma limitSet_conj [Finite ι] (g : FreeGroup ι) (E : Subgroup (FreeGroup ι)) :
    limitSet (E.map (MulAut.conj g).toMonoidHom) = g • limitSet E := by
  refine Set.Subset.antisymm (fun ξ hξ ↦ ?_) ?_
  · rw [Set.mem_smul_set_iff_inv_smul_mem]
    convert smul_mem_limitSet_conj g⁻¹ hξ
    rw [Subgroup.map_map]
    convert (Subgroup.map_id E).symm
    ext x
    simp [mul_assoc]
  · rintro _ ⟨ξ, hξ, rfl⟩
    exact smul_mem_limitSet_conj g hξ

/-- The limit set of `E` is invariant under `E`. -/
lemma smul_mem_limitSet {g : FreeGroup ι} (hg : g ∈ E) (hξ : ξ ∈ limitSet E) :
    g • ξ ∈ limitSet E := by
  refine ⟨isEnd_smul.mpr hξ.1,
    closure_mono ?_ (smul_closure_subset g _ (Set.smul_mem_smul_set hξ.2))⟩
  rintro _ ⟨_, ⟨x, hx, rfl⟩, rfl⟩
  exact ⟨g * x, E.mul_mem hg hx, by simp⟩

lemma limitSet_range [Finite κ] [DecidableEq κ] [Finite ι] {θ : FreeGroup κ →* FreeGroup ι}
    (hθ : Function.Injective θ) : limitSet θ.range = map θ hθ '' {ξ | ξ.IsEnd} := by
  refine Set.Subset.antisymm ?_ ?_
  · rintro ξ ⟨hξ, h⟩
    obtain ⟨f, rfl⟩ := closure_minimal (t := Set.range (map θ hθ))
      (by rintro _ ⟨_, ⟨x, rfl⟩, rfl⟩; exact ⟨_, map_ofVertex hθ x⟩)
      (isCompact_range (continuous_map hθ)).isClosed h
    exact ⟨f, (isEnd_map hθ).mp hξ, rfl⟩
  · rintro _ ⟨f, hf, rfl⟩
    refine ⟨(isEnd_map hθ).mpr hf, mem_closure_of_tendsto
      (((continuous_map hθ).tendsto f).comp (tendsto_ray f 1)) (.of_forall fun n ↦ ?_)⟩
    exact ⟨_, ⟨ray f 1 n, rfl⟩, (map_ofVertex hθ _).symm⟩

variable [Finite ι]

/-- A finitely generated subgroup is quasiconvex, also with respect to geodesics between points of
its limit set. -/
theorem exists_len_le_of_mem_hull (hE : E.FG) : ∃ D, ∀ p ∈ limitSet E ∪ ofVertex '' E,
    ∀ q ∈ limitSet E ∪ ofVertex '' E, ∀ v ∈ hull p q, ∃ e ∈ E, len v e ≤ D := by
  obtain ⟨n, θ, hθ, rfl⟩ := exists_injective_range_eq hE
  obtain ⟨D, hD⟩ := exists_hull_map_near hθ
  have key {p : Flow ι} (hp : p ∈ limitSet θ.range ∪ ofVertex '' θ.range) :
      ∃ p', map θ hθ p' = p := by
    rcases hp with hp | ⟨_, ⟨x, rfl⟩, rfl⟩
    · rw [limitSet_range hθ] at hp
      exact ⟨_, hp.choose_spec.2⟩
    · exact ⟨_, map_ofVertex hθ x⟩
  refine ⟨D, fun p hp q hq v hv ↦ ?_⟩
  obtain ⟨p, rfl⟩ := key hp
  obtain ⟨q, rfl⟩ := key hq
  obtain ⟨x, -, hx⟩ := (hD p q).2 v hv
  exact ⟨θ x, ⟨x, rfl⟩, len_comm v _ ▸ hx⟩

/-- The limit set of an intersection of finitely generated subgroups is the intersection of their
limit sets. -/
theorem limitSet_inf (hK : K.FG) (hL : L.FG) : limitSet (K ⊓ L) = limitSet K ∩ limitSet L := by
  refine Set.Subset.antisymm
    (Set.subset_inter (limitSet_mono inf_le_left) (limitSet_mono inf_le_right)) ?_
  rintro ξ ⟨hξK, hξL⟩
  have near {E : Subgroup (FreeGroup ι)} (hE : E.FG) (hξ : ξ ∈ limitSet E) :
      ∃ D, ∀ n, ∃ s ∈ {s | len 1 s ≤ D}, ray ξ 1 n * s ∈ E := by
    obtain ⟨D, hD⟩ := exists_len_le_of_mem_hull hE
    refine ⟨D, fun n ↦ ?_⟩
    obtain ⟨e, he, h⟩ := hD _ (.inr ⟨1, E.one_mem, rfl⟩) _ (.inl hξ) _ (ray_mem_hull ξ 1 n)
    refine ⟨(ray ξ 1 n)⁻¹ * e, ?_, by simpa using he⟩
    rwa [Set.mem_ofPred_eq, ← len_mul_left (ray ξ 1 n), mul_one, mul_inv_cancel_left]
  obtain ⟨D, hD⟩ := near hK hξK
  obtain ⟨D', hD'⟩ := near hL hξL
  have : ∃ᶠ n in atTop, ∃ c ∈ {s | len 1 s ≤ D} ×ˢ {s | len 1 s ≤ D'},
      ray ξ 1 n * c.1 ∈ K ∧ ray ξ 1 n * c.2 ∈ L := .of_forall fun n ↦
    have ⟨s, hs, hsK⟩ := hD n
    have ⟨t, ht, htL⟩ := hD' n
    ⟨(s, t), ⟨hs, ht⟩, hsK, htL⟩
  obtain ⟨c, -, hc⟩ := (((finite_setOf_len_le 1 D).prod
    (finite_setOf_len_le 1 D')).frequently_exists).mp this
  obtain ⟨m, hmK, hmL⟩ := hc.exists
  refine ⟨hξK.1, hξK.1.mem_closure_of_near
    (S := ray ξ 1 '' {n | ray ξ 1 n * c.1 ∈ K ∧ ray ξ 1 n * c.2 ∈ L})
    (mem_closure_of_frequently_of_tendsto (hc.mono fun n hn ↦ ⟨_, ⟨n, hn, rfl⟩, rfl⟩)
      (tendsto_ray ξ 1)) (len 1 (ray ξ 1 m)⁻¹) ?_⟩
  rintro _ ⟨n, ⟨hnK, hnL⟩, rfl⟩
  refine ⟨ray ξ 1 n * (ray ξ 1 m)⁻¹, ⟨?_, ?_⟩, ?_⟩
  · simpa [mul_assoc] using K.mul_mem hnK (K.inv_mem hmK)
  · simpa [mul_assoc] using L.mul_mem hnL (L.inv_mem hmL)
  · rw [← len_mul_left (ray ξ 1 n) 1, mul_one]

/-- A vertex lies on geodesics between limit points of only finitely many translates of a finitely
generated subgroup. -/
theorem finite_setOf_coset_mem_hull (hE : E.FG) (v : FreeGroup ι) :
    {c : FreeGroup ι ⧸ E | ∃ g : FreeGroup ι, (g : FreeGroup ι ⧸ E) = c ∧
      ∃ p ∈ g • limitSet E, ∃ q ∈ g • limitSet E, v ∈ hull p q}.Finite := by
  obtain ⟨D, hD⟩ := exists_len_le_of_mem_hull hE
  refine ((finite_setOf_len_le v D).image ((↑) : FreeGroup ι → FreeGroup ι ⧸ E)).subset ?_
  rintro _ ⟨g, rfl, _, ⟨p, hp, rfl⟩, _, ⟨q, hq, rfl⟩, hv⟩
  obtain ⟨e, he, h⟩ := hD p (.inl hp) q (.inl hq) _ (mem_hull_smul.mp hv)
  refine ⟨g * e, ?_, by simpa [QuotientGroup.eq] using he⟩
  rwa [← len_mul_left g, mul_inv_cancel_left] at h

end Flow

end Gersten
