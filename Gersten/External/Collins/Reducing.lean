module

public import Gersten.External.Collins.Positive
import Gersten.External.Collins.Letters
import Mathlib.Tactic.Group

/-!
# The reduction to the vertex group

Let `N` be a noncyclic group in `⟨S⟩ ∩ g⟨T⟩g⁻¹` whose elements have powers that are conjugate to
positive elements. Two noncommuting elements of `N` fix a common vertex of the Bass–Serre tree, and
Collins's theorems for the vertex group apply to them.
-/

public section

open HNNExtension
open scoped Pointwise

namespace Gersten.Collins

variable {ι : Type} [DecidableEq ι] {m : ι → ℤ} {y : ι} {lo hi : ι → ℤ}
  {ρ₀ : FreeGroup (Layer y lo hi)} {q : ℕ}

omit [DecidableEq ι] in
private lemma up_injective : Function.Injective (up : LowerLayer y lo hi → Layer y lo hi) := by
  intro p p' h
  have := congrArg (fun z : Layer y lo hi ↦ z.1) h
  simp only [up, Prod.mk.injEq, add_left_inj] at this
  exact Subtype.ext (Prod.ext this.1 this.2)

omit [DecidableEq ι] in
private lemma down_injective : Function.Injective (down : LowerLayer y lo hi → Layer y lo hi) :=
  fun _ _ h ↦ Subtype.ext (congrArg (fun z : Layer y lo hi ↦ z.1) h)

omit [DecidableEq ι] in
private lemma ne_down {b : Layer y lo hi} {x : ι} (hb : b.1 = (x, hi x)) :
    b ∉ Set.range (down : LowerLayer y lo hi → _) := by
  rintro ⟨p, rfl⟩
  have h1 : p.1 = (x, hi x) := hb
  have := p.2.2.2
  rw [h1] at this
  exact lt_irrefl _ this

omit [DecidableEq ι] in
private lemma ne_up {b : Layer y lo hi} {x : ι} (hb : b.1 = (x, lo x)) :
    b ∉ Set.range (up : LowerLayer y lo hi → _) := by
  rintro ⟨p, rfl⟩
  have h1 : (p.1.1, p.1.2 + 1) = (x, lo x) := hb
  have := p.2.2.1
  rw [Prod.mk.injEq] at h1
  rw [h1.1] at this
  omega

omit [DecidableEq ι] in
private lemma range_letters (e : LowerLayer y lo hi → Layer y lo hi)
    {r₀ : FreeGroup (Layer y lo hi)} :
    (letters (r₀ := r₀) e).range = letterSubgroup r₀ (Set.range e) := by
  rw [letters, MonoidHom.range_comp, letterSubgroup_eq_map, FreeGroup.map_eq_lift,
    FreeGroup.range_lift_eq_closure]
  exact congrArg (fun s ↦ (Subgroup.closure s).map _) (Set.range_comp ..)

/-- If the lowest and the highest copy of a letter `x` occur in the relator, then both edge groups
are free on their letters, and the one-relator group is an HNN extension. -/
theorem exists_splitting (hr₀ : FreeGroup.IsCyclicallyReduced (ρ₀ ^ q).toWord) {r : FreeGroup ι}
    (hr : flat m (ρ₀ ^ q) = r) (hlohi : ∀ x, lo x ≤ hi x) {x : ι}
    (hlo : ∃ b ∈ (ρ₀ ^ q).toWord, b.1.1 = (x, lo x))
    (hhi : ∃ b ∈ (ρ₀ ^ q).toWord, b.1.1 = (x, hi x)) :
    Function.Injective (letters (r₀ := ρ₀ ^ q) down) ∧
      Function.Injective (letters (r₀ := ρ₀ ^ q) up) ∧
      ∃ (h : (letters (r₀ := ρ₀ ^ q) down).ker = (letters (r₀ := ρ₀ ^ q) up).ker)
        (F : HNNExtension (PresentedGroup {ρ₀ ^ q}) (letters down).range (letters up).range
          ((letters down).rangeEquivRange (letters up) h) ≃* PresentedGroup {r}),
        F t = .of y ∧ ∀ w, F (of (.mk _ w)) = .mk _ (flat m w) := by
  obtain ⟨b, hb, hbx⟩ := hlo
  obtain ⟨c, hc, hcx⟩ := hhi
  have h1 : Function.Injective (letters (r₀ := ρ₀ ^ q) down) := mk_map_injective hr₀ down_injective
    ⟨c.1, List.mem_map_of_mem hc, ne_down hcx⟩
  have h2 : Function.Injective (letters (r₀ := ρ₀ ^ q) up) := mk_map_injective hr₀ up_injective
    ⟨b.1, List.mem_map_of_mem hb, ne_up hbx⟩
  have h3 : (letters (r₀ := ρ₀ ^ q) down).ker = (letters (r₀ := ρ₀ ^ q) up).ker := by
    rw [(MonoidHom.ker_eq_bot_iff _).mpr h1, (MonoidHom.ker_eq_bot_iff _).mpr h2]
  exact ⟨h1, h2, h3, exists_mulEquiv_hnnExtension hr hlohi h3⟩

/-- The hypotheses on the two edge groups in `exists_conj_le_inf`. -/
private lemma edge_conditions (hr₀ : FreeGroup.IsCyclicallyReduced (ρ₀ ^ q).toWord)
    (hsub : ∀ b ∈ ρ₀.toWord, b ∈ (ρ₀ ^ q).toWord)
    (h : (letters (r₀ := ρ₀ ^ q) down).ker = (letters (r₀ := ρ₀ ^ q) up).ker)
    (hH : ∀ S T, OmitDistinct ρ₀ S T → Holds (ρ₀ ^ q) S T) {a c : ι} (hac : a ≠ c)
    (ha : (∃ b ∈ ρ₀.toWord, b.1.1 = (a, lo a)) ∧ ∃ b ∈ ρ₀.toWord, b.1.1 = (a, hi a))
    (hc : (∃ b ∈ ρ₀.toWord, b.1.1 = (c, lo c)) ∧ ∃ b ∈ ρ₀.toWord, b.1.1 = (c, hi c))
    {X : Set ι} (haX : a ∉ X) :
    (∀ g : (letters (r₀ := ρ₀ ^ q) down).range,
      (g : PresentedGroup {ρ₀ ^ q}) ∈ letterSubgroup (ρ₀ ^ q) (layerSet X) ↔
        ((letters down).rangeEquivRange (letters up) h g : PresentedGroup {ρ₀ ^ q}) ∈
          letterSubgroup (ρ₀ ^ q) (layerSet X)) ∧
    ∀ (u : ℤˣ) (v : PresentedGroup {ρ₀ ^ q}),
      IsCyclic ↥(letterSubgroup (ρ₀ ^ q) (layerSet X) ⊓ MulAut.conj v •
        toSubgroup (letters (r₀ := ρ₀ ^ q) down).range (letters up).range u) ∨
      v ∈ (letterSubgroup (ρ₀ ^ q) (layerSet X) : Set (PresentedGroup {ρ₀ ^ q})) *
        toSubgroup (letters (r₀ := ρ₀ ^ q) down).range (letters up).range u := by
  obtain ⟨⟨b₁, hb₁, hb₁'⟩, b₂, hb₂, hb₂'⟩ := ha
  obtain ⟨⟨c₁, hc₁, hc₁'⟩, c₂, hc₂, hc₂'⟩ := hc
  have hnot {b : Layer y lo hi} {j : ℤ} (hb : b.1 = (a, j)) : b ∉ layerSet (lo := lo) X := by
    change b.1.1 ∉ X
    rwa [hb]
  refine ⟨fun g ↦ ?_, fun u v ↦ ?_⟩
  · obtain ⟨w, rfl⟩ := (letters down).rangeRestrict_surjective g
    rw [MonoidHom.rangeEquivRange_rangeRestrict, MonoidHom.coe_rangeRestrict,
      MonoidHom.coe_rangeRestrict]
    exact (mk_map_mem_iff hr₀ down_injective ⟨b₂.1, List.mem_map_of_mem (hsub _ hb₂),
      not_or_intro (hnot hb₂') (ne_down hb₂')⟩ w).trans
      (mk_map_mem_iff hr₀ up_injective ⟨b₁.1, List.mem_map_of_mem (hsub _ hb₁),
      not_or_intro (hnot hb₁') (ne_up hb₁')⟩ w).symm
  · rcases Int.units_eq_one_or u with rfl | rfl
    · rw [toSubgroup_one, range_letters]
      refine (hH _ _ ⟨b₂, hb₂, c₂, hc₂, fun h ↦ hac ?_, hnot hb₂', ne_down hc₂'⟩).2 v
      rw [h, hc₂'] at hb₂'
      exact (congrArg Prod.fst hb₂').symm
    · rw [toSubgroup_neg_one, range_letters]
      refine (hH _ _ ⟨b₁, hb₁, c₁, hc₁, fun h ↦ hac ?_, hnot hb₁', ne_up hc₁'⟩).2 v
      rw [h, hc₁'] at hb₁'
      exact (congrArg Prod.fst hb₁').symm

/-- A selection for the vertex group gives a selection for the whole group, and Collins's theorems
for the vertex group give `IsReducing`. -/
theorem exists_isReducing {ρ : FreeGroup ι} (hy : m y = 1) (hρ : height m ρ = 1)
    (hc : FreeGroup.IsCyclicallyReduced (ρ ^ q).toWord)
    (hc₀ : FreeGroup.IsCyclicallyReduced (ρ₀ ^ q).toWord)
    (hsub : ∀ a ∈ ρ.toWord, a ∈ (ρ ^ q).toWord) (hsub₀ : ∀ b ∈ ρ₀.toWord, b ∈ (ρ₀ ^ q).toWord)
    (hlohi : ∀ x, lo x ≤ hi x) (hL : IsLift m ρ.toWord ρ₀.toWord) (hne : ρ.toWord ≠ [])
    (htop : ∀ a ∈ ρ.toWord, (∃ b ∈ ρ₀.toWord, b.1.1 = (a.1, lo a.1)) ∧
      ∃ b ∈ ρ₀.toWord, b.1.1 = (a.1, hi a.1))
    {P₀ : Set (PresentedGroup {ρ₀ ^ q})} (hP₀ : IsSelection ρ₀ q P₀) :
    ∃ P, IsSelection ρ q P ∧ ((∀ S T, OmitDistinct ρ₀ S T → Holds (ρ₀ ^ q) S T) →
      ∀ S T, y ∈ S → y ∈ T → OmitDistinct ρ S T → IsReducing ρ q P S T) := by
  have hr : flat m (ρ₀ ^ q) = ρ ^ q := by
    have := hL.flat_mk (by rwa [FreeGroup.mk_toWord])
    rw [FreeGroup.mk_toWord, FreeGroup.mk_toWord] at this
    rw [map_pow, this]
  obtain ⟨a₀, ha₀⟩ := List.exists_mem_of_ne_nil _ hne
  obtain ⟨⟨b, hb, hb'⟩, b', hb₁, hb₂⟩ := htop a₀ ha₀
  obtain ⟨hdown, hup, h, F, hFt, hF⟩ := exists_splitting hc₀ hr hlohi ⟨b, hsub₀ _ hb, hb'⟩
    ⟨b', hsub₀ _ hb₁, hb₂⟩
  let H : PresentedGroup {ρ ^ q} →* Multiplicative ℤ := PresentedGroup.toGroup
    (f := fun x ↦ .ofAdd (m x)) (by
      rintro _ rfl
      exact (map_pow (height m) ρ q).trans (by simp [hρ]))
  have hH (w) : H (.mk _ w) = height m w := rfl
  let f : PresentedGroup {ρ₀ ^ q} →* PresentedGroup {ρ ^ q} := F.toMonoidHom.comp of
  have hinj : Function.Injective f := F.injective.comp (of_injective _)
  refine ⟨positive H f P₀, isSelection_positive hy hL (fun a ha ↦ (htop a ha).2) hH hF hinj hP₀,
    fun hIH S T hyS hyT ⟨a, ha, c, hc', hac, haS, hcT⟩ g N hN hcyc hpow ↦ ?_⟩
  have hS := map_withStable hr hlohi F hFt hF hyS
  have hT := map_withStable hr hlohi F hFt hF hyT
  have hNS : N ≤ letterSubgroup (ρ ^ q) S := hN.trans inf_le_left
  obtain ⟨x, hx, x', hx', hHx, hHx', hcomm⟩ := exists_not_commute hc
    ⟨a.1, List.mem_map_of_mem (hsub a ha), haS⟩ hNS hcyc H
  have hHf (x) : H (f x) = 1 := by
    obtain ⟨w, rfl⟩ := PresentedGroup.mk_surjective _ x
    exact (congrArg H (hF w)).trans ((hH _).trans (height_flat hy w))
  -- the two elements fix a common vertex
  have hell (z) (hz : z ∈ N) (hHz : H z = 1) (hz1 : z ≠ 1) :
      ∃ n : ℤ, n ≠ 0 ∧ ∃ w, w⁻¹ * F.symm z ^ n * w ∈ (of : PresentedGroup {ρ₀ ^ q} →* _).range := by
    obtain ⟨n, hn, k, hk | ⟨p, -, hp⟩⟩ := hpow z hz hz1
    · simp [hHz] at hk
    · refine ⟨n, hn, F.symm k, p, F.injective ?_⟩
      rw [map_mul, map_mul, map_inv, map_zpow, F.apply_symm_apply, F.apply_symm_apply, ← hp]
      rfl
  obtain ⟨k, hk⟩ := exists_common_conj hdown hup h (x := F.symm x) (x' := F.symm x') (by
    rintro z (rfl | rfl | rfl)
    · exact hell x hx hHx (by rintro rfl; exact hcomm (.one_left _))
    · exact hell x' hx' hHx' (by rintro rfl; exact hcomm (.one_right _))
    · rw [← map_mul]
      refine hell _ (mul_mem hx hx') (by simp [hHx, hHx']) fun h ↦ hcomm ?_
      rw [mul_eq_one_iff_eq_inv.mp h]
      exact (Commute.refl x').inv_left)
  let M := Subgroup.closure {x, x'}
  have hMN : M ≤ N := by
    rw [Subgroup.closure_le]
    rintro _ (rfl | rfl)
    exacts [hx, hx']
  have hMcyc : ¬IsCyclic M := fun hM ↦ hcomm <| by
    have := hM.isMulCommutative
    have hxM : x ∈ M := Subgroup.subset_closure (by simp)
    have hxM' : x' ∈ M := Subgroup.subset_closure (by simp)
    exact setLike_mul_comm hxM hxM'
  have hM : (Subgroup.closure {F.symm x, F.symm x'}).map F.toMonoidHom = M := by
    rw [MonoidHom.map_closure, Set.image_pair]
    simp [M]
  have hback {X : Set ι} (hX : (withStable _ (letterSubgroup (ρ₀ ^ q) (layerSet X))).map
      F.toMonoidHom = letterSubgroup (ρ ^ q) X) {z} (hz : F z ∈ letterSubgroup (ρ ^ q) X) :
      z ∈ withStable _ (letterSubgroup (ρ₀ ^ q) (layerSet X)) := by
    rw [← hX] at hz
    obtain ⟨z', hz', h⟩ := hz
    exact F.injective h ▸ hz'
  have hac' : (a.1, hi a.1) ≠ (c.1, hi c.1) := fun h ↦ hac (Prod.mk.inj h).1
  obtain ⟨-, a', ha', ha''⟩ := htop a ha
  obtain ⟨-, c', hc'', hc'''⟩ := htop c hc'
  have hST := hIH (layerSet S) (layerSet T) ⟨a', ha', c', hc'', fun h ↦ hac' (by
    rw [← ha'', ← hc''', h]), fun h ↦ haS (by simpa [layerSet, ha''] using h), fun h ↦ hcT (by
    simpa [layerSet, hc'''] using h)⟩
  obtain ⟨hS₁, hS₂⟩ := edge_conditions hc₀ hsub₀ h hIH hac (htop a ha) (htop c hc') haS
  obtain ⟨hT₁, hT₂⟩ := edge_conditions hc₀ hsub₀ h hIH hac.symm (htop c hc') (htop a ha) hcT
  have hM₀ {z} (hz : z ∈ Subgroup.closure {F.symm x, F.symm x'}) : F z ∈ M :=
    hM ▸ ⟨z, hz, rfl⟩
  obtain ⟨d, hd, d', hd', hdd', hconj⟩ := exists_conj_le_inf hS₁ hT₁ hS₂ hT₂ hST.2
    (g := F.symm g) (fun z hz ↦ hback hS (hNS (hMN (hM₀ hz)))) (fun z hz ↦ by
      rw [mem_conj_smul]
      refine hback hT ?_
      have := mem_conj_smul.mp (hN (hMN (hM₀ hz))).2
      simpa using this) (fun hcyc ↦ hMcyc (isCyclic_of_conj F.toMonoidHom hcyc (x := 1)
        fun z hz ↦ by
          rw [← hM] at hz
          obtain ⟨z', hz', rfl⟩ := hz
          exact ⟨z', hz', by simp⟩)) hk
  have hFd : F d = g * F d' := by rw [hdd', map_mul, F.apply_symm_apply]
  have hdS : F d ∈ letterSubgroup (ρ ^ q) S := hS ▸ ⟨d, hd, rfl⟩
  have hdT : F d' ∈ letterSubgroup (ρ ^ q) T := hT ▸ ⟨d', hd', rfl⟩
  refine ⟨⟨F d, hdS, (F d')⁻¹, inv_mem hdT, by simp [hFd]⟩, ?_⟩
  rintro rfl
  rw [one_mul] at hFd
  obtain ⟨⟨e, he⟩, -⟩ := hST
  have heST : e ∈ letterSubgroup (ρ₀ ^ q) (layerSet S) ⊓ letterSubgroup (ρ₀ ^ q) (layerSet T) :=
    he ▸ Subgroup.mem_sup_right (Subgroup.mem_zpowers e)
  refine ⟨M, hMN, hMcyc, F d, ⟨hdS, hFd ▸ hdT⟩, f e, ⟨hS ▸ ⟨_, of_mem heST.1, rfl⟩,
    hT ▸ ⟨_, of_mem heST.2, rfl⟩⟩, fun z hz ↦ ?_⟩
  rw [mem_conj_smul, inv_inv, ← hM] at hz
  obtain ⟨z', hz', hz''⟩ := hz
  obtain ⟨w, hw, hw'⟩ := hconj z' hz'
  have hzw : z = f w := by
    refine Eq.trans ?_ (congrArg F hw')
    rw [map_mul, map_mul, map_inv, show F z' = F d * z * (F d)⁻¹ from hz'']
    group
  have hle : letterSubgroup (ρ₀ ^ q) (layerSet S ∩ layerSet T) ⊔ Subgroup.zpowers e ≤
      (letterSubgroup (ρ ^ q) (S ∩ T) ⊔ Subgroup.zpowers (f e)).comap f := by
    refine sup_le (fun v hv ↦ Subgroup.mem_sup_left ?_) ?_
    · rw [← map_withStable hr hlohi F hFt hF (X := S ∩ T) ⟨hyS, hyT⟩]
      exact ⟨_, of_mem hv, rfl⟩
    · rw [Subgroup.zpowers_le]
      exact Subgroup.mem_sup_right (Subgroup.mem_zpowers _)
  rw [hzw]
  exact hle (he ▸ hw)

end Gersten.Collins
