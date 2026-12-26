module

public import Gersten.External
public import Gersten.External.Collins.Statement
import Gersten.External.Collins.FreeLetter
import Gersten.External.Collins.Existence
import Gersten.External.Collins.Vertex
import TauCeti.GroupTheory.FreeGroup.CyclicallyReduced
import TauCeti.GroupTheory.FreeGroup.ProperPower.Word

/-!
# The induction for Collins's theorems

We reduce both theorems of Collins to the case of a relator with a selection. If both letter
subgroups omit only the letter `d`, then we replace `d` by `dz` with a new letter `z`.
-/

public section

open FreeGroup
open scoped Pointwise

namespace Gersten.Collins

variable {ι : Type}

/-- Collins's theorems for a one-relator group follow from those for a group with one more letter
that retracts onto it. -/
private lemma holds_of_retract {r : FreeGroup ι} {u : FreeGroup ι →* FreeGroup (Option ι)}
    (hu : ∀ w, forget (u w) = w) {S T : Set ι} (hfix : ∀ x ∈ S ∪ T, u (.of x) = .of (some x))
    {S' T' : Set (Option ι)} (hS : some ⁻¹' S' = S) (hT : some ⁻¹' T' = T)
    (h : Holds (u r) S' T') : Holds r S T := by
  let i : PresentedGroup {r} →* PresentedGroup {u r} :=
    QuotientGroup.map _ _ u <| Subgroup.normalClosure_le_normal <| by
      rintro _ rfl
      exact Subgroup.subset_normalClosure rfl
  let π : PresentedGroup {u r} →* PresentedGroup {r} :=
    QuotientGroup.map _ _ forget <| Subgroup.normalClosure_le_normal <| by
      rintro _ rfl
      exact Subgroup.subset_normalClosure (hu r)
  have hπi (x) : π (i x) = x := by
    obtain ⟨w, rfl⟩ := PresentedGroup.mk_surjective _ x
    exact congrArg (PresentedGroup.mk {r}) (hu w)
  have hi {X : Set ι} {X' : Set (Option ι)} (hX : some ⁻¹' X' = X) (hle : X ⊆ S ∪ T) {x}
      (hx : x ∈ letterSubgroup r X) : i x ∈ letterSubgroup (u r) X' := by
    have : letterSubgroup r X ≤ (letterSubgroup (u r) X').comap i := by
      rw [letterSubgroup, Subgroup.closure_le]
      rintro _ ⟨x, hx, rfl⟩
      have h1 : i (.of x) = .of (some x) := congrArg (PresentedGroup.mk {u r}) (hfix x (hle hx))
      rw [SetLike.mem_coe, Subgroup.mem_comap, h1]
      exact Subgroup.subset_closure ⟨_, by rwa [← hX] at hx, rfl⟩
    exact this hx
  have hπ {X : Set ι} {X' : Set (Option ι)} (hX : some ⁻¹' X' = X) {x}
      (hx : x ∈ letterSubgroup (u r) X') : π x ∈ letterSubgroup r X := by
    have : letterSubgroup (u r) X' ≤ (letterSubgroup r X).comap π := by
      rw [letterSubgroup, Subgroup.closure_le]
      rintro _ ⟨x, hx, rfl⟩
      rw [SetLike.mem_coe, Subgroup.mem_comap]
      cases x with
      | none =>
        have h1 : π (.of none) = 1 :=
          (congrArg (PresentedGroup.mk {r}) forget_none).trans (map_one _)
        rw [h1]
        exact one_mem _
      | some x =>
        have h1 : π (.of (some x)) = .of x := congrArg (PresentedGroup.mk {r}) (forget_some x)
        rw [h1]
        exact Subgroup.subset_closure ⟨_, by rwa [← hX], rfl⟩
    exact this hx
  obtain ⟨⟨c, hc⟩, h2⟩ := h
  constructor
  · refine ⟨π c, le_antisymm (fun x hx ↦ ?_) (sup_le (le_inf ?_ ?_) ?_)⟩
    · have h3 : i x ∈ letterSubgroup (u r) (S' ∩ T') ⊔ Subgroup.zpowers c :=
        hc ▸ ⟨hi hS Set.subset_union_left hx.1, hi hT Set.subset_union_right hx.2⟩
      have hle : letterSubgroup (u r) (S' ∩ T') ⊔ Subgroup.zpowers c ≤
          (letterSubgroup r (S ∩ T) ⊔ Subgroup.zpowers (π c)).comap π :=
        sup_le (fun z hz ↦ Subgroup.mem_sup_left (hπ (by rw [Set.preimage_inter, hS, hT]) hz))
          (by rw [Subgroup.zpowers_le]; exact Subgroup.mem_sup_right (Subgroup.mem_zpowers _))
      exact hπi x ▸ hle h3
    · exact Subgroup.closure_mono (Set.image_mono Set.inter_subset_left)
    · exact Subgroup.closure_mono (Set.image_mono Set.inter_subset_right)
    · have h3 : c ∈ letterSubgroup (u r) S' ⊓ letterSubgroup (u r) T' :=
        hc ▸ Subgroup.mem_sup_right (Subgroup.mem_zpowers _)
      rw [Subgroup.zpowers_le]
      exact ⟨hπ hS h3.1, hπ hT h3.2⟩
  · intro g
    rcases h2 (i g) with h3 | ⟨a, ha, b, hb, hab⟩
    · refine .inl (isCyclic_of_conj π h3 (x := 1) fun x hx ↦
        ⟨i x, ⟨hi hS Set.subset_union_left hx.1, mem_conj_smul.mpr ?_⟩, by simp [hπi]⟩)
      rw [← _root_.map_inv, ← _root_.map_mul, ← _root_.map_mul]
      exact hi hT Set.subset_union_right (mem_conj_smul.mp hx.2)
    · refine .inr ⟨π a, hπ hS ha, π b, hπ hT hb, ?_⟩
      dsimp only at hab ⊢
      rw [← _root_.map_mul, hab, hπi]

variable [DecidableEq ι]

/-- The substitution of `dz` for `d`. -/
private def twist (d : ι) : FreeGroup ι →* FreeGroup (Option ι) :=
  FreeGroup.lift fun x ↦ if x = d then .of (some d) * .of none else .of (some x)

private lemma forget_twist (d : ι) (w : FreeGroup ι) : forget (twist d w) = w :=
  DFunLike.congr_fun (f := forget.comp (twist d)) (g := MonoidHom.id _)
    (FreeGroup.ext_hom _ _ fun x ↦ by
      by_cases hx : x = d <;> simp [twist, hx]) w

/-- The image of a letter. -/
private def twistLetter (d : ι) (a : ι × Bool) : List (Option ι × Bool) :=
  if a.1 = d then bif a.2 then [(some d, true), (none, true)] else [(none, false), (some d, false)]
  else [(some a.1, a.2)]

private lemma twist_mk (d : ι) (w : List (ι × Bool)) :
    twist d (.mk w) = .mk (w.flatMap (twistLetter d)) := by
  induction w with
  | nil => simp [← FreeGroup.one_eq_mk]
  | cons a w ih =>
    rw [List.flatMap_cons, ← FreeGroup.mul_mk, ← ih, ← List.singleton_append, ← FreeGroup.mul_mk,
      _root_.map_mul]
    congr 1
    obtain ⟨x, b⟩ := a
    by_cases hx : x = d <;> cases b <;>
      simp [twist, twistLetter, hx, FreeGroup.of, FreeGroup.inv_mk, FreeGroup.invRev]

private lemma isReduced_flatMap (d : ι) {w : List (ι × Bool)} (hw : IsReduced w) :
    IsReduced (w.flatMap (twistLetter d)) := by
  have hne : [] ∉ w.map (twistLetter d) := by
    rw [List.mem_map]
    rintro ⟨⟨x, b⟩, -, h⟩
    unfold twistLetter at h
    split_ifs at h
    cases b <;> simp at h
  rw [List.flatMap_def, FreeGroup.IsReduced, List.isChain_flatten hne]
  refine ⟨fun l hl ↦ ?_, (List.isChain_map _).mpr (hw.imp fun ⟨x, b⟩ ⟨x', b'⟩ h a ha a' ha' ↦ ?_)⟩
  · obtain ⟨⟨x, b⟩, -, rfl⟩ := List.mem_map.mp hl
    unfold twistLetter
    split_ifs <;> cases b <;> simp
  · unfold twistLetter at ha ha'
    dsimp only at h
    split_ifs at ha ha' <;> cases b <;> cases b' <;> simp_all <;> grind

private lemma isCyclicallyReduced_twist (d : ι) {ρ : FreeGroup ι}
    (hρ : IsCyclicallyReduced ρ.toWord) : IsCyclicallyReduced (twist d ρ).toWord ∧
      (twist d ρ).toWord = ρ.toWord.flatMap (twistLetter d) := by
  have h1 : (twist d ρ).toWord = ρ.toWord.flatMap (twistLetter d) := by
    conv_lhs => rw [← FreeGroup.mk_toWord (x := ρ), twist_mk, FreeGroup.toWord_mk]
    exact (isReduced_flatMap d hρ.isReduced).reduce_eq
  refine ⟨?_, h1⟩
  have h2 := isReduced_flatMap d (hρ.flatten_replicate 2).isReduced
  simp only [List.replicate_succ, List.replicate_zero, List.flatten_cons, List.flatten_nil,
    List.append_nil, List.flatMap_append] at h2
  rw [h1]
  exact ⟨isReduced_flatMap d hρ.isReduced, (List.isChain_append.mp h2).2.2⟩

variable (half : ∀ (ι : Type) [DecidableEq ι] (ρ : FreeGroup ι) (q : ℕ)
  (P : Set (PresentedGroup {ρ ^ q})) (S T : Set ι), q ≠ 0 → IsCyclicallyReduced ρ.toWord → ρ ≠ 1 →
    ¬TauCeti.IsProperPower ρ → IsSelection ρ q P → OmitDistinct ρ S T → IsReducing ρ q P S T →
      Holds (ρ ^ q) S T)

include half

/-- The induction on the complexity, for pairs that omit different letters. -/
private lemma holds_of_omitDistinct {ρ : FreeGroup ι} {q : ℕ} (hq : q ≠ 0)
    (hρ : IsCyclicallyReduced ρ.toWord) (h1 : ρ ≠ 1) (hpow : ¬TauCeti.IsProperPower ρ) {S T : Set ι}
    (hST : OmitDistinct ρ S T) : Holds (ρ ^ q) S T := by
  induction hn : complexity ρ using Nat.strong_induction_on generalizing ι with
  | _ n ih =>
    have hinj := FreeGroup.map_injective (Option.some_injective ι)
    have h1' : FreeGroup.map some ρ ≠ 1 := fun h ↦ h1 (hinj (by simpa using h))
    have hpow' : ¬TauCeti.IsProperPower (FreeGroup.map some ρ) := fun h ↦
      hpow (by simpa [forget_map] using h.map forget)
    obtain ⟨P, hP, hP'⟩ := exists_selection hq (isCyclicallyReduced_map_some hρ) h1' hpow'
      (notMem_map_some ρ) fun κ _ ρ' h2 h3 h4 h5 S T hST ↦
        ih _ (by rwa [complexity_map_some, hn] at h5) h2 h3 h4 hST rfl
    obtain ⟨a, ha, c, hc, hac, haS, hcT⟩ := hST
    have hmem {b : ι × Bool} (hb : b ∈ ρ.toWord) :
        (some b.1, b.2) ∈ (FreeGroup.map some ρ).toWord := by
      rw [toWord_map_some]; exact List.mem_map.mpr ⟨b, hb, rfl⟩
    have hST' : OmitDistinct (FreeGroup.map some ρ) (insert none (some '' S))
        (insert none (some '' T)) :=
      ⟨_, hmem ha, _, hmem hc, by simpa using hac, by simpa using haS, by simpa using hcT⟩
    refine holds_of_retract (u := FreeGroup.map some) forget_map (fun x _ ↦ by simp)
      (S' := insert none (some '' S)) (T' := insert none (some '' T)) (by ext; simp)
      (by ext; simp) ?_
    rw [map_pow]
    exact half _ _ q P _ _ hq (isCyclicallyReduced_map_some hρ) h1' hpow' hP hST'
      (hP' _ _ (by simp) (by simp) hST')

/-- Both theorems for all pairs that omit a letter of the relator. -/
private lemma holds_of_omits {r : FreeGroup ι} (hr : IsCyclicallyReduced r.toWord) {S T : Set ι}
    (hS : Omits S r) (hT : Omits T r) : Holds r S T := by
  have hne : r.toWord ≠ [] := by
    obtain ⟨a, ha, -⟩ := hS
    rintro h
    simp [h] at ha
  obtain ⟨w, q, hq, hw, hpow⟩ := hr.exists_eq_flatten_replicate_not_isProperPower hne
  have hwc : IsCyclicallyReduced w := by
    rw [hw] at hr
    exact IsCyclicallyReduced.of_flatten_replicate hr hq
  have hρw : (FreeGroup.mk w).toWord = w := by rw [FreeGroup.toWord_mk, hwc.isReduced.reduce_eq]
  have hρ : IsCyclicallyReduced (FreeGroup.mk w).toWord := by rwa [hρw]
  generalize FreeGroup.mk w = ρ at hpow hρw hρ
  subst hρw
  obtain rfl : r = ρ ^ q := FreeGroup.toWord_injective (by
    rw [hw, toWord_pow_of_isCyclicallyReduced hρ])
  have h1 : ρ ≠ 1 := by rintro rfl; simp at hne
  obtain ⟨_, ha, haS⟩ := hS
  obtain ⟨_, hc, hcT⟩ := hT
  obtain ⟨a, ha', rfl⟩ := List.mem_map.mp ha
  obtain ⟨c, hc', rfl⟩ := List.mem_map.mp hc
  rw [mem_toWord_pow hρ hq] at ha' hc'
  by_cases hac : a.1 = c.1
  · rw [← hac] at hcT
    obtain ⟨h2, h3⟩ := isCyclicallyReduced_twist a.1 hρ
    have hmem (x) (hx : x = some a.1 ∨ x = none) : ∃ b ∈ (twist a.1 ρ).toWord, b.1 = x := by
      rw [h3]
      obtain ⟨d, b⟩ := a
      simp only [List.mem_flatMap]
      rcases hx with rfl | rfl
      · exact ⟨(some d, b), ⟨_, ha', by cases b <;> simp [twistLetter]⟩, rfl⟩
      · exact ⟨(none, b), ⟨_, ha', by cases b <;> simp [twistLetter]⟩, rfl⟩
    obtain ⟨b, hb, hb'⟩ := hmem _ (.inl rfl)
    obtain ⟨b', hb₁, hb₂⟩ := hmem _ (.inr rfl)
    refine holds_of_retract (forget_twist a.1) (fun x hx ↦ ?_)
      (Set.preimage_image_eq S (Option.some_injective _))
      (Set.preimage_image_eq T (Option.some_injective _)) ?_
    · have : x ≠ a.1 := by rintro rfl; exact hx.elim haS hcT
      simp [twist, this]
    · rw [_root_.map_pow]
      refine holds_of_omitDistinct half hq h2 (fun h ↦ h1 ?_) (fun h ↦ hpow ?_)
        ⟨b, hb, b', hb₁, by simp [hb', hb₂], by simpa [hb'] using haS, by simp [hb₂]⟩
      · rw [← forget_twist a.1 ρ, h, _root_.map_one]
      · simpa [forget_twist] using h.map forget
  · exact holds_of_omitDistinct half hq hρ h1 hpow ⟨a, ha', c, hc', hac, haS, hcT⟩

/-- Both theorems of Collins, if they hold for each relator with a reducing selection. -/
theorem collins_of_selection : CollinsIntersection ∧ CollinsConjugate :=
  ⟨fun _ _ _ _ _ _ hr hS hT ↦ (holds_of_omits half hr hS hT).1,
    fun _ _ _ _ _ _ hr hS hT ↦ (holds_of_omits half hr hS hT).2⟩

end Gersten.Collins
