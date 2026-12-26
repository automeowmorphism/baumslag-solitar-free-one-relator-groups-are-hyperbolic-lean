module

public import Gersten.External.Collins.Statement
import Gersten.External.Collins.FreeLetter
import Gersten.External.Collins.Reducing

/-!
# Selections exist

We construct a selection by induction on the complexity of the relator.
-/

public section

open FreeGroup

namespace Gersten.Collins

variable {ι : Type} [DecidableEq ι] {ρ : FreeGroup ι} {q : ℕ}

private lemma height_mk_congr {ι : Type} {m m' : ι → ℤ} {w : List (ι × Bool)}
    (h : ∀ a ∈ w, m a.1 = m' a.1) : height m (.mk w) = height m' (.mk w) := by
  simp only [height, FreeGroup.lift_mk]
  congr 1
  exact List.map_congr_left fun a ha ↦ by rw [h a ha]

/-- If no letter occurs twice, then the empty set is a selection. -/
private lemma isSelection_empty (h : (ρ.toWord.map Prod.fst).Nodup) : IsSelection ρ q ∅ := by
  refine ⟨by simp, by simp, fun i ↦ ⟨i, rfl, fun k hk hki ↦ (hk (Fin.ext ?_)).elim⟩⟩
  exact (h.getElem_inj_iff (hi := by simp) (hj := by simp)).mp (by simpa using hki)

/-- The step of the induction, if a letter `y` does not occur in the relator. -/
private lemma exists_vertex_relator (hq : q ≠ 0) (hρ : IsCyclicallyReduced ρ.toWord) (h1 : ρ ≠ 1)
    (hpow : ¬TauCeti.IsProperPower ρ) {y : ι} (hy : ∀ a ∈ ρ.toWord, a.1 ≠ y)
    (hdup : ¬(ρ.toWord.map Prod.fst).Nodup) :
    ∃ (κ : Type) (_ : DecidableEq κ) (ρ₀ : FreeGroup κ), IsCyclicallyReduced ρ₀.toWord ∧ ρ₀ ≠ 1 ∧
      ¬TauCeti.IsProperPower ρ₀ ∧ complexity ρ₀ < complexity ρ ∧
      ∀ P₀, IsSelection ρ₀ q P₀ → ∃ P, IsSelection ρ q P ∧
        ((∀ S T, OmitDistinct ρ₀ S T → Holds (ρ₀ ^ q) S T) →
          ∀ S T, y ∈ S → y ∈ T → OmitDistinct ρ S T → IsReducing ρ q P S T) := by
  have hne : ρ.toWord ≠ [] := by simpa using h1
  obtain ⟨m₀, hm₀, i, j, hij, hsep⟩ :=
    exists_weight hρ hne (by rwa [FreeGroup.mk_toWord]) hdup
  let m := Function.update m₀ y 1
  have hm {w : List (ι × Bool)} (hw : ∀ a ∈ w, a ∈ ρ.toWord) :
      height m (.mk w) = height m₀ (.mk w) :=
    height_mk_congr fun a ha ↦ Function.update_of_ne (hy a (hw a ha)) ..
  have hbase (i) : height m (basePoint ρ.toWord i) = height m₀ (basePoint ρ.toWord i) :=
    hm fun a ha ↦ List.mem_of_mem_take ha
  obtain ⟨lo, hi, L, hlohi, hL, htop⟩ := exists_isLift m hy
  have hLc := hL.isCyclicallyReduced hρ
  have hLw : (FreeGroup.mk L).toWord = L := by rw [FreeGroup.toWord_mk, hLc.isReduced.reduce_eq]
  have hcard := hL.card_lt ⟨i, j, hij, by rwa [hbase, hbase]⟩
  have hc₀ : IsCyclicallyReduced (FreeGroup.mk L).toWord := by rwa [hLw]
  refine ⟨Layer y lo hi, inferInstance, .mk L, hc₀, ?_,
    hL.not_isProperPower (by rwa [FreeGroup.mk_toWord]), ?_, fun P₀ hP₀ ↦
    exists_isReducing (Function.update_self ..) ?_ (isCyclicallyReduced_pow hρ q)
      (isCyclicallyReduced_pow hc₀ q) (fun a ↦ (mem_toWord_pow hρ hq).mpr)
      (fun b ↦ (mem_toWord_pow hc₀ hq).mpr) hlohi (by rwa [hLw]) hne (by rwa [hLw]) hP₀⟩
  · intro h
    rw [h, FreeGroup.toWord_one] at hLw
    have := hL.length_eq
    rw [← hLw, List.length_nil] at this
    exact hne (List.eq_nil_of_length_eq_zero this.symm)
  · rw [complexity, complexity, hLw, hL.length_eq]
    have := (L.map Prod.fst).toFinset_card_le
    rw [List.length_map, hL.length_eq] at this
    omega
  · have := (hm (w := ρ.toWord) fun _ h ↦ h).trans hm₀
    rwa [FreeGroup.mk_toWord] at this

/-- Every relator has a selection. -/
private lemma exists_isSelection (hq : q ≠ 0) (hρ : IsCyclicallyReduced ρ.toWord) (h1 : ρ ≠ 1)
    (hpow : ¬TauCeti.IsProperPower ρ) : ∃ P, IsSelection ρ q P := by
  induction hn : complexity ρ using Nat.strong_induction_on generalizing ι with
  | _ n ih =>
    by_cases hdup : (ρ.toWord.map Prod.fst).Nodup
    · exact ⟨∅, isSelection_empty hdup⟩
    · have hinj := FreeGroup.map_injective (Option.some_injective ι)
      obtain ⟨κ, _, ρ₀, h2, h3, h4, h5, h6⟩ := exists_vertex_relator (ρ := .map some ρ) hq
        (isCyclicallyReduced_map_some hρ) (fun h ↦ h1 (hinj (by simpa using h)))
        (fun h ↦ hpow (by simpa [forget_map] using h.map forget)) (notMem_map_some ρ) (by
          rw [toWord_map_some, List.map_map]
          intro h
          exact hdup (List.Nodup.of_map some (by simpa [Function.comp_def] using h)))
      rw [complexity_map_some, hn] at h5
      obtain ⟨P₀, hP₀⟩ := ih _ h5 h2 h3 h4 rfl
      obtain ⟨P, hP, -⟩ := h6 P₀ hP₀
      exact hP.of_map_some

/-- There is a selection that reduces Collins's theorems to relators of smaller complexity, if some
letter `y` does not occur in the relator. -/
theorem exists_selection (hq : q ≠ 0) (hρ : IsCyclicallyReduced ρ.toWord) (h1 : ρ ≠ 1)
    (hpow : ¬TauCeti.IsProperPower ρ) {y : ι} (hy : ∀ a ∈ ρ.toWord, a.1 ≠ y)
    (IH : ∀ (κ : Type) [DecidableEq κ] (ρ' : FreeGroup κ), IsCyclicallyReduced ρ'.toWord →
      ρ' ≠ 1 → ¬TauCeti.IsProperPower ρ' → complexity ρ' < complexity ρ →
      ∀ S T, OmitDistinct ρ' S T → Holds (ρ' ^ q) S T) :
    ∃ P, IsSelection ρ q P ∧
      ∀ S T, y ∈ S → y ∈ T → OmitDistinct ρ S T → IsReducing ρ q P S T := by
  by_cases hdup : (ρ.toWord.map Prod.fst).Nodup
  · refine ⟨∅, isSelection_empty hdup, fun S T _ _ _ g N _ hcyc h ↦ (hcyc ?_).elim⟩
    refine ⟨1, fun ⟨x, hx⟩ ↦ ⟨0, Subtype.ext ?_⟩⟩
    by_contra hx1
    obtain ⟨n, -, k, hk⟩ := h x hx fun h ↦ hx1 (by simp [h])
    exact hk
  · obtain ⟨κ, _, ρ₀, h2, h3, h4, h5, h6⟩ := exists_vertex_relator hq hρ h1 hpow hy hdup
    obtain ⟨P₀, hP₀⟩ := exists_isSelection hq h2 h3 h4
    obtain ⟨P, hP, hP'⟩ := h6 P₀ hP₀
    exact ⟨P, hP, hP' (IH κ ρ₀ h2 h3 h4 h5)⟩

end Gersten.Collins
