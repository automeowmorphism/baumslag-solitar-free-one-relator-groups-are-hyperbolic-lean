module

public import Mathlib.GroupTheory.FreeGroup.Reduce
public import Mathlib.GroupTheory.PresentedGroup
import TauCeti.GroupTheory.PushoutI.Reduced

/-!
# Words in an amalgam of two presentations

Let the alphabet be the union of `S false` and `S true`, and let `𝓡 i` be a set of relators in the
letters `S i`. If the common letters generate a free subgroup of both groups, the group with all the
relators is an amalgam. We reduce an equation in the amalgam to an equation in one of the factors.
-/

public section

open FreeGroup Monoid.PushoutI

namespace Gersten

variable {Λ : Type*}

/-- All letters of the word `l` are in `S`. -/
@[expose] def WordIn (S : Set Λ) (l : List (Λ × Bool)) : Prop := ∀ a ∈ l, a.1 ∈ S

lemma WordIn.toWord_mk [DecidableEq Λ] {S : Set Λ} {l : List (Λ × Bool)} (h : WordIn S l) :
    WordIn S (FreeGroup.mk l).toWord := fun a ha ↦
  h a ((FreeGroup.toWord_mk (L₁ := l) ▸ reduce.red.sublist).subset ha)

lemma WordIn.mul [DecidableEq Λ] {S : Set Λ} {x y : FreeGroup Λ} (hx : WordIn S x.toWord)
    (hy : WordIn S y.toWord) : WordIn S (x * y).toWord := by
  rw [← x.mk_toWord, ← y.mk_toWord, mul_mk]
  refine WordIn.toWord_mk fun a ha ↦ ?_
  exact (List.mem_append.mp ha).elim (hx a) (hy a)

private lemma exists_map_eq {S : Set Λ} {l : List (Λ × Bool)} (h : WordIn S l) :
    ∃ c : FreeGroup S, FreeGroup.map Subtype.val c = .mk l := by
  induction l with
  | nil => exact ⟨1, by simp [one_eq_mk]⟩
  | cons a l ih =>
    obtain ⟨c, hc⟩ := ih fun b hb ↦ h b (by simp [hb])
    exact ⟨.mk [(⟨a.1, h a (by simp)⟩, a.2)] * c, by simp [hc]⟩

private lemma wordIn_map [DecidableEq Λ] {S : Set Λ} (c : FreeGroup S) :
    WordIn S (FreeGroup.map Subtype.val c).toWord := by
  induction c using Quot.inductionOn with | _ l => ?_
  refine WordIn.toWord_mk fun a ha ↦ ?_
  obtain ⟨b, -, rfl⟩ := List.mem_map.mp ha
  exact b.1.2

/-- A word is a word in one of the two alphabets, or it is a product of at least two syllables. -/
private lemma exists_syllables {S : Bool → Set Λ} (hS : ∀ x, ∃ i, x ∈ S i) (l : List (Λ × Bool)) :
    (∃ i, WordIn (S i) l) ∨ ∃ L : List (Bool × List (Λ × Bool)), 2 ≤ L.length ∧
      (L.map Prod.snd).flatten = l ∧ (L.IsChain fun a b ↦ a.1 ≠ b.1) ∧
      ∀ a ∈ L, WordIn (S a.1) a.2 ∧ ¬WordIn (S !a.1) a.2 := by
  induction l with
  | nil => exact .inl ⟨true, by simp [WordIn]⟩
  | cons x l ih =>
    have hcons {i} (h : WordIn (S i) l) (hx : x.1 ∈ S i) : WordIn (S i) (x :: l) := by
      simpa [WordIn, hx] using h
    have hsing {i} : WordIn (S i) [x] ↔ x.1 ∈ S i := by simp [WordIn]
    have hnot {i} (hx : x.1 ∉ S i) : x.1 ∈ S !i := by
      obtain ⟨j, hj⟩ := hS x.1
      obtain rfl | rfl := Bool.eq_or_eq_not j i
      · exact absurd hj hx
      · exact hj
    rcases ih with ⟨i, hi⟩ | ⟨L, hL, rfl, hc, hL'⟩
    · by_cases hx : x.1 ∈ S i
      · exact .inl ⟨i, hcons hi hx⟩
      by_cases hl : WordIn (S !i) l
      · exact .inl ⟨!i, hcons hl (hnot hx)⟩
      refine .inr ⟨[(!i, [x]), (i, l)], by simp, by simp, by simp, ?_⟩
      simp [hsing, hx, hnot hx, hi, hl]
    · obtain _ | ⟨⟨i, u⟩, L⟩ := L
      · simp at hL
      have hu := hL' (i, u) (by simp)
      by_cases hx : x.1 ∈ S i
      · refine .inr ⟨(i, x :: u) :: L, by simpa using hL, by simp, ?_, ?_⟩
        · rw [List.isChain_cons] at hc ⊢
          exact hc
        · intro a ha
          obtain rfl | ha := List.mem_cons.mp ha
          · refine ⟨fun a ha ↦ ?_, fun h ↦ hu.2 fun a ha ↦ h a (by simp [ha])⟩
            obtain rfl | ha := List.mem_cons.mp ha
            exacts [hx, hu.1 a ha]
          · exact hL' a (by simp [ha])
      · refine .inr ⟨(!i, [x]) :: (i, u) :: L, by simp, by simp, by simpa using hc, ?_⟩
        intro a ha
        obtain rfl | ha := List.mem_cons.mp ha
        · simp [hsing, hx, hnot hx]
        · exact hL' a ha

/-- Suppose that `w = v` in the amalgam and `v` is a word in one of the alphabets. Then `w = v`
already in one of the factors, or some syllable of `w` is equal to a word in the common letters. In
the second case `Bad` holds. -/
theorem bad_or_mem_normalClosure [DecidableEq Λ] {S : Bool → Set Λ} (hS : ∀ x, ∃ i, x ∈ S i)
    {𝓡 : Bool → Set (FreeGroup Λ)} (h𝓡 : ∀ i, ∀ r ∈ 𝓡 i, WordIn (S i) r.toWord)
    {Bad : List (Λ × Bool) → Prop} (hBad : ∀ {s l}, s <:+: l → Bad s → Bad l)
    (h₁ : ∀ i (u c : FreeGroup Λ), WordIn (S i) u.toWord → ¬WordIn (S !i) u.toWord →
      (∀ i, WordIn (S i) c.toWord) → u * c⁻¹ ∈ Subgroup.normalClosure (𝓡 i) → Bad u.toWord)
    (h₀ : ∀ i (c : FreeGroup Λ), (∀ i, WordIn (S i) c.toWord) →
      c ∈ Subgroup.normalClosure (𝓡 i) → c = 1)
    {w v : FreeGroup Λ} {j : Bool} (hv : WordIn (S j) v.toWord)
    (h : w * v⁻¹ ∈ Subgroup.normalClosure (⋃ i, 𝓡 i)) :
    Bad w.toWord ∨ ∃ i, WordIn (S i) w.toWord ∧ WordIn (S i) v.toWord ∧
      w * v⁻¹ ∈ Subgroup.normalClosure (𝓡 i) := by
  let C : Set Λ := ⋂ i, S i
  have hC {l : List (Λ × Bool)} (hl : WordIn C l) (i) : WordIn (S i) l := fun a ha ↦
    Set.mem_iInter.mp (hl a ha) i
  let φ (i : Bool) : FreeGroup C →* PresentedGroup (𝓡 i) :=
    (PresentedGroup.mk (𝓡 i)).comp (FreeGroup.map Subtype.val)
  have hφ (i) : Function.Injective (φ i) := by
    rw [injective_iff_map_eq_one]
    intro c hc
    refine FreeGroup.map_injective Subtype.val_injective ?_
    rw [_root_.map_one]
    exact h₀ i _ (hC (wordIn_map c)) (PresentedGroup.mk_eq_one_iff.mp hc)
  let Φ : FreeGroup Λ →* Monoid.PushoutI φ := FreeGroup.lift fun x ↦
    of (hS x).choose (PresentedGroup.of x)
  have hΦ₁ {i x} (hx : x ∈ S i) : Φ (.of x) = of i (PresentedGroup.of x) := by
    have hx' := (hS x).choose_spec
    simp only [Φ, FreeGroup.lift_apply_of]
    generalize (hS x).choose = k at *
    obtain rfl | hik := eq_or_ne k i
    · rfl
    have hxC : x ∈ C := by
      refine Set.mem_iInter.mpr fun j ↦ ?_
      obtain rfl | hj := eq_or_ne j i
      exacts [hx, (Bool.eq_not_of_ne hj).trans (Bool.eq_not_of_ne hik).symm ▸ hx']
    have key (i) : (PresentedGroup.of x : PresentedGroup (𝓡 i)) = φ i (.of ⟨x, hxC⟩) := by
      simp [φ, PresentedGroup.of]
    rw [key, key, of_apply_eq_base, of_apply_eq_base]
  have hΦ {i} {l : List (Λ × Bool)} (hl : WordIn (S i) l) :
      Φ (.mk l) = of i (PresentedGroup.mk (𝓡 i) (.mk l)) := by
    induction l with
    | nil => simp [← one_eq_mk]
    | cons a l ih =>
      have ha : Φ (.mk [a]) = of i (PresentedGroup.mk (𝓡 i) (.mk [a])) := by
        have := hΦ₁ (hl a (by simp))
        obtain ⟨x, _ | _⟩ := a
        · rw [show (FreeGroup.mk [(x, false)] : FreeGroup Λ) = (.of x)⁻¹ from rfl, _root_.map_inv,
            _root_.map_inv, _root_.map_inv, this]
          rfl
        · exact this
      rw [← List.singleton_append, ← mul_mk, _root_.map_mul, _root_.map_mul, _root_.map_mul, ha,
        ih fun b hb ↦ hl b (by simp [hb])]
  have hker : Φ w = Φ v := by
    rw [← mul_inv_eq_one, ← _root_.map_inv, ← _root_.map_mul]
    refine MonoidHom.mem_ker.mp (Subgroup.normalClosure_le_normal (N := Φ.ker) ?_ h)
    intro r hr
    obtain ⟨i, hr⟩ := Set.mem_iUnion.mp hr
    rw [SetLike.mem_coe, MonoidHom.mem_ker, ← r.mk_toWord, hΦ (h𝓡 i r hr), mk_toWord,
      PresentedGroup.one_of_mem hr, _root_.map_one]
  have hv' : Φ v = of j (PresentedGroup.mk (𝓡 j) v) := by
    have := hΦ hv; rwa [mk_toWord] at this
  -- a syllable in the amalgamated subgroup is bad
  have hsyl {i} {u : List (Λ × Bool)} (hu : u <:+: w.toWord) (h : WordIn (S i) u)
      (h' : ¬WordIn (S !i) u) (hφu : PresentedGroup.mk (𝓡 i) (.mk u) ∈ (φ i).range) :
      Bad w.toWord := by
    obtain ⟨c, hc⟩ := hφu
    have e : (FreeGroup.mk u).toWord = u := by
      rw [toWord_mk, (isReduced_toWord.infix hu).reduce_eq]
    refine hBad hu (e ▸ h₁ i (.mk u) (.map Subtype.val c) (e.symm ▸ h) (e.symm ▸ h')
      (hC (wordIn_map c)) ?_)
    rw [← PresentedGroup.mk_eq_one_iff, _root_.map_mul, _root_.map_inv, ← hc, mul_inv_eq_one]
    rfl
  rcases exists_syllables hS w.toWord with ⟨i, hi⟩ | ⟨L, hL, hw, hc, hL'⟩
  · -- `w` is a word in one alphabet
    have hw' : Φ w = of i (PresentedGroup.mk (𝓡 i) w) := by
      have := hΦ hi; rwa [mk_toWord] at this
    have hfin {i} (hw : WordIn (S i) w.toWord) (hv : WordIn (S i) v.toWord) :
        w * v⁻¹ ∈ Subgroup.normalClosure (𝓡 i) := by
      rw [← PresentedGroup.mk_eq_one_iff, _root_.map_mul, _root_.map_inv, mul_inv_eq_one]
      refine of_injective hφ i ?_
      have h₁ := hΦ hw
      have h₂ := hΦ hv
      rw [mk_toWord] at h₁ h₂
      rw [← h₁, ← h₂, hker]
    obtain rfl | hij := eq_or_ne i j
    · exact .inr ⟨i, hi, hv, hfin hi hv⟩
    have hj : j = !i := Bool.eq_not_of_ne hij.symm
    by_cases hw'' : WordIn (S j) w.toWord
    · exact .inr ⟨j, hw'', hv, hfin hw'' hv⟩
    refine .inl (hsyl List.infix_rfl hi (hj ▸ hw'') ?_)
    have hmem : Φ w ∈ (of (φ := φ) i).range ⊓ (of (φ := φ) j).range :=
      ⟨⟨_, hw'.symm⟩, ⟨_, (hker.trans hv').symm⟩⟩
    rw [inf_of_range_eq_base_range hφ hij] at hmem
    obtain ⟨c, hc⟩ := hmem
    refine ⟨c, of_injective hφ i ?_⟩
    rw [of_apply_eq_base, hc, hw', mk_toWord]
  · -- `w` has at least two syllables, so one of them is in the amalgamated subgroup
    left
    by_contra hnb
    have hinf {a} (ha : a ∈ L) : a.2 <:+: w.toWord := by
      rw [← hw]
      exact List.infix_of_mem_flatten (List.mem_map_of_mem ha)
    let L' : List (Σ i, PresentedGroup (𝓡 i)) := L.map fun a ↦ ⟨a.1, PresentedGroup.mk _ (.mk a.2)⟩
    have hprod : (L'.map fun l ↦ of (φ := φ) l.1 l.2).prod = Φ w := by
      rw [← w.mk_toWord, ← hw]
      simp only [L', List.map_map]
      clear hinf hw hc hL L'
      induction L with
      | nil => simp [← one_eq_mk]
      | cons a L ih =>
        rw [List.map_cons, List.prod_cons, ih fun b hb ↦ hL' b (by simp [hb]), List.map_cons,
          List.flatten_cons, ← mul_mk, _root_.map_mul, hΦ (hL' a (by simp)).1]
        rfl
    have := length_le_one_of_list_prod_mem_range hφ (L := L') (j := j)
      (by rw [List.isChain_map]; exact hc)
      (fun l hl ↦ by
        obtain ⟨a, ha, rfl⟩ := List.mem_map.mp hl
        exact fun h ↦ hnb (hsyl (hinf ha) (hL' a ha).1 (hL' a ha).2 h))
      ⟨_, by rw [hprod, hker, hv']⟩
    rw [List.length_map] at this
    omega

end Gersten
