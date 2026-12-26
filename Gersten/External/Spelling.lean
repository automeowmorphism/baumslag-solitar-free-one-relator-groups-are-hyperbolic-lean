module

public import Gersten.External
import Gersten.External.Amalgam
import Gersten.External.Cover
import Gersten.Relator

/-!
# Newman's spelling theorem

We follow McCool and Schupp, *On one relator groups and HNN extensions* (1973), Theorem 4. The proof
is by induction on the length of the relator. We lift words to an infinite cyclic cover of the rose
to which the relator lifts, and drop one letter `d` of the relator. The lifts of the relator are
shorter than the relator. We add them one at a time: each step is an amalgam over a free group.

The weights of the cover are chosen so that no letter of the relator needs exponent sum zero. This
replaces the embedding into a second one-relator group in the original proof.
-/

public section

open FreeGroup

namespace Gersten

open Cover

variable {ι : Type*} [DecidableEq ι]

/-- The conclusion of the spelling theorem for the relator `r ^ n`. The word `w` is equal to a word
`v` that omits a letter `x` of `w`. -/
private def Spelling (n : ℕ) (r : FreeGroup ι) : Prop :=
  ∀ (w v : FreeGroup ι) (x : ι), (∃ a ∈ w.toWord, a.1 = x) → (∀ a ∈ v.toWord, a.1 ≠ x) →
    w * v⁻¹ ∈ Subgroup.normalClosure {r ^ n} → HasPiece n r.toWord w.toWord

private lemma exists_mem_of_ne_one {w : FreeGroup ι} (hw : w ≠ 1) : ∃ a, a ∈ w.toWord :=
  List.exists_mem_of_ne_nil _ (toWord_eq_nil_iff.not.mpr hw)

private lemma eq_one_of_wordIn {S : Bool → Set ι} (hS : ∀ x, ∃ i, x ∉ S i) {c : FreeGroup ι}
    (hc : ∀ i, WordIn (S i) c.toWord) : c = 1 := by
  by_contra hne
  obtain ⟨a, ha⟩ := exists_mem_of_ne_one hne
  obtain ⟨i, hi⟩ := hS a.1
  exact hi (hc i a ha)

private lemma WordIn.pow {S : Set ι} {r : FreeGroup ι} (h : WordIn S r.toWord) (n : ℕ) :
    WordIn S (r ^ n).toWord := by
  induction n with
  | zero => simp [WordIn]
  | succ n ih => exact pow_succ r n ▸ ih.mul h

/-! ### The lifts of the relator -/

section Cover

variable {ω : ι → ℤ} {d : ι}

/-- The lift of an element of the free group that starts at height `h`, without the letter `d`. -/
private def liftElt (ω : ι → ℤ) (d : ι) (h : ℤ) (g : FreeGroup ι) : FreeGroup (ι × ℤ) :=
  .mk (coverLift ω d h g.toWord)

private lemma toWord_liftElt (hd : ω d ≠ 0) (h : ℤ) (g : FreeGroup ι) :
    (liftElt ω d h g).toWord = coverLift ω d h g.toWord := by
  rw [liftElt, toWord_mk, (isReduced_coverLift hd h isReduced_toWord).reduce_eq]

private lemma liftElt_mk (h : ℤ) (l : List (ι × Bool)) :
    liftElt ω d h (.mk l) = .mk (coverLift ω d h l) :=
  (height_coverLift_congr mk_toWord).2 h

private lemma height_mk (d : ι) (l : List (ι × Bool)) :
    height ω (FreeGroup.mk l).toWord = height ω l :=
  (height_coverLift_congr (d := d) mk_toWord).1

private lemma height_mul (x y : FreeGroup ι) (d : ι) :
    height ω (x * y).toWord = height ω x.toWord + height ω y.toWord := by
  rw [← height_append, ← height_mk d (_ ++ _), ← mul_mk, mk_toWord, mk_toWord]

omit [DecidableEq ι] in
private lemma height_flatten_replicate (l : List (ι × Bool)) (n : ℕ) :
    height ω (List.replicate n l).flatten = n * height ω l := by
  induction n with
  | zero => simp [height]
  | succ n ih => rw [List.replicate_succ, List.flatten_cons, height_append, ih]; push_cast; ring

private lemma liftElt_mul (h : ℤ) (x y : FreeGroup ι) :
    liftElt ω d h (x * y) = liftElt ω d h x * liftElt ω d (h + height ω x.toWord) y := by
  conv_lhs => rw [← x.mk_toWord, ← y.mk_toWord, mul_mk, liftElt_mk, coverLift_append, ← mul_mk]
  rfl

private lemma liftElt_inv (h : ℤ) (x : FreeGroup ι) :
    liftElt ω d (h + height ω x.toWord) x⁻¹ = (liftElt ω d h x)⁻¹ := by
  rw [liftElt, toWord_inv, coverLift_invRev, ← inv_mk]
  rfl

private lemma liftElt_one (h : ℤ) : liftElt ω d h 1 = 1 := by
  simp [liftElt, coverLift, ← one_eq_mk]

private lemma liftElt_mem {n : ℕ} {r : FreeGroup ι} (hr : height ω r.toWord = 0) {g : FreeGroup ι}
    (hg : g ∈ Subgroup.normalClosure {r ^ n}) : height ω g.toWord = 0 ∧ ∀ h, liftElt ω d h g ∈
      Subgroup.normalClosure (Set.range fun i ↦ liftElt ω d i r ^ n) := by
  set N := Subgroup.normalClosure (Set.range fun i ↦ liftElt ω d i r ^ n)
  have hinv (x : FreeGroup ι) : height ω x⁻¹.toWord = -height ω x.toWord := by
    rw [toWord_inv, height_invRev]
  let K : Subgroup (FreeGroup ι) :=
    { carrier := {g | height ω g.toWord = 0 ∧ ∀ h, liftElt ω d h g ∈ N}
      one_mem' := ⟨by simp [height], fun h ↦ by rw [liftElt_one]; exact one_mem N⟩
      mul_mem' := fun {x y} hx hy ↦ ⟨by rw [height_mul x y d, hx.1, hy.1, add_zero], fun h ↦ by
        rw [liftElt_mul]; exact mul_mem (hx.2 _) (hy.2 _)⟩
      inv_mem' := fun {x} hx ↦ ⟨by rw [hinv, hx.1, neg_zero], fun h ↦ by
        have := liftElt_inv (ω := ω) (d := d) h x
        rw [hx.1, add_zero] at this
        rw [this]
        exact inv_mem (hx.2 h)⟩ }
  have hK : K.Normal := ⟨fun g hg k ↦ by
    refine ⟨by rw [height_mul _ _ d, height_mul _ _ d, hinv, hg.1]; omega, fun h ↦ ?_⟩
    rw [liftElt_mul, liftElt_mul, height_mul _ _ d, hg.1, add_zero, liftElt_inv]
    exact Subgroup.normalClosure_normal.conj_mem _ (hg.2 _) _⟩
  refine Subgroup.normalClosure_le_normal (N := K) ?_ hg
  rw [Set.singleton_subset_iff]
  have hpow : r ^ n = .mk (List.replicate n r.toWord).flatten := by
    conv_lhs => rw [← r.mk_toWord, pow_mk]
  have hr' : height ω (r ^ n).toWord = 0 := by
    rw [hpow, height_mk d, height_flatten_replicate, hr, mul_zero]
  refine ⟨hr', fun h ↦ ?_⟩
  rw [hpow, liftElt_mk, coverLift_flatten_replicate hr, ← pow_mk]
  exact Subgroup.subset_normalClosure ⟨h, rfl⟩

/-- An element of the normal closure of all lifts is in the normal closure of finitely many. -/
private lemma exists_mem_normalClosure {G : Type*} [Group G] {R : ℤ → G} {g : G}
    (hg : g ∈ Subgroup.normalClosure (Set.range R)) :
    ∃ (a : ℤ) (k : ℕ), g ∈ Subgroup.normalClosure (R '' Set.Ico a (a + k)) := by
  let N (m : ℕ) : Subgroup G := Subgroup.normalClosure (R '' Set.Ico (-m : ℤ) (-m + (2 * m : ℕ)))
  have hN : Monotone N := fun m m' h ↦ Subgroup.normalClosure_mono <|
    Set.image_mono fun i hi ↦ ⟨by have := hi.1; omega, by have := hi.2; omega⟩
  have hle : Subgroup.normalClosure (Set.range R) ≤ ⨆ m, N m := by
    have hN' (m : ℕ) : (N m).Normal := Subgroup.normalClosure_normal
    have : (⨆ m, N m).Normal := inferInstance
    refine Subgroup.normalClosure_le_normal ?_
    rintro _ ⟨i, rfl⟩
    exact Subgroup.mem_iSup_of_mem (i.natAbs + 1)
      (Subgroup.subset_normalClosure ⟨i, ⟨by omega, by omega⟩, rfl⟩)
  obtain ⟨m, hm⟩ := (Subgroup.mem_iSup_of_directed hN.directed_le).mp (hle hg)
  exact ⟨_, _, hm⟩

/-- The spelling theorem for a finite set of consecutive lifts of the relator. The heights of the
letter `x₀` in `v` lie in an interval that is no longer than the range of its heights in a lift. -/
private lemma exists_hasPiece_lift {n : ℕ} (hn : 2 ≤ n) {r : FreeGroup ι} (hd : ω d ≠ 0) {x₀ : ι}
    (ih : ∀ i, Spelling n (liftElt ω d i r)) {μ M : ℤ}
    (hμ : ∃ a ∈ coverLift ω d 0 r.toWord, a.1 = (x₀, μ))
    (hM : ∃ a ∈ coverLift ω d 0 r.toWord, a.1 = (x₀, M))
    (hμM : ∀ j, (∃ a ∈ coverLift ω d 0 r.toWord, a.1 = (x₀, j)) → μ ≤ j ∧ j ≤ M) (a : ℤ) (k : ℕ)
    {w v : FreeGroup (ι × ℤ)} {y : ι × ℤ} (hw : ∃ e ∈ w.toWord, e.1 = y)
    (hv : ∀ e ∈ v.toWord, e.1 ≠ y)
    (hv' : ∃ p, ∀ e ∈ v.toWord, e.1.1 = x₀ → p ≤ e.1.2 ∧ e.1.2 ≤ p + (M - μ))
    (h : w * v⁻¹ ∈ Subgroup.normalClosure ((liftElt ω d · r ^ n) '' Set.Ico a (a + k))) :
    ∃ i ∈ Set.Ico a (a + k), HasPiece n (coverLift ω d i r.toWord) w.toWord := by
  induction k generalizing w v y with
  | zero =>
    simp only [Nat.cast_zero, add_zero, Set.Ico_self, Set.image_empty,
      Subgroup.normalClosure_empty, Subgroup.mem_bot, mul_inv_eq_one] at h
    obtain ⟨e, he, rfl⟩ := hw
    exact absurd rfl (hv e (h ▸ he))
  | succ k ihk =>
    set b := a + k with hb
    have hab : a + (k + 1 : ℕ) = b + 1 := by omega
    rw [hab] at h ⊢
    have hle (i j : ℤ) (h : ∃ e ∈ coverLift ω d i r.toWord, e.1 = (x₀, j)) :
        μ + i ≤ j ∧ j ≤ M + i := by
      have := hμM _ (mem_coverLift_iff.mp h)
      omega
    let S : Bool → Set (ι × ℤ) := fun c ↦
      cond c {e | e.1 = x₀ → e.2 ≤ M + b - 1} {e | e.1 = x₀ → μ + b ≤ e.2}
    let 𝓡 : Bool → Set (FreeGroup (ι × ℤ)) := fun c ↦
      cond c ((liftElt ω d · r ^ n) '' Set.Ico a b) {liftElt ω d b r ^ n}
    have hμM' : μ ≤ M := (hμM _ hμ).2
    have hset : (liftElt ω d · r ^ n) '' Set.Ico a (b + 1) ⊆ ⋃ i, 𝓡 i := by
      rintro _ ⟨i, hi, rfl⟩
      obtain rfl | hib := eq_or_ne i b
      · exact Set.mem_iUnion.mpr ⟨false, rfl⟩
      · exact Set.mem_iUnion.mpr ⟨true, i, ⟨hi.1, by have := hi.2; omega⟩, rfl⟩
    have hlift {i} {T : Set (ι × ℤ)} (hT : ∀ j, μ + i ≤ j → j ≤ M + i → (x₀, j) ∈ T)
        (hT' : ∀ e : ι × ℤ, e.1 ≠ x₀ → e ∈ T) : WordIn T (liftElt ω d i r ^ n).toWord := by
      refine WordIn.pow (fun e he ↦ ?_) n
      rw [toWord_liftElt hd] at he
      by_cases hx : e.1.1 = x₀
      · have := hle i e.1.2 ⟨e, he, Prod.ext hx rfl⟩
        rw [show e.1 = (x₀, e.1.2) from Prod.ext hx rfl]
        exact hT _ this.1 this.2
      · exact hT' _ hx
    have hcommon {c : FreeGroup (ι × ℤ)} (hc : ∀ i, WordIn (S i) c.toWord) (e) (he : e ∈ c.toWord)
        (hx : e.1.1 = x₀) : μ + b ≤ e.1.2 ∧ e.1.2 ≤ M + b - 1 :=
      ⟨hc false e he hx, hc true e he hx⟩
    have hvS : ∃ c, WordIn (S c) v.toWord := by
      obtain ⟨p, hp⟩ := hv'
      rcases le_or_gt (p + (M - μ)) (M + b - 1) with hle | hlt
      · exact ⟨true, fun e he hx ↦ (hp e he hx).2.trans hle⟩
      · exact ⟨false, fun e he hx ↦ le_trans (by omega) (hp e he hx).1⟩
    obtain ⟨c, hvc⟩ := hvS
    refine (bad_or_mem_normalClosure (S := S) (𝓡 := 𝓡)
      (Bad := fun l ↦ ∃ i ∈ Set.Ico a (b + 1), HasPiece n (coverLift ω d i r.toWord) l)
      ?_ ?_ ?_ ?_ ?_ hvc (Subgroup.normalClosure_mono hset h)).elim id ?_
    · rintro ⟨x, j⟩
      rcases le_total j (M + b - 1) with hj | hj
      · exact ⟨true, fun _ ↦ hj⟩
      · by_cases hj' : μ + b ≤ j
        · exact ⟨false, fun _ ↦ hj'⟩
        · exact ⟨true, fun _ ↦ by dsimp only; omega⟩
    · rintro (_ | _)
      · rintro _ rfl
        exact hlift (fun j h _ _ ↦ h) fun e he he' ↦ absurd he' he
      · rintro _ ⟨i, hi, rfl⟩
        have := hi.2
        exact hlift (fun j _ h _ ↦ by dsimp only; omega) fun e he he' ↦ absurd he' he
    · rintro s l hsl ⟨i, hi, h⟩
      exact ⟨i, hi, h.mono hsl⟩
    · -- a syllable that is equal to a word in the common letters
      intro i u c hu hu' hc huc
      obtain ⟨e, he, he'⟩ : ∃ e ∈ u.toWord, e.1 ∉ S !i := by
        by_contra! h
        exact hu' h
      have hec : ∀ f ∈ c.toWord, f.1 ≠ e.1 := fun f hf h ↦ he' (h ▸ hc _ f hf)
      obtain _ | _ := i
      · refine ⟨b, ⟨by omega, by omega⟩, ?_⟩
        have := ih b u c e.1 ⟨e, he, rfl⟩ hec huc
        rwa [toWord_liftElt hd] at this
      · obtain ⟨i, hi, h⟩ := ihk ⟨e, he, rfl⟩ hec ⟨μ + b, fun f hf hx ↦ by
          have := hcommon hc f hf hx
          omega⟩ huc
        exact ⟨i, ⟨hi.1, by have := hi.2; omega⟩, h⟩
    · -- the common letters generate a free group
      intro i c hc hc'
      by_contra hne
      obtain ⟨e, he⟩ := exists_mem_of_ne_one hne
      obtain _ | _ := i
      · have := ih b c 1 e.1 ⟨e, he, rfl⟩ (by simp)
          (by rwa [inv_one, mul_one])
        rw [toWord_liftElt hd] at this
        obtain ⟨f, hf, hf'⟩ := mem_coverLift_iff (h := b) (j := M + b) |>.mpr (by simpa using hM)
        obtain ⟨f', hf'', e'⟩ := this.exists_mem hn hf
        have := hcommon hc f' hf'' (by rw [e', hf'])
        rw [e', hf'] at this
        omega
      · obtain ⟨i, hi, this⟩ := ihk (v := 1) ⟨e, he, rfl⟩ (by simp) ⟨0, by simp⟩
          (by rwa [inv_one, mul_one])
        obtain ⟨f, hf, hf'⟩ := mem_coverLift_iff (h := i) (j := μ + i) |>.mpr (by simpa using hμ)
        obtain ⟨f', hf'', e'⟩ := this.exists_mem hn hf
        have := hcommon hc f' hf'' (by rw [e', hf'])
        rw [e', hf'] at this
        have := hi.2
        omega
    · rintro ⟨i, hwi, hvi, h⟩
      obtain _ | _ := i
      · have := ih b w v y hw hv h
        rw [toWord_liftElt hd] at this
        exact ⟨b, ⟨by omega, by omega⟩, this⟩
      · obtain ⟨i, hi, h⟩ := ihk hw hv hv' h
        exact ⟨i, ⟨hi.1, by have := hi.2; omega⟩, h⟩

/-- The induction step of the spelling theorem. -/
private lemma hasPiece_of_lift {n : ℕ} (hn : 2 ≤ n) {r : FreeGroup ι}
    (hr : IsCyclicallyReduced r.toWord) (hr0 : height ω r.toWord = 0) (hd : ω d ≠ 0) {x₀ : ι}
    (hx₀ : x₀ ≠ d) (hxr : ∃ a ∈ r.toWord, a.1 = x₀) (ih : ∀ i, Spelling n (liftElt ω d i r))
    {w v : FreeGroup ι} (h : w * v⁻¹ ∈ Subgroup.normalClosure {r ^ n}) {y : ι × ℤ}
    (hw : ∃ e ∈ coverLift ω d 0 w.toWord, e.1 = y) (hv : ∀ e ∈ coverLift ω d 0 v.toWord, e.1 ≠ y)
    (hv' : ∃ p, ∀ e ∈ coverLift ω d 0 v.toWord, e.1.1 = x₀ → e.1.2 = p) :
    HasPiece n r.toWord w.toWord := by
  -- the range of the heights of `x₀` in a lift of the relator
  let J : Set ℤ := {j | ∃ a ∈ coverLift ω d 0 r.toWord, a.1 = (x₀, j)}
  have hJ : J.Finite := ((coverLift ω d 0 r.toWord).map fun e ↦ e.1.2).finite_toSet.subset <| by
    rintro j ⟨a, ha, ha'⟩
    exact List.mem_map.mpr ⟨a, ha, by rw [ha']⟩
  have hJ' : J.Nonempty := exists_mem_coverLift 0 hx₀ hxr
  obtain ⟨μ, hμ, hμ'⟩ := Set.exists_min_image J id hJ hJ'
  obtain ⟨M, hM, hM'⟩ := Set.exists_max_image J id hJ hJ'
  have hh := (liftElt_mem (d := d) hr0 h).1
  have hmem := (liftElt_mem (d := d) hr0 h).2 0
  rw [height_mul _ _ d, toWord_inv, height_invRev] at hh
  have hh' : height ω w.toWord = height ω v.toWord := by omega
  rw [liftElt_mul, hh', liftElt_inv] at hmem
  obtain ⟨a, k, hak⟩ := exists_mem_normalClosure hmem
  obtain ⟨p, hp⟩ := hv'
  rw [← toWord_liftElt hd] at hw hv hp
  obtain ⟨i, -, hi⟩ := exists_hasPiece_lift hn hd ih hμ hM (fun j hj ↦ ⟨hμ' j hj, hM' j hj⟩) a k hw
    hv ⟨p, fun e he hx ↦ by have := hp e he hx; have : μ ≤ M := hμ' M hM; omega⟩ hak
  rw [toWord_liftElt hd] at hi
  exact hasPiece_of_coverLift hd hr hr0 isReduced_toWord hi

end Cover

/-! ### Letters outside the relator -/

/-- If the relator is a word in `T`, the group is a free product. -/
private lemma hasPiece_or_eq {n : ℕ} {r : FreeGroup ι} {T : Set ι} (hr : WordIn T r.toWord)
    (H : ∀ u : FreeGroup ι, WordIn T u.toWord → u ≠ 1 → u ∈ Subgroup.normalClosure {r ^ n} →
      HasPiece n r.toWord u.toWord) {w v : FreeGroup ι}
    (hv : WordIn T v.toWord ∨ WordIn Tᶜ v.toWord)
    (h : w * v⁻¹ ∈ Subgroup.normalClosure {r ^ n}) : HasPiece n r.toWord w.toWord ∨
      (WordIn T w.toWord ∧ WordIn T v.toWord ∧ w * v⁻¹ ∈ Subgroup.normalClosure {r ^ n}) ∨
        w = v := by
  let S : Bool → Set ι := fun c ↦ cond c T Tᶜ
  let 𝓡 : Bool → Set (FreeGroup ι) := fun c ↦ cond c {r ^ n} ∅
  obtain ⟨j, hj⟩ : ∃ j, WordIn (S j) v.toWord := hv.elim (⟨true, ·⟩) (⟨false, ·⟩)
  have hone {c : FreeGroup ι} (hc : ∀ i, WordIn (S i) c.toWord) : c = 1 :=
    eq_one_of_wordIn (fun x ↦ by
      by_cases hx : x ∈ T
      exacts [⟨false, fun h ↦ h hx⟩, ⟨true, hx⟩]) hc
  refine (bad_or_mem_normalClosure (S := S) (𝓡 := 𝓡) (Bad := HasPiece n r.toWord) ?_ ?_
    (fun hsl h ↦ h.mono hsl) ?_ (fun _ _ hc _ ↦ hone hc) hj
    (Subgroup.normalClosure_mono (Set.subset_iUnion 𝓡 true) h)).imp_right ?_
  · intro x
    by_cases hx : x ∈ T
    exacts [⟨true, hx⟩, ⟨false, hx⟩]
  · rintro (_ | _) _ h
    · exact h.elim
    · obtain rfl := h
      exact hr.pow n
  · intro i u c hu hu' hc h
    obtain rfl := hone hc
    rw [inv_one, mul_one] at h
    have hu1 : u ≠ 1 := by rintro rfl; exact hu' (by simp [WordIn])
    obtain _ | _ := i
    · exact absurd (by simpa [𝓡] using h) hu1
    · exact H u hu hu1 h
  · rintro ⟨_ | _, h₁, h₂, h⟩
    · exact .inr (by simpa [𝓡, mul_inv_eq_one] using h)
    · exact .inl ⟨h₁, h₂, h⟩

/-- It is enough to prove the spelling theorem for the letters of the relator. -/
private lemma spelling_of_mem {n : ℕ} {r : FreeGroup ι}
    (H : ∀ (w v : FreeGroup ι) (x : ι), (∃ a ∈ r.toWord, a.1 = x) → (∃ a ∈ w.toWord, a.1 = x) →
      (∀ a ∈ v.toWord, a.1 ≠ x) → w * v⁻¹ ∈ Subgroup.normalClosure {r ^ n} →
        HasPiece n r.toWord w.toWord) : Spelling n r := by
  intro w v x hw hv h
  by_cases hx : ∃ a ∈ r.toWord, a.1 = x
  · exact H w v x hx hw hv h
  obtain ⟨a, ha, hax⟩ := hw
  refine (hasPiece_or_eq (T := {x}ᶜ) (fun a ha h ↦ hx ⟨a, ha, h⟩) ?_ (.inl hv) h).elim id ?_
  · intro u _ hu1 hu
    by_cases hur : ∃ b ∈ u.toWord, ∃ a ∈ r.toWord, a.1 = b.1
    · obtain ⟨b, hb, har⟩ := hur
      exact H u 1 b.1 har ⟨b, hb, rfl⟩ (by simp) (by simpa using hu)
    -- the map that kills the letters of the relator fixes `u`
    replace hur : ∀ b ∈ u.toWord, ¬∃ a ∈ r.toWord, a.1 = b.1 := fun b hb h ↦ hur ⟨b, hb, h⟩
    refine absurd ?_ hu1
    let f : FreeGroup ι →* FreeGroup ι :=
      FreeGroup.lift fun y ↦ if ∃ a ∈ r.toWord, a.1 = y then 1 else .of y
    have hf₁ (l : List (ι × Bool)) (hl : ∀ b ∈ l, ∃ a ∈ r.toWord, a.1 = b.1) : f (.mk l) = 1 := by
      rw [FreeGroup.lift_mk]
      refine List.prod_eq_one fun g hg ↦ ?_
      obtain ⟨⟨y, c⟩, hb, rfl⟩ := List.mem_map.mp hg
      have := hl _ hb
      cases c <;> simp [this]
    have hf₂ (l : List (ι × Bool)) (hl : ∀ b ∈ l, ¬∃ a ∈ r.toWord, a.1 = b.1) :
        f (.mk l) = .mk l := by
      induction l with
      | nil => simp [← one_eq_mk]
      | cons b l ih =>
        have hb : ¬∃ a ∈ r.toWord, a.1 = b.1 := hl b (by simp)
        rw [← List.singleton_append, ← mul_mk, _root_.map_mul,
          ih fun c hc ↦ hl c (by simp [hc])]
        congr 1
        obtain ⟨y, _ | _⟩ := b <;> simp only [f, FreeGroup.lift_mk, List.map_cons, List.map_nil,
          List.prod_singleton, Bool.cond_true, Bool.cond_false, ite_eq_right hb] <;> rfl
    have h₁ : f u = 1 := by
      refine MonoidHom.mem_ker.mp (Subgroup.normalClosure_le_normal (N := f.ker) ?_ hu)
      rw [Set.singleton_subset_iff, SetLike.mem_coe, MonoidHom.mem_ker, _root_.map_pow,
        ← r.mk_toWord, hf₁ _ fun b hb ↦ ⟨b, hb, rfl⟩, one_pow]
    rw [← h₁, ← u.mk_toWord, hf₂ _ hur, mk_toWord]
  · rintro (⟨h', -⟩ | rfl)
    · exact absurd hax (h' a ha)
    · exact absurd hax (hv a ha)

/-! ### Relators in one letter -/

omit [DecidableEq ι] in
private lemma exists_eq_replicate {l : List (ι × Bool)} {x : ι} (hl : IsReduced l)
    (hx : ∀ a ∈ l, a.1 = x) : ∃ k b, l = List.replicate k (x, b) := by
  induction l with
  | nil => exact ⟨0, true, rfl⟩
  | cons a l ih =>
    obtain ⟨k, b, rfl⟩ := ih hl.of_cons fun a ha ↦ hx a (by simp [ha])
    obtain ⟨y, c⟩ := a
    obtain rfl : y = x := hx _ List.mem_cons_self
    obtain _ | k := k
    · exact ⟨1, c, rfl⟩
    · obtain rfl : c = b := (List.isChain_cons_cons.mp hl).1 rfl
      exact ⟨k + 2, c, rfl⟩

private lemma hasPiece_of_single {n : ℕ} (hn : 2 ≤ n) {r u : FreeGroup ι} {x : ι} (hr1 : r ≠ 1)
    (hr : ∀ a ∈ r.toWord, a.1 = x) (hu : ∀ a ∈ u.toWord, a.1 = x) (hu1 : u ≠ 1)
    (h : u ∈ Subgroup.normalClosure {r ^ n}) : HasPiece n r.toWord u.toWord := by
  obtain ⟨m, b, hm⟩ := exists_eq_replicate isReduced_toWord hr
  obtain ⟨k, c, hk⟩ := exists_eq_replicate isReduced_toWord hu
  have hm0 : 0 < m := Nat.pos_of_ne_zero fun h ↦ hr1 (toWord_eq_nil_iff.mp (by simp [hm, h]))
  have hk0 : 0 < k := Nat.pos_of_ne_zero fun h ↦ hu1 (toWord_eq_nil_iff.mp (by simp [hk, h]))
  -- compare exponent sums
  let f : FreeGroup ι →* Multiplicative ℤ := FreeGroup.lift fun _ ↦ .ofAdd 1
  have hf (k : ℕ) (c : Bool) :
      f (.mk (List.replicate k (x, c))) = .ofAdd (cond c (k : ℤ) (-k)) := by
    cases c <;> simp [f, FreeGroup.lift_mk, ← ofAdd_nsmul]
  have hdvd : ((n * m : ℕ) : ℤ) ∣ k := by
    let K : Subgroup (Multiplicative ℤ) := Subgroup.zpowers (.ofAdd ((n * m : ℕ) : ℤ))
    have hmem : u ∈ K.comap f := by
      refine Subgroup.normalClosure_le_normal (N := K.comap f) ?_ h
      rw [Set.singleton_subset_iff, SetLike.mem_coe, Subgroup.mem_comap, _root_.map_pow,
        ← r.mk_toWord, hm, hf]
      cases b
      · exact ⟨-1, by simp [← ofAdd_nsmul, ← ofAdd_neg]⟩
      · exact ⟨1, by simp [← ofAdd_nsmul]⟩
    rw [Subgroup.mem_comap, ← u.mk_toWord, hk, hf] at hmem
    obtain ⟨z, hz⟩ := hmem
    have hz : z * ((n * m : ℕ) : ℤ) = cond c (k : ℤ) (-k) := by
      simpa [← ofAdd_zsmul] using congrArg Multiplicative.toAdd hz
    cases c
    · exact (dvd_neg).mp ⟨z, by rw [mul_comm, hz]; rfl⟩
    · exact ⟨z, by rw [mul_comm, hz]; rfl⟩
  have hle : n * m ≤ k := Nat.le_of_dvd hk0 (by exact_mod_cast hdvd)
  have hlt : (n - 1) * m < k := lt_of_lt_of_le (Nat.mul_lt_mul_of_pos_right (by omega) hm0) hle
  have hinfix (c : Bool) : List.replicate k (x, c) <:+: List.replicate (k * m) (x, c) :=
    ⟨[], List.replicate (k * m - k) (x, c), by
      rw [List.nil_append, List.replicate_append_replicate,
        Nat.add_sub_of_le (Nat.le_mul_of_pos_right k hm0)]⟩
  refine ⟨u.toWord, k, List.infix_rfl, ?_, by simpa [hm, hk] using hlt⟩
  obtain rfl | hbc := eq_or_ne c b
  · left
    rw [hm, hk, List.flatten_replicate_replicate]
    exact hinfix c
  · right
    rw [hm, hk, invRev, List.map_replicate, List.reverse_replicate,
      List.flatten_replicate_replicate, ← Bool.eq_not_of_ne hbc]
    exact hinfix c

/-! ### The theorem -/

omit [DecidableEq ι] in
private lemma height_linear (ω₁ ω₂ : ι → ℤ) (s t : ℤ) (l : List (ι × Bool)) :
    height (fun y ↦ s * ω₁ y + t * ω₂ y) l = s * height ω₁ l + t * height ω₂ l := by
  induction l with
  | nil => simp [height]
  | cons a l ih =>
    have h (ω : ι → ℤ) : height ω (a :: l) = Cover.step ω a + height ω l := by simp [height]
    rw [h, h, h, ih]
    obtain ⟨y, _ | _⟩ := a <;> simp only [Cover.step, Bool.cond_true, Bool.cond_false] <;> ring

private theorem spelling {n : ℕ} (hn : 2 ≤ n) (L : ℕ) : ∀ (ι : Type) [DecidableEq ι]
    (r : FreeGroup ι), IsCyclicallyReduced r.toWord → r ≠ 1 → r.norm = L → Spelling n r := by
  induction L using Nat.strong_induction_on with | _ L ih => ?_
  rintro ι _ r hr hr1 rfl
  refine spelling_of_mem fun w v x hxr hxw hxv h ↦ ?_
  by_cases hb : ∃ a ∈ r.toWord, a.1 ≠ x
  swap
  · -- the relator is a power of `x`
    push Not at hb
    refine (hasPiece_or_eq (T := {x}) hb (fun u ↦ hasPiece_of_single hn hr1 hb) (.inr hxv) h).elim
      id ?_
    rintro (⟨hw, hv, h⟩ | rfl)
    · obtain rfl : v = 1 := by
        by_contra hv1
        obtain ⟨a, ha⟩ := exists_mem_of_ne_one hv1
        exact hxv a ha (hv a ha)
      obtain ⟨a, ha, -⟩ := hxw
      refine hasPiece_of_single hn hr1 hb hw ?_ (by simpa using h)
      rintro rfl
      simp at ha
    · obtain ⟨a, ha, hax⟩ := hxw
      exact absurd hax (hxv a ha)
  obtain ⟨⟨b, c⟩, hbr, hbx : b ≠ x⟩ := hb
  have hbr : ∃ a ∈ r.toWord, a.1 = b := ⟨_, hbr, rfl⟩
  -- the lifts of the relator are shorter
  have hlift {ω : ι → ℤ} {d x₀ : ι} (hd : ω d ≠ 0) (hr0 : height ω r.toWord = 0)
      (hdr : ∃ a ∈ r.toWord, a.1 = d) (hx₀ : x₀ ≠ d) (hx₀r : ∃ a ∈ r.toWord, a.1 = x₀) (i : ℤ) :
      Spelling n (liftElt ω d i r) := by
    refine ih _ ?_ (ι × ℤ) _ ?_ ?_ rfl
    · obtain ⟨a, ha, had⟩ := hdr
      rw [FreeGroup.norm, FreeGroup.norm, toWord_liftElt hd, length_coverLift,
        List.countP_lt_length_iff]
      exact ⟨a, ha, by simpa using had⟩
    · rw [toWord_liftElt hd]
      exact isCyclicallyReduced_coverLift hd i hr hr0
    · obtain ⟨j, a, ha, -⟩ := exists_mem_coverLift (ω := ω) i hx₀ hx₀r
      refine toWord_eq_nil_iff.not.mp ?_
      rw [toWord_liftElt hd]
      exact List.ne_nil_of_mem ha
  by_cases hσ : height (Pi.single x 1) r.toWord = 0
  · -- drop the letter `x`, whose exponent sum is zero
    have hd : (Pi.single x 1 : ι → ℤ) x ≠ 0 := by simp
    have hω (y) (hy : y ≠ x) : (Pi.single x 1 : ι → ℤ) y = 0 := Pi.single_eq_of_ne hy _
    have hv0 : height (Pi.single x 1) v.toWord = 0 := by
      refine List.sum_eq_zero fun s hs ↦ ?_
      obtain ⟨⟨y, _ | _⟩, ha, rfl⟩ := List.mem_map.mp hs <;> simp [Cover.step, hω y (hxv _ ha)]
    have hw0 : height (Pi.single x 1) w.toWord = 0 := by
      have := (liftElt_mem (d := x) hσ h).1
      rwa [height_mul _ _ x, toWord_inv, height_invRev, hv0, neg_zero, add_zero] at this
    obtain ⟨e, he, he0⟩ := exists_height_ne hd hω isReduced_toWord hw0 0 hxw
    refine hasPiece_of_lift hn hr hσ hd hbx hbr (hlift hd hσ hxr hbx hbr) h ⟨e, he, rfl⟩
      (fun f hf hfe ↦ he0 ?_) ⟨0, fun f hf _ ↦ height_eq_of_mem hω hxv hf⟩
    rw [← hfe]
    exact height_eq_of_mem hω hxv hf
  · -- drop another letter `b` of the relator
    let ω : ι → ℤ := fun y ↦ height (Pi.single x 1) r.toWord * (Pi.single b 1 : ι → ℤ) y +
      -height (Pi.single b 1) r.toWord * (Pi.single x 1 : ι → ℤ) y
    have hd : ω b ≠ 0 := by simpa [ω, hbx] using hσ
    have hr0 : height ω r.toWord = 0 := by rw [height_linear]; ring
    obtain ⟨j, hj⟩ := exists_mem_coverLift (ω := ω) 0 hbx.symm hxw
    have hv' : ∀ e ∈ coverLift ω b 0 v.toWord, e.1.1 ≠ x := fun e he hex ↦ by
      obtain ⟨a, ha, ha'⟩ := (mem_of_mem_coverLift he).1
      exact hxv a ha (ha'.trans hex)
    exact hasPiece_of_lift hn hr hr0 hd hbx.symm hxr (hlift hd hr0 hbr hbx.symm hxr) h hj
      (fun e he h ↦ hv' e he (by rw [h])) ⟨0, fun e he h ↦ absurd h (hv' e he)⟩

/-- The form of the spelling theorem that compares two words. If `v` is equal to a
word `u` that omits a letter `x` of `v`, then `v` contains more than `n - 1` periods of a cyclic
conjugate of `w ^ n` or its inverse. -/
theorem exists_isPieceOf {ι : Type} [DecidableEq ι] {w : FreeGroup ι} {n : ℕ} (hn : 2 ≤ n)
    (hw1 : w ≠ 1) (hw : IsCyclicallyReduced w.toWord) {v u : FreeGroup ι} {x : ι}
    (hv : ∃ a ∈ v.toWord, a.1 = x) (hu : ∀ a ∈ u.toWord, a.1 ≠ x)
    (h : v * u⁻¹ ∈ Subgroup.normalClosure {w ^ n}) :
    ∃ s, s <:+: v.toWord ∧ IsPieceOf s (w ^ n) ∧ (n - 1) * w.norm < s.length := by
  obtain ⟨s, N, hsv, hs, hlen⟩ := spelling hn _ ι w hw hw1 rfl v u x hv hu h
  have hpos : 0 < w.toWord.length := List.length_pos_of_ne_nil (toWord_eq_nil_iff.not.mpr hw1)
  have hle : (s.take (n * w.toWord.length)).length ≤ n * w.toWord.length := by simp
  refine ⟨s.take (n * w.toWord.length), (List.take_prefix _ s).isInfix.trans hsv, ?_, ?_⟩
  · rcases hs with hs | hs
    · obtain ⟨c, hc, hc'⟩ := exists_isRotated ((List.take_prefix _ s).isInfix.trans hs) hle
      exact ⟨c, .inl (by rwa [toWord_pow hw]), hc'⟩
    · obtain ⟨c, hc, hc'⟩ := exists_isRotated (m := n)
        ((List.take_prefix (n * w.toWord.length) s).isInfix.trans hs) (by rwa [invRev_length])
      refine ⟨c, .inr ?_, hc'⟩
      rwa [toWord_inv, toWord_pow hw, invRev, List.map_flatten, List.reverse_flatten,
        List.map_replicate, List.map_replicate, List.reverse_replicate]
  · rw [List.length_take, lt_min_iff]
    exact ⟨Nat.mul_lt_mul_of_pos_right (by omega) hpos, hlen⟩

/-- Newman's spelling theorem. -/
theorem spellingTheorem : SpellingTheorem := by
  intro ι _ w n hn hw1 hw v hv hv1
  obtain ⟨a, ha⟩ := exists_mem_of_ne_one hv1
  exact exists_isPieceOf hn hw1 hw (u := 1) ⟨a, ha, rfl⟩ (by simp) (by simpa using hv)

/-- More than `n - 1` periods are more than half of the relator. -/
lemma norm_pow_lt {ι : Type*} [DecidableEq ι] {w : FreeGroup ι} {n l : ℕ} (hn : 2 ≤ n)
    (hw : IsCyclicallyReduced w.toWord) (h : (n - 1) * w.norm < l) : (w ^ n).norm < 2 * l := by
  rw [norm_pow hw]
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hn
  rw [show 2 + k - 1 = k + 1 by omega] at h
  nlinarith

end Gersten
