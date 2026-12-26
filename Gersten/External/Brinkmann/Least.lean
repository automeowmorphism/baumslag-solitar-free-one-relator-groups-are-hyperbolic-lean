module

public import Gersten.External.Brinkmann.Matrix
public import Gersten.External.Brinkmann.Valence
import Mathlib.Algebra.BigOperators.Field
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.Archimedean.Real.Basic
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Fintype.Sigma
import Mathlib.Data.Finset.Max
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# The least factor

There is a least factor `L` for the automorphism `α`. It is attained by a tree with an irreducible
matrix.

That a least factor gives a train track map is an idea of Bestvina and Handel, *Train tracks and
automorphisms of free groups*.
-/

@[expose] public section

namespace Gersten.Brinkmann

variable {F ι : Type*} [Group F] {α : MulAut F} {N : ι → ι → ℕ} {L : ℝ} {w : ι → ℝ}

/-- The matrix `N` comes from a tree and a map. -/
def RepMatrix (α : MulAut F) (N : ι → ι → ℕ) : Prop :=
  ∃ (V : Type) (_ : MulAction F V) (d : V → V → ℕ) (n : ι → V → V → ℕ) (h : V → V),
    Nonempty V ∧ IsRep α d n N h

/-- Some tree with `m` types has factor `L`. -/
def HasFactor (α : MulAut F) (L : ℝ) (m : ℕ) : Prop :=
  ∃ (N : Fin m → Fin m → ℕ) (w : Fin m → ℝ), RepMatrix α N ∧ IsFactor N L w

/-- The same with weights for the columns. -/
def HasCofactor (α : MulAut F) (L : ℝ) (m : ℕ) : Prop :=
  ∃ (N : Fin m → Fin m → ℕ) (w : Fin m → ℝ), RepMatrix α N ∧ IsFactor (fun i j ↦ N j i) L w

lemma RepMatrix.nonempty (h : RepMatrix α N) : Nonempty ι := by
  obtain ⟨V, _, d, n, h, ⟨v⟩, hR⟩ := h
  obtain ⟨-, i, -⟩ := hR.moves v
  exact ⟨i⟩

lemma RepMatrix.reindex {κ : Type*} (e : κ ≃ ι) (h : RepMatrix α N) :
    RepMatrix α fun i j ↦ N (e i) (e j) := by
  obtain ⟨V, _, d, n, h, hV, hR⟩ := h
  refine ⟨V, _, d, fun i ↦ n (e i), h, hV, hR.dist, hR.action, fun i ↦ hR.count _,
    fun x y i j h1 h2 h3 ↦ e.injective (hR.disjoint x y _ _ h1 h2 h3), fun i ↦ hR.orbit _,
    fun i ↦ hR.exists_edge _, hR.smul, fun x y h1 h2 i ↦ hR.zero x y h1 (fun j ↦ ?_) _,
    fun _ _ ↦ hR.matrix _ _, fun v ↦ ?_⟩
  · simpa using h2 (e.symm j)
  · obtain ⟨γ, i, hi⟩ := hR.moves v
    exact ⟨γ, e.symm i, by simpa using hi⟩

variable [Fintype ι]

lemma IsFactor.reindex {κ : Type*} [Fintype κ] (e : κ ≃ ι) (hw : IsFactor N L w) :
    IsFactor (fun i j ↦ N (e i) (e j)) L fun i ↦ w (e i) :=
  ⟨fun _ ↦ hw.1 _, fun j ↦ (e.sum_comp fun i ↦ w i * (N i (e j) : ℝ)).trans_le (hw.2 _)⟩

lemma hasFactor_of (h : RepMatrix α N) (hw : IsFactor N L w) : HasFactor α L (Fintype.card ι) :=
  ⟨_, _, h.reindex (Fintype.equivFin ι).symm, hw.reindex _⟩

lemma hasCofactor_of (h : RepMatrix α N) (hw : IsFactor (fun i j ↦ N j i) L w) :
    HasCofactor α L (Fintype.card ι) :=
  ⟨_, _, h.reindex (Fintype.equivFin ι).symm, hw.reindex _⟩

lemma sum_subtype_le {P : Set ι} [Fintype P] {f : ι → ℝ} (hf : ∀ i, 0 ≤ f i) :
    ∑ i : P, f i ≤ ∑ i, f i :=
  (Finset.sum_map Finset.univ (Function.Embedding.subtype (· ∈ P)) f).symm.trans_le
    (Finset.sum_le_univ_sum_of_nonneg hf)

lemma IsFactor.restrict (hw : IsFactor N L w) {P : Set ι} [Fintype P] {N' : P → P → ℕ}
    (h : ∀ i j, N' i j ≤ N i j) : IsFactor N' L fun i : P ↦ w i :=
  ⟨fun i ↦ hw.1 i, fun j ↦ ((Finset.sum_le_sum fun i _ ↦ mul_le_mul_of_nonneg_left
    (Nat.cast_le.mpr (h i j)) (hw.1 i).le).trans (sum_subtype_le (f := fun i ↦ w i * (N i j : ℝ))
      fun i ↦ mul_nonneg (hw.1 i).le (Nat.cast_nonneg _))).trans (hw.2 j)⟩

section Rep

variable {V : Type} [MulAction F V] {d : V → V → ℕ} {n : ι → V → V → ℕ} {h : V → V}

lemma IsRep.exists_hasFactor_of_not_isEssential (hR : IsRep α d n N h) (hV : Nonempty V)
    (hw : IsFactor N L w) {i : ι} (hi : ¬IsEssential F n i) :
    ∃ m < Fintype.card ι, HasFactor α L m := by
  classical
  obtain ⟨P, N', h', h1, h2, h3⟩ := hR.exists_of_not_isEssential hi
  exact ⟨_, Fintype.card_subtype_lt h1, hasFactor_of ⟨V, _, d, _, h', hV, h2⟩ (hw.restrict h3)⟩

lemma IsRep.exists_hasCofactor_of_not_isEssential (hR : IsRep α d n N h) (hV : Nonempty V)
    (hw : IsFactor (fun i j ↦ N j i) L w) {i : ι} (hi : ¬IsEssential F n i) :
    ∃ m < Fintype.card ι, HasCofactor α L m := by
  classical
  obtain ⟨P, N', h', h1, h2, h3⟩ := hR.exists_of_not_isEssential hi
  exact ⟨_, Fintype.card_subtype_lt h1,
    hasCofactor_of ⟨V, _, d, _, h', hV, h2⟩ (hw.restrict fun i j ↦ h3 j i)⟩

/-- A tree with the least number of types has an irreducible matrix. -/
lemma IsRep.irreducible (hR : IsRep α d n N h) (hV : Nonempty V) (hw : IsFactor N L w)
    (hmin : ∀ m < Fintype.card ι, ¬HasFactor α L m) :
    (∀ i, IsEssential F n i) ∧
      ∀ P : Finset ι, P.Nonempty → (∃ j, j ∉ P) → ∃ i ∈ P, ∃ j ∉ P, N i j ≠ 0 := by
  classical
  have h1 (i : ι) : IsEssential F n i := by
    by_contra hi
    obtain ⟨m, h1, h2⟩ := hR.exists_hasFactor_of_not_isEssential hV hw hi
    exact hmin m h1 h2
  refine ⟨h1, fun P ⟨i, hi⟩ ⟨j, hj⟩ ↦ ?_⟩
  by_contra! h2
  have h3 := hR.restrict (P : Set ι) (fun i hi j hj ↦ h2 i hi j hj) ⟨i, hi, h1 i⟩
  exact hmin _ (Fintype.card_subtype_lt (p := (· ∈ (P : Set ι))) hj)
    (hasFactor_of ⟨V, _, d, _, h, hV, h3⟩ (hw.restrict fun _ _ ↦ le_rfl))

end Rep

section FreeGroup

variable {k : ℕ} {α : MulAut (FreeGroup (Fin k))}

lemma IsFactor.merge {e₁ e₂ : ι} [Fintype ({e₂}ᶜ : Set ι)]
    (hw : IsFactor (fun i j ↦ N j i) L w) (h12 : w e₁ ≤ w e₂)
    {N' : ({e₂}ᶜ : Set ι) → ({e₂}ᶜ : Set ι) → ℕ}
    (h : ∀ i j, N' i j ≤ N i j + N i e₂ ∧ ((j : ι) ≠ e₁ → N' i j ≤ N i j)) :
    IsFactor (fun i j ↦ N' j i) L fun i : ({e₂}ᶜ : Set ι) ↦ w i := by
  classical
  refine ⟨fun i ↦ hw.1 i, fun j ↦ ?_⟩
  let f (i : ι) : ℝ := w i * N j i + if i = e₁ then w e₁ * N j e₂ else 0
  have h1 : ∑ i : ({e₂}ᶜ : Set ι), w i * (N' j i : ℝ) ≤ ∑ i : ({e₂}ᶜ : Set ι), f i := by
    refine Finset.sum_le_sum fun i _ ↦ ?_
    by_cases hi : (i : ι) = e₁
    · have h2 : (N' j i : ℝ) ≤ N j i + N j e₂ := by exact_mod_cast (h j i).1
      simp only [f, hi, ite_true]
      rw [← mul_add]
      rw [hi] at h2
      exact mul_le_mul_of_nonneg_left h2 (hw.1 _).le
    · simp only [f, hi, ite_false, add_zero]
      exact mul_le_mul_of_nonneg_left (Nat.cast_le.mpr ((h j i).2 hi)) (hw.1 _).le
  have h2 : ∑ i : ({e₂}ᶜ : Set ι), f i = ∑ i ∈ Finset.univ.erase e₂, f i :=
    (Finset.sum_subtype (Finset.univ.erase e₂) (fun x ↦ by simp) f).symm
  have h3 : ∑ i ∈ Finset.univ.erase e₂, f i ≤
      ∑ i ∈ Finset.univ.erase e₂, w i * (N j i : ℝ) + w e₁ * N j e₂ := by
    simp only [f, Finset.sum_add_distrib, Finset.sum_ite_eq']
    have : 0 ≤ w e₁ * (N j e₂ : ℝ) := mul_nonneg (hw.1 _).le (Nat.cast_nonneg _)
    split_ifs <;> linarith
  have h4 := Finset.sum_erase_add Finset.univ (fun i ↦ w i * (N j i : ℝ)) (Finset.mem_univ e₂)
  have h5 := mul_le_mul_of_nonneg_right h12 (Nat.cast_nonneg (α := ℝ) (N j e₂))
  have h6 := hw.2 j
  beta_reduce at h4 h6
  linarith

/-- We can bound the number of types. -/
lemma HasCofactor.exists_le (hk : 2 ≤ k) {m : ℕ} (h : HasCofactor α L m) :
    ∃ m ≤ 3 * k - 3, HasCofactor α L m := by
  classical
  have hex : ∃ m, HasCofactor α L m := ⟨m, h⟩
  refine ⟨Nat.find hex, ?_, Nat.find_spec hex⟩
  have hmin (m : ℕ) (hm : m < Nat.find hex) := Nat.find_min hex hm
  obtain ⟨N, w, ⟨V, _, d, n, h, hV, hR⟩, hw⟩ := Nat.find_spec hex
  by_contra! hlt
  have hess (i : Fin (Nat.find hex)) : IsEssential (FreeGroup (Fin k)) n i := by
    by_contra hi
    obtain ⟨m, h1, h2⟩ := hR.exists_hasCofactor_of_not_isEssential hV hw hi
    exact hmin m (by simpa using h1) h2
  obtain ⟨e₁, e₂, -, h1, h2⟩ := hR.exists_canMerge hV hess (by rw [Fintype.card_fin]; omega)
    (by rwa [Fintype.card_fin])
  have key {e₁ e₂} (h12 : w e₁ ≤ w e₂) (h1 : CanMerge α d n N e₁ e₂) : False := by
    obtain ⟨N', h', h3, h4⟩ := h1
    have h5 := Fintype.card_subtype_lt (p := (· ∈ ({e₂}ᶜ : Set (Fin (Nat.find hex))))) (x := e₂)
      (by simp)
    rw [Fintype.card_fin] at h5
    exact hmin _ h5 (hasCofactor_of ⟨V, _, d, _, h', hV, h3⟩ (hw.merge h12 h4))
  rcases le_total (w e₁) (w e₂) with h12 | h12
  · exact key h12 h1
  · exact key h12 h2

lemma HasFactor.exists_le (hk : 2 ≤ k) {m : ℕ} (h : HasFactor α L m) {L' : ℝ} (hL : L < L') :
    ∃ m ≤ 3 * k - 3, HasFactor α L' m := by
  obtain ⟨N, w, hN, hw⟩ := h
  have := hN.nonempty
  obtain ⟨x, hx⟩ := hw.exists_transpose (left_lt_add_div_two.mpr hL)
  obtain ⟨m', hm', N', w', hN', hw'⟩ := HasCofactor.exists_le hk ⟨N, x, hN, hx⟩
  have := hN'.nonempty
  obtain ⟨y, hy⟩ := hw'.exists_transpose (add_div_two_lt_right.mpr hL)
  exact ⟨m', hm', N', y, hN', hy⟩

/-- For every factor there is a matrix from a finite set, with weights in a compact set. -/
lemma HasFactor.exists_bounded (hk : 2 ≤ k) {m : ℕ} (h : HasFactor α L m) {L' C : ℝ} (hL : L < L')
    (hC : L' ≤ C) (hC1 : 1 ≤ C) : ∃ m ≤ 3 * k - 3, ∃ (N : Fin m → Fin m → ℕ) (w : Fin m → ℝ),
      RepMatrix α N ∧ IsFactor N L' w ∧ (∀ i, (C ^ (3 * k - 3))⁻¹ ≤ w i ∧ w i ≤ 1) ∧
        ∀ i j, (N i j : ℝ) ≤ C ^ (3 * k - 2) := by
  classical
  have hex : ∃ m, HasFactor α L' m := (h.exists_le hk hL).imp fun _ ↦ And.right
  have hle : Nat.find hex ≤ 3 * k - 3 := by
    obtain ⟨m', h1, h2⟩ := h.exists_le hk hL
    exact (Nat.find_min' hex h2).trans h1
  refine ⟨Nat.find hex, hle, ?_⟩
  have hmin (m : ℕ) (hm : m < Nat.find hex) := Nat.find_min hex hm
  obtain ⟨N, w, hN, hw⟩ := Nat.find_spec hex
  have := hN.nonempty
  obtain ⟨V, _, d, n, h, hV, hR⟩ := id hN
  have hirr := (hR.irreducible hV hw fun m hm ↦ hmin m (by simpa using hm)).2
  have hcomp (i j : Fin (Nat.find hex)) : w i ≤ C ^ (3 * k - 3) * w j := by
    refine (hw.le_pow_mul hirr i j).trans (mul_le_mul_of_nonneg_right ?_ (hw.1 j).le)
    rw [Fintype.card_fin]
    exact (pow_le_pow_left₀ (zero_le_one.trans (le_max_right _ _)) (max_le hC hC1) _).trans
      (pow_le_pow_right₀ hC1 hle)
  have hCp : 0 < C ^ (3 * k - 3) := by positivity
  obtain ⟨g, -, hg⟩ := Finset.exists_max_image Finset.univ w Finset.univ_nonempty
  have hg0 := hw.1 g
  refine ⟨N, fun i ↦ w i / w g, hN, ⟨fun i ↦ div_pos (hw.1 i) hg0, fun j ↦ ?_⟩, fun i ↦ ⟨?_, ?_⟩,
    fun i j ↦ ?_⟩
  · have h1 : ∑ i, w i / w g * (N i j : ℝ) = (∑ i, w i * N i j) / w g := by
      rw [Finset.sum_div]
      exact Finset.sum_congr rfl fun i _ ↦ by ring
    rw [h1, ← mul_div_assoc]
    exact div_le_div_of_nonneg_right (hw.2 j) hg0.le
  · rw [inv_le_iff_one_le_mul₀ hCp, mul_comm, ← mul_div_assoc, one_le_div hg0]
    exact hcomp g i
  · exact (div_le_one hg0).mpr (hg i (Finset.mem_univ i))
  · refine le_of_mul_le_mul_left ?_ (hw.1 i)
    calc w i * N i j ≤ L' * w j := hw.mul_le i j
      _ ≤ C * w j := mul_le_mul_of_nonneg_right hC (hw.1 j).le
      _ ≤ C * (C ^ (3 * k - 3) * w i) := mul_le_mul_of_nonneg_left (hcomp j i) (by linarith)
      _ = w i * C ^ (3 * k - 3 + 1) := by ring
      _ = w i * C ^ (3 * k - 2) := by rw [show 3 * k - 3 + 1 = 3 * k - 2 by omega]

/-- The least factor is attained. -/
theorem exists_least_hasFactor (hk : 2 ≤ k) {m : ℕ} (h : HasFactor α L m) :
    ∃ L₀ m, HasFactor α L₀ m ∧ ∀ L m, HasFactor α L m → L₀ ≤ L := by
  classical
  let S : Set ℝ := {L | ∃ m, HasFactor α L m}
  have hbdd : BddBelow S := ⟨0, fun L ⟨m, N, w, hN, hw⟩ ↦ by
    have := hN.nonempty
    exact hw.nonneg⟩
  have hS : S.Nonempty := ⟨L, m, h⟩
  set L₀ := sInf S
  have hleast (L m) (h : HasFactor α L m) : L₀ ≤ L := csInf_le hbdd ⟨m, h⟩
  suffices ∃ m, HasFactor α L₀ m by
    obtain ⟨m, hm⟩ := this
    exact ⟨L₀, m, hm, hleast⟩
  set C := max (L₀ + 1) 1
  have hC1 : 1 ≤ C := le_max_right _ _
  obtain ⟨B, hB⟩ := exists_nat_ge (C ^ (3 * k - 2))
  let M := Σ m : Fin (3 * k - 3 + 1), Fin m → Fin m → Fin (B + 1)
  let Q (p : M) (j : ℕ) : Prop := RepMatrix α (fun i i' ↦ (p.2 i i' : ℕ)) ∧ ∃ w,
    IsFactor (fun i i' ↦ (p.2 i i' : ℕ)) (L₀ + 1 / (j + 1)) w ∧
      ∀ i, (C ^ (3 * k - 3))⁻¹ ≤ w i ∧ w i ≤ 1
  have hdec {i j : ℕ} (hij : i ≤ j) : L₀ + 1 / ((j : ℝ) + 1) ≤ L₀ + 1 / (i + 1) := by gcongr
  have hQ (p : M) (i j : ℕ) (hij : i ≤ j) (h : Q p j) : Q p i :=
    ⟨h.1, h.2.imp fun w hw ↦ ⟨hw.1.mono (hdec hij), hw.2⟩⟩
  have hex (j : ℕ) : ∃ p, Q p j := by
    have h0 : 0 < 1 / ((j : ℝ) + 1) := by positivity
    obtain ⟨L, ⟨m, hL⟩, hL'⟩ := exists_lt_of_csInf_lt hS (lt_add_of_pos_right L₀ h0)
    have h1 : L₀ + 1 / ((j : ℝ) + 1) ≤ C := by
      have := hdec (Nat.zero_le j)
      simp only [Nat.cast_zero, zero_add, div_one] at this
      exact this.trans (le_max_left _ _)
    obtain ⟨m, hm, N, w, hN, hw, hw', hNB⟩ := hL.exists_bounded hk hL' h1 hC1
    have h2 (i i' : Fin m) : N i i' < B + 1 :=
      Nat.lt_succ_of_le (by exact_mod_cast (hNB i i').trans hB)
    exact ⟨⟨⟨m, by omega⟩, fun i i' ↦ ⟨N i i', h2 i i'⟩⟩, hN, w, hw, hw'⟩
  obtain ⟨p, hp⟩ : ∃ p, ∀ j, Q p j := by
    by_contra! hno
    choose J hJ using hno
    obtain ⟨p, hp⟩ := hex (Finset.univ.sup J)
    exact hJ p (hQ p _ _ (Finset.le_sup (Finset.mem_univ p)) hp)
  obtain ⟨w, hw⟩ := exists_isFactor_of_forall_lt (N := fun i i' ↦ (p.2 i i' : ℕ)) (L := L₀)
    (c := (C ^ (3 * k - 3))⁻¹) (by positivity) fun L' hL' ↦ by
      obtain ⟨j, hj⟩ := exists_nat_one_div_lt (sub_pos.mpr hL')
      obtain ⟨-, w, h1, h2⟩ := hp j
      exact ⟨w, h1.mono (by linarith), h2⟩
  exact ⟨_, _, w, (hp 0).1, hw⟩

/-- No column of an essential type is strict for the least factor. -/
theorem IsRep.sum_eq {V : Type} [MulAction F V] {α : MulAut F} {d : V → V → ℕ} {n : ι → V → V → ℕ}
    {h : V → V} (hR : IsRep α d n N h) (hV : Nonempty V) (hw : IsFactor N L w)
    (hmin : ∀ L' m, HasFactor α L' m → L ≤ L') {t : ι} (ht : IsEssential F n t) :
    ∑ i, w i * N i t = L * w t := by
  classical
  refine (hw.2 t).antisymm (not_lt.mp fun hlt ↦ ?_)
  obtain ⟨G, h1, h2, L', h3, w', h4, h5⟩ := hw.exists_lt hlt
  have h6 := hR.restrict (G : Set ι) (fun i hi j hj ↦ h2 i hi j hj) ⟨t, h1, ht⟩
  have h7 : IsFactor (fun i j : (G : Set ι) ↦ N i j) L' fun i ↦ w' i :=
    ⟨fun i ↦ h4 i, fun j ↦ (sum_subtype_le (f := fun i ↦ w' i * (N i j : ℝ))
      fun i ↦ mul_nonneg (h4 i).le (Nat.cast_nonneg _)).trans (h5 j j.2)⟩
  exact h3.not_ge (hmin _ _ (hasFactor_of ⟨V, _, d, _, h, hV, h6⟩ h7))

end FreeGroup

end Gersten.Brinkmann
