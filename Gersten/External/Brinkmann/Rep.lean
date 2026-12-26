module

public import Gersten.External.Brinkmann.Weight
public import Mathlib.Data.Set.Basic

/-!
# Representatives of an automorphism

A representative is a map `h` of a tree together with finitely many orbits of edges, the types. The
other edges are *zero edges*. The matrix entry `N i j` is the number of edges of type `i` in the
image of an edge of type `j`. We remove types in three ways.
-/

@[expose] public section

namespace Gersten.Brinkmann

variable {F V ι : Type*} [Group F] [MulAction F V] {d : V → V → ℕ} {n : ι → V → V → ℕ}
  {N : ι → ι → ℕ} {α : MulAut F} {h : V → V}

/-- `h` represents `α` on a tree. The function `n i` counts edges of type `i`. -/
structure IsRep (α : MulAut F) (d : V → V → ℕ) (n : ι → V → V → ℕ) (N : ι → ι → ℕ) (h : V → V) :
    Prop where
  dist : IsTreeDist d
  action : IsTreeAction F d
  count i : IsEdgeCount F d (n i)
  disjoint x y i j : d x y = 1 → n i x y ≠ 0 → n j x y ≠ 0 → i = j
  orbit i x y x' y' : d x y = 1 → d x' y' = 1 → n i x y ≠ 0 → n i x' y' ≠ 0 →
    ∃ γ : F, (γ • x = x' ∧ γ • y = y') ∨ (γ • x = y' ∧ γ • y = x')
  exists_edge i : ∃ x y, d x y = 1 ∧ n i x y ≠ 0
  smul (γ : F) x : h (γ • x) = α γ • h x
  zero x y : d x y = 1 → (∀ i, n i x y = 0) → ∀ i, n i (h x) (h y) = 0
  matrix i j x y : d x y = 1 → n j x y ≠ 0 → n i (h x) (h y) = N i j
  moves v : ∃ (γ : F) (i : ι), n i v (γ • v) ≠ 0

/-- Every invariant subtree contains edges of type `i`. -/
def IsEssential (F : Type*) {V ι : Type*} [Group F] [MulAction F V] (n : ι → V → V → ℕ) (i : ι) :
    Prop := ∀ v, ∃ γ : F, n i v (γ • v) ≠ 0

/-- Forget types that the other types do not need. -/
lemma IsRep.restrict (hR : IsRep α d n N h) (P : Set ι) (hP : ∀ i ∈ P, ∀ j ∉ P, N i j = 0)
    (hP' : ∃ i ∈ P, IsEssential F n i) :
    IsRep α d (fun i : P ↦ n i) (fun i j ↦ N i j) h where
  dist := hR.dist
  action := hR.action
  count i := hR.count i
  disjoint x y i j h1 h2 h3 := Subtype.ext (hR.disjoint x y i j h1 h2 h3)
  orbit i := hR.orbit i
  exists_edge i := hR.exists_edge i
  smul := hR.smul
  zero x y hxy h0 i := by
    by_cases hall : ∀ j, n j x y = 0
    · exact hR.zero x y hxy hall i
    · push Not at hall
      obtain ⟨j, hj⟩ := hall
      rw [hR.matrix i j x y hxy hj]
      exact hP i i.2 j fun hjP ↦ hj (h0 ⟨j, hjP⟩)
  matrix i j x y := hR.matrix i j x y
  moves v := by
    obtain ⟨i, hi, h1⟩ := hP'
    obtain ⟨γ, hγ⟩ := h1 v
    exact ⟨γ, ⟨i, hi⟩, hγ⟩

section Projection

variable {e : V → V → ℕ} (hd : IsTreeDist d) (hF : IsTreeAction F d) (he : IsEdgeCount F d e)
  {v : V}

/-- `z` is the point of the fiber of `v` closest to `x`. -/
def IsGate (d e : V → V → ℕ) (v x z : V) : Prop := e v z = 0 ∧ ∀ y, e v y = 0 → Btw d x z y

include hd

lemma IsGate.unique {x z z' : V} (h : IsGate d e v x z) (h' : IsGate d e v x z') : z = z' := by
  have h1 := h.2 z' h'.1
  have h2 := h'.2 z h.1
  have := hd.comm z z'
  exact (hd.eq_zero_iff _ _).mp (by unfold Btw at h1 h2; omega)

include he

lemma exists_isGate (x : V) : ∃ z, IsGate d e v x z := by
  classical
  obtain ⟨z, ⟨hz, hz'⟩, hmax⟩ : ∃ z, (Btw d v z x ∧ e v z = 0) ∧
      ∀ y, Btw d v y x → e v y = 0 → d v y ≤ d v z := by
    have hex : ∃ m, ∃ z, Btw d v z x ∧ e v z = 0 ∧ d z x = m :=
      ⟨_, v, hd.left _ _, he.self hd v, rfl⟩
    obtain ⟨z, h1, h2, h3⟩ := Nat.find_spec hex
    refine ⟨z, ⟨h1, h2⟩, fun y hy hy' ↦ ?_⟩
    have := Nat.find_min' hex ⟨y, hy, hy', rfl⟩
    unfold Btw at h1 hy; omega
  refine ⟨z, hz', fun y hy ↦ ?_⟩
  obtain ⟨m, h1, h2, h3⟩ := hd.exists_median v x y
  have h4 := hmax m h1 (by have := he.add _ _ _ h3; omega)
  exact (hd.trans_left h2 (hd.btw_of_le (hd.symm hz) (hd.symm h1) (by
    have := hd.comm x z; have := hd.comm x m; unfold Btw at h1 hz; omega))).2

include hF

/-- The projection to an invariant fiber. -/
lemma exists_projection (hv : ∀ γ : F, e v (γ • v) = 0) :
    ∃ π : V → V, (∀ x, IsGate d e v x (π x)) ∧ (∀ (γ : F) x, π (γ • x) = γ • π x) ∧
      (∀ x, e v x = 0 → π x = x) ∧
      ∀ x y, d x y = 1 → π x = π y ∨ (e v x = 0 ∧ e v y = 0) := by
  choose π hπ using exists_isGate (v := v) hd he
  have hinv (γ : F) {y : V} (hy : e v y = 0) : e v (γ • y) = 0 := by
    have := he.triangle hd v (γ • v) (γ • y); have := he.smul γ v y; have := hv γ; omega
  have hadj (x y : V) (hxy : d x y = 1) (hx : e v x ≠ 0) : π x = π y := by
    have hne : x ≠ π x := fun h ↦ hx (h ▸ (hπ x).1)
    refine IsGate.unique hd (v := v) (x := y) ⟨(hπ x).1, fun w hw ↦ ?_⟩ (hπ y)
    have h1 := (hπ x).2 w hw
    obtain ⟨m, h2, h3, h4⟩ := hd.exists_median x y (π x)
    have h5 : m = x ∨ m = y := by
      rw [eq_comm, ← hd.eq_zero_iff, ← hd.eq_zero_iff m y]; unfold Btw at h2; omega
    rcases h5 with rfl | rfl
    · exact (hd.concat h3 h1 hne).1
    · exact (hd.trans_left h1 h4).1
  refine ⟨π, hπ, fun γ x ↦ IsGate.unique hd (hπ _) ⟨hinv γ (hπ x).1, fun y hy ↦ ?_⟩, fun x hx ↦ ?_,
    fun x y hxy ↦ ?_⟩
  · have := (hπ x).2 (γ⁻¹ • y) (hinv _ hy)
    have h1 := hF.dist_smul γ (π x) (γ⁻¹ • y)
    have h2 := hF.dist_smul γ x (γ⁻¹ • y)
    rw [smul_inv_smul] at h1 h2
    unfold Btw at *
    rw [h1, h2, hF.dist_smul]; exact this
  · have := (hπ x).2 x hx
    unfold Btw at this
    rw [hd.self] at this
    exact ((hd.eq_zero_iff _ _).mp (by omega)).symm
  · by_cases hx : e v x = 0
    · by_cases hy : e v y = 0
      · exact .inr ⟨hx, hy⟩
      · exact .inl (hadj y x (hd.comm x y ▸ hxy) hy).symm
    · exact .inl (hadj x y hxy hx)

end Projection

/-- If the type `i₀` is not essential, then we can push the tree into an invariant subtree without
it. -/
lemma IsRep.exists_of_not_isEssential (hR : IsRep α d n N h) {i₀ : ι}
    (hi₀ : ¬IsEssential F n i₀) :
    ∃ (P : Set ι) (N' : P → P → ℕ) (h' : V → V), i₀ ∉ P ∧
      IsRep α d (fun i : P ↦ n i) N' h' ∧ ∀ i j, N' i j ≤ N i j := by
  have hd := hR.dist
  have hF := hR.action
  unfold IsEssential at hi₀
  push Not at hi₀
  obtain ⟨v, hv⟩ := hi₀
  obtain ⟨π, hπ, hπs, hπid, hπadj⟩ := exists_projection hd hF (hR.count i₀) hv
  have hinv (γ : F) {y : V} (hy : n i₀ v y = 0) : n i₀ v (γ • y) = 0 := by
    have := (hR.count i₀).triangle hd v (γ • v) (γ • y)
    have := (hR.count i₀).smul γ v y
    have := hv γ
    omega
  have hle (i : ι) (x y : V) : n i (π x) (π y) ≤ n i x y :=
    hd.le_of_isAdditive (f := fun x y ↦ n i (π x) (π y)) (hR.count i).add
      ((hR.count i).self hd) (fun _ ↦ (hR.count i).self hd _)
      (fun _ _ _ ↦ (hR.count i).triangle hd _ _ _) (fun x y hxy ↦ by
        rcases hπadj x y hxy with h1 | ⟨h1, h2⟩
        · rw [h1, (hR.count i).self hd]; exact Nat.zero_le _
        · rw [hπid x h1, hπid y h2]) x y
  -- The types of the edges in the fiber.
  set P : Set ι := {i | ∃ x y, d x y = 1 ∧ n i x y ≠ 0 ∧ n i₀ v x = 0 ∧ n i₀ v y = 0} with hP
  have hP1 {i : ι} (hi : i ∈ P) {x y : V} (hxy : d x y = 1) (h1 : n i x y ≠ 0) :
      n i₀ v x = 0 ∧ n i₀ v y = 0 := by
    obtain ⟨x', y', h2, h3, h4, h5⟩ := hi
    obtain ⟨γ, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩⟩ := hR.orbit i x' y' x y h2 hxy h3 h1
    · exact ⟨hinv γ h4, hinv γ h5⟩
    · exact ⟨hinv γ h5, hinv γ h4⟩
  have hP2 {x y : V} (hx : n i₀ v x = 0) (hy : n i₀ v y = 0) {i : ι} (hi : n i x y ≠ 0) :
      i ∈ P := by
    by_contra hiP
    refine hi ?_
    induction hm : d x y generalizing x with
    | zero => rw [(hd.eq_zero_iff x y).mp hm, (hR.count i).self hd]
    | succ m ih =>
      obtain ⟨z, h1, h2⟩ := hd.exists_step x y fun h ↦ by rw [h, hd.self] at hm; omega
      have hz : n i₀ v z = 0 := by
        have := (hR.count i₀).triangle hd v x z
        have := (hR.count i₀).triangle hd x v y
        have := (hR.count i₀).comm x v
        have := (hR.count i₀).add _ _ _ h2
        omega
      have h3 : n i x z = 0 := by
        by_contra h3; exact hiP ⟨x, z, h1, h3, hx, hz⟩
      have h4 : n i z y = 0 := by
        by_contra h4; exact h4 (ih hz h4 (by unfold Btw at h2; omega))
      rw [← (hR.count i).add _ _ _ h2, h3, h4]
  choose u w huw huw' using hR.exists_edge
  refine ⟨P, fun i j ↦ n i (π (h (π (u j)))) (π (h (π (w j)))), fun x ↦ π (h (π x)),
    fun ⟨x, y, h1, h2, h3, h4⟩ ↦ h2 ?_, ?_, fun i j ↦ ?_⟩
  · have := (hR.count i₀).triangle hd x v y
    have := (hR.count i₀).comm x v
    omega
  · refine ⟨hd, hF, fun i ↦ hR.count i, fun x y i j h1 h2 h3 ↦
      Subtype.ext (hR.disjoint x y i j h1 h2 h3), fun i ↦ hR.orbit i, fun i ↦ hR.exists_edge i,
      fun γ x ↦ by simp only [hπs, hR.smul], fun x y hxy h0 i ↦ ?_, fun i j x y hxy hj ↦ ?_,
      fun x ↦ ?_⟩
    · rcases hπadj x y hxy with h1 | ⟨h1, h2⟩
      · rw [h1]; exact (hR.count i).self hd _
      · refine Nat.le_zero.mp ((hle i _ _).trans_eq ?_)
        rw [hπid x h1, hπid y h2]
        refine hR.zero x y hxy (fun j ↦ ?_) i
        by_contra hj
        exact hj (h0 ⟨j, hP2 h1 h2 hj⟩)
    · obtain ⟨γ, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩⟩ :=
        hR.orbit j (u j) (w j) x y (huw j) hxy (huw' j) hj
      · simp only [hπs, hR.smul, (hR.count i).smul]
      · simp only [hπs, hR.smul, (hR.count i).smul]
        exact (hR.count i).comm _ _
    · obtain ⟨γ, i, hi⟩ := hR.moves (π x)
      have hi' : i ∈ P := hP2 (hπ x).1 (hinv γ (hπ x).1) hi
      refine ⟨γ, ⟨i, hi'⟩, fun h0 ↦ hi (Nat.le_zero.mp ?_)⟩
      rw [← h0, ← hπs]
      exact hle i _ _
  · obtain ⟨h1, h2⟩ := hP1 j.2 (huw j) (huw' j)
    simp only [hπid _ h1, hπid _ h2]
    exact (hle i _ _).trans_eq (hR.matrix i j _ _ (huw j) (huw' j))

end Gersten.Brinkmann
