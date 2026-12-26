module

public import Gersten.Tree.Flow

/-!
# Geodesics in the Cayley tree

The vertices on the geodesic between two vertices or ends `p` and `q` are those at which `p` and
`q` lie in different directions. We call this set `Flow.hull p q`.
-/

@[expose] public section

namespace Gersten

variable {ι : Type*} [DecidableEq ι]

/-- Moving `x` one step towards `v` does not change its direction from `v`, unless it arrives. -/
lemma dir_mul_gen_of_dir_eq {v x : FreeGroup ι} {a : Letter ι} (h : dir x v = some a)
    (hv : x * gen a ≠ v) : dir v (x * gen a) = dir v x := by
  by_contra hc
  have h1 := len_add_len_of_dir_ne hc
  have h2 := len_eq_of_dir_eq h
  rw [len_comm (x * gen a) x, len_mul_gen, len_comm v x] at h1
  exact hv (len_eq_zero.mp (by omega))

/-- Two vertices closer to each other than to `v` lie in the same direction from `v`. -/
lemma dir_eq_of_len_lt {v x y : FreeGroup ι} (h : len x y < len v x) : dir v x = dir v y := by
  by_contra hc
  have := len_add_len_of_dir_ne hc
  rw [len_comm x v] at this
  omega

namespace Flow

variable {f p q : Flow ι} {u v w x y : FreeGroup ι}

/-- If `x` is not in the direction of `f` from `v`, then the way from `x` to `f` starts towards
`v`. -/
lemma apply_eq_dir (hx : x ≠ v) (h : dir v x ≠ f v) : f x = dir x v := by
  induction hn : len x v generalizing x with
  | zero => exact absurd (len_eq_zero.mp hn) hx
  | succ n ih =>
    obtain ⟨a, ha⟩ := Option.ne_none_iff_exists'.mp (mt dir_eq_none.mp hx)
    rw [ha, f.eq_some_iff]
    by_cases hv : x * gen a = v
    · subst hv
      simpa using h.symm
    · have := len_eq_of_dir_eq ha
      rw [ih hv (by rwa [dir_mul_gen_of_dir_eq ha hv]) (by omega)]
      exact dir_eq_some_iff.mp ha

/-- A flow that stops at `v` is the vertex `v`. -/
lemma eq_ofVertex (h : f v = none) : f = ofVertex v := by
  ext1 x
  by_cases hx : x = v
  · simp [hx, h]
  · exact apply_eq_dir hx (by simpa [h] using Ne.symm hx)

/-- The vertices on the geodesic from `p` to `q`. -/
def hull (p q : Flow ι) : Set (FreeGroup ι) := {v | p v = none ∨ p v ≠ q v}

omit [DecidableEq ι] in
lemma mem_hull : v ∈ hull p q ↔ p v = none ∨ p v ≠ q v := Iff.rfl

omit [DecidableEq ι] in
lemma hull_comm (p q : Flow ι) : hull p q = hull q p := by
  ext v
  simp only [mem_hull]
  grind

lemma mem_hull_ofVertex :
    v ∈ hull (ofVertex x) (ofVertex y) ↔ len x v + len v y = len x y := by
  rw [mem_hull, ofVertex_apply, ofVertex_apply]
  refine ⟨?_, fun h ↦ ?_⟩
  · rintro (h | h)
    · simp [dir_eq_none.mp h]
    · exact len_add_len_of_dir_ne h
  · by_contra! hc
    obtain ⟨a, ha⟩ := Option.ne_none_iff_exists'.mp hc.1
    exact (len_lt_of_dir_eq ha (hc.2 ▸ ha)).ne' h

omit [DecidableEq ι] in
@[simp] lemma mem_hull_smul {g : FreeGroup ι} : v ∈ hull (g • p) (g • q) ↔ g⁻¹ * v ∈ hull p q :=
  Iff.rfl

/-- Geodesics are convex. -/
lemma mem_hull_of_between (hv : v ∈ hull p q) (hw : w ∈ hull p q)
    (hu : len v u + len u w = len v w) : u ∈ hull p q := by
  rw [← mem_hull_ofVertex, mem_hull, ofVertex_apply, ofVertex_apply] at hu
  by_contra hc
  simp only [mem_hull, not_or, not_not] at hc
  have key {x : FreeGroup ι} (hx : x ∈ hull p q) : dir u x = p u := by
    by_contra h
    by_cases hxu : x = u
    · subst hxu
      exact hx.elim hc.1 fun h ↦ h hc.2
    · have h1 := apply_eq_dir hxu h
      have h2 := apply_eq_dir hxu (hc.2 ▸ h)
      rcases hx with hx | hx
      · exact hxu (dir_eq_none.mp (h1 ▸ hx))
      · exact hx (h1.trans h2.symm)
  rw [key hv, key hw] at hu
  exact hu.elim hc.1 fun h ↦ h rfl

omit [DecidableEq ι] in
/-- Each side of a geodesic triangle is covered by the other two. -/
lemma hull_subset_union (p q s : Flow ι) : hull p q ⊆ hull p s ∪ hull s q := by
  intro v
  simp only [Set.mem_union, mem_hull]
  grind

/-- A coarse path from `x 0` to `x n` with steps of length at most `R` passes within `R` of every
vertex between its ends. -/
lemma exists_len_le_of_coarse_path {x : ℕ → FreeGroup ι} {R n : ℕ} {v : FreeGroup ι}
    (hx : ∀ i < n, len (x i) (x (i + 1)) ≤ R)
    (hv : v ∈ hull (ofVertex (x 0)) (ofVertex (x n))) : ∃ i ≤ n, len v (x i) ≤ R := by
  rcases hv with hv | hv <;> simp only [ofVertex_apply] at hv
  · exact ⟨0, n.zero_le, by simp [dir_eq_none.mp hv]⟩
  · obtain ⟨i, hi, h⟩ : ∃ i < n, dir v (x i) ≠ dir v (x (i + 1)) := by
      by_contra! hc
      refine hv ?_
      have : ∀ i ≤ n, dir v (x 0) = dir v (x i) := fun i ↦ by
        induction i with
        | zero => simp
        | succ i ih => exact fun hi ↦ (ih (by omega)).trans (hc i hi)
      exact this n le_rfl
    refine ⟨i, hi.le, ?_⟩
    have := len_add_len_of_dir_ne h
    have := hx i hi
    rw [len_comm v]
    omega

end Flow

end Gersten
