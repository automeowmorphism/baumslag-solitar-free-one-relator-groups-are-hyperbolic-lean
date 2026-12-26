module

public import Mathlib.GroupTheory.FreeGroup.Reduce
import Mathlib.Basic.Finite.Prod
import Mathlib.Data.Set.Finite.List
import Mathlib.Tactic.Group

/-!
# The Cayley tree of a free group

The vertices are the elements of `FreeGroup ι`, and `v` is joined to `v * gen a` for each letter
`a`. We never build the tree as a graph. All we need is `dir v x`, the first letter on the way from
`v` to `x`, and the distance `len v x`.
-/

@[expose] public section

namespace Gersten

/-- A generator or its inverse. -/
abbrev Letter (ι : Type*) := ι × Bool

variable {ι : Type*}

/-- The inverse letter. -/
def Letter.bar (a : Letter ι) : Letter ι := (a.1, !a.2)

@[simp] lemma Letter.bar_bar (a : Letter ι) : a.bar.bar = a := by simp [bar]

@[simp] lemma Letter.bar_ne (a : Letter ι) : a.bar ≠ a := by
  simp [bar, Prod.ext_iff]

@[simp] lemma Letter.ne_bar (a : Letter ι) : a ≠ a.bar := a.bar_ne.symm

/-- A letter as an element of the free group. -/
def gen (a : Letter ι) : FreeGroup ι := .mk [a]

@[simp] lemma gen_bar (a : Letter ι) : gen a.bar = (gen a)⁻¹ := by
  simp [gen, Letter.bar, FreeGroup.inv_mk, FreeGroup.invRev]

variable [DecidableEq ι]

/-- The first letter on the way from `v` to `x`, or `none` if `v = x`. -/
def dir (v x : FreeGroup ι) : Option (Letter ι) := (v⁻¹ * x).toWord.head?

/-- The distance from `v` to `x`. -/
def len (v x : FreeGroup ι) : ℕ := (v⁻¹ * x).norm

@[simp] lemma dir_mul_left (g v x : FreeGroup ι) : dir (g * v) (g * x) = dir v x := by
  simp [dir, mul_assoc]

@[simp] lemma len_mul_left (g v x : FreeGroup ι) : len (g * v) (g * x) = len v x := by
  simp [len, mul_assoc]

@[simp] lemma dir_eq_none {v x : FreeGroup ι} : dir v x = none ↔ v = x := by
  simp [dir, inv_mul_eq_one]

@[simp] lemma dir_self (v : FreeGroup ι) : dir v v = none := by simp

@[simp] lemma len_eq_zero {v x : FreeGroup ι} : len v x = 0 ↔ v = x := by
  simp [len, inv_mul_eq_one]

@[simp] lemma len_self (v : FreeGroup ι) : len v v = 0 := by simp

lemma len_comm (v x : FreeGroup ι) : len v x = len x v := by
  rw [len, ← FreeGroup.norm_inv_eq]; simp [len]

lemma len_triangle (x y z : FreeGroup ι) : len x z ≤ len x y + len y z := by
  have h := FreeGroup.norm_mul_le (x⁻¹ * y) (y⁻¹ * z)
  rwa [show x⁻¹ * y * (y⁻¹ * z) = x⁻¹ * z by group] at h

private lemma toWord_gen_mul (a : Letter ι) (w : FreeGroup ι) :
    (w.toWord.head? = some a.bar ∧ w.toWord = a.bar :: (gen a * w).toWord) ∨
      (w.toWord.head? ≠ some a.bar ∧ (gen a * w).toWord = a :: w.toWord) := by
  have h : (gen a * w).toWord = FreeGroup.reduce (a :: w.toWord) := by
    conv_lhs => rw [← w.mk_toWord, gen, FreeGroup.mul_mk, FreeGroup.toWord_mk]
    rfl
  rw [h, FreeGroup.reduce.cons, FreeGroup.reduce_toWord]
  rcases hw : w.toWord with _ | ⟨b, l⟩
  · simp
  · by_cases hb : a.1 = b.1 ∧ a.2 = !b.2
    · have : b = a.bar := by simp [Letter.bar, hb]
      simp [hb, this]
    · have : b ≠ a.bar := by
        rintro rfl
        simp [Letter.bar] at hb
      simp [hb, this]

omit [DecidableEq ι] in
private lemma inv_mul_eq (v x : FreeGroup ι) (a : Letter ι) :
    v⁻¹ * x = gen a * ((v * gen a)⁻¹ * x) := by group

/-- Crossing the edge from `v` to `v * gen a`: exactly one of its ends points along it. -/
lemma dir_eq_some_iff {v x : FreeGroup ι} {a : Letter ι} :
    dir v x = some a ↔ dir (v * gen a) x ≠ some a.bar := by
  rw [dir, dir, inv_mul_eq v x a]
  generalize (v * gen a)⁻¹ * x = w
  rcases toWord_gen_mul a w with ⟨h, h'⟩ | ⟨h, h'⟩
  · simp only [h, ne_eq, not_true_eq_false, iff_false]
    intro hc
    have hr := FreeGroup.isReduced_toWord (x := w)
    rw [h'] at hr
    rcases hl : (gen a * w).toWord with _ | ⟨b, l⟩
    · simp [hl] at hc
    · rw [hl] at hc hr
      obtain rfl : b = a := by simpa using hc
      simp [FreeGroup.IsReduced, Letter.bar] at hr
  · simp [h, h']

lemma len_eq_of_dir_eq {v x : FreeGroup ι} {a : Letter ι} (h : dir v x = some a) :
    len v x = len (v * gen a) x + 1 := by
  rw [dir_eq_some_iff] at h
  rw [dir] at h
  rw [len, len, inv_mul_eq v x a, FreeGroup.norm, FreeGroup.norm]
  generalize (v * gen a)⁻¹ * x = w at h ⊢
  rcases toWord_gen_mul a w with ⟨h', -⟩ | ⟨-, h'⟩
  · exact absurd h' h
  · simp [h']

lemma len_eq_of_dir_ne {v x : FreeGroup ι} {a : Letter ι} (h : dir v x ≠ some a) :
    len (v * gen a) x = len v x + 1 := by
  have h' : dir (v * gen a) x = some a.bar := by
    by_contra hc
    exact h (dir_eq_some_iff.mpr hc)
  simpa [mul_assoc] using len_eq_of_dir_eq h'

@[simp] lemma dir_mul_gen (v : FreeGroup ι) (a : Letter ι) : dir v (v * gen a) = some a := by
  simp [dir_eq_some_iff]

@[simp] lemma len_mul_gen (v : FreeGroup ι) (a : Letter ι) : len v (v * gen a) = 1 := by
  rw [len_eq_of_dir_eq (dir_mul_gen v a), len_self]

@[simp] lemma dir_mul_gen_self (v : FreeGroup ι) (a : Letter ι) :
    dir (v * gen a) v = some a.bar := by
  simpa [mul_assoc] using dir_mul_gen (v * gen a) a.bar

/-- If `x` and `y` lie in different directions from `z`, then `z` is on the path between them. -/
lemma len_add_len_of_dir_ne {x y z : FreeGroup ι} (h : dir z x ≠ dir z y) :
    len x z + len z y = len x y := by
  induction hn : len z x generalizing z with
  | zero => simp [(len_eq_zero.mp hn).symm]
  | succ n ih =>
    obtain ⟨a, ha⟩ : ∃ a, dir z x = some a := Option.ne_none_iff_exists'.mp fun h0 ↦ by
      rw [dir_eq_none.mp h0, len_self] at hn
      omega
    rw [ha] at h
    have h1 := len_eq_of_dir_eq ha
    have h2 := len_eq_of_dir_ne h.symm
    have h3 : dir (z * gen a) y = some a.bar := by
      by_contra hc
      exact h (dir_eq_some_iff.mpr hc).symm
    have := @ih (z * gen a) (by rw [h3]; exact dir_eq_some_iff.mp ha) (by omega)
    rw [len_comm x] at this ⊢
    omega

/-- If `x` and `y` lie in the same direction from `z`, then `z` is not on the path between them. -/
lemma len_lt_of_dir_eq {x y z : FreeGroup ι} {a : Letter ι} (hx : dir z x = some a)
    (hy : dir z y = some a) : len x y < len x z + len z y := by
  have h1 := len_eq_of_dir_eq hx
  have h2 := len_eq_of_dir_eq hy
  have h3 := len_triangle x (z * gen a) y
  rw [len_comm x (z * gen a)] at h3
  rw [len_comm x z]
  omega

/-- Only finitely many vertices lie within a given distance of a vertex. -/
lemma finite_setOf_len_le [Finite ι] (v : FreeGroup ι) (n : ℕ) : {x | len v x ≤ n}.Finite := by
  have h := (List.finite_length_le (Letter ι) n).image fun l ↦ v * FreeGroup.mk l
  refine h.subset fun x hx ↦ ⟨(v⁻¹ * x).toWord, hx, ?_⟩
  simp [FreeGroup.mk_toWord]

end Gersten
