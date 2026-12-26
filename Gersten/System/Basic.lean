module

public import Gersten.Combination
public import Gersten.Tree.Rational

/-!
# Paths of a partial conjugation

From here on the vertex group of the HNN extension plays no role. We keep the edge group, a free
group `F` embedded in `G` by `f`, and the stable letter `t`. The edges of the Bass–Serre tree are
the cosets `h * F`, where `h` is called a frame of the edge. A path moves from the edge `h * F` to
an edge `h * f p * t * F` with `p` in `F`. These are the aligned positive paths of the paper.
-/

@[expose] public section

open scoped Pointwise

namespace Gersten

variable {ι G : Type*} [Finite ι] [DecidableEq ι] [Group G]

/-- What we use about the HNN extension: the two overlaps of the edge group with its neighbours are
strongly inert, there is a height homomorphism, and an element of nonzero height does not
commensurate an infinite cyclic subgroup of the edge group. The last condition is how the
exclusion of Baumslag–Solitar subgroups enters. -/
structure IsSystem (f : FreeGroup ι →* G) (t : G) (height : G →* Multiplicative ℤ) : Prop where
  injective : Function.Injective f
  height_apply x : height (f x) = 1
  height_t : height t = .ofAdd 1
  inert_left : IsStronglyInert ((MulAut.conj t • f.range).comap f)
  inert_right : IsStronglyInert ((MulAut.conj t⁻¹ • f.range).comap f)
  not_commensurates {c : FreeGroup ι} (hc : c ≠ 1) {v : G} (hv : height v ≠ 1) {m n : ℤ}
    (hm : m ≠ 0) (hn : n ≠ 0) : v * f c ^ m * v⁻¹ ≠ f c ^ n

variable (f : FreeGroup ι →* G) (t : G)

/-- A window through the edge `F` with `l` edges before it and `r` edges after it. The window
consists of the values `E s` for `-l ≤ s ≤ r`, and the other values are ignored. -/
structure IsWindow (l r : ℕ) (E : ℤ → G ⧸ f.range) : Prop where
  zero : E 0 = (1 : G)
  step : ∀ s ∈ Set.Ico (-l : ℤ) r, ∃ (h : G) (p : FreeGroup ι), E s = h ∧ E (s + 1) = (h * f p * t : G)

/-- A two-sided infinite path through the edge `F`. -/
def IsPath (E : ℤ → G ⧸ f.range) : Prop := ∀ n, IsWindow f t n n E

variable {f}

/-- The pointwise stabilizer in `F` of a window. -/
def windowStab (l r : ℕ) (E : ℤ → G ⧸ f.range) : Subgroup (FreeGroup ι) where
  carrier := {x | ∀ s ∈ Set.Icc (-l : ℤ) r, f x • E s = E s}
  one_mem' s _ := by simp
  mul_mem' hx hy s hs := by rw [map_mul, mul_smul, hy s hs, hx s hs]
  inv_mem' {x} hx s hs := by rw [map_inv, inv_smul_eq_iff, hx s hs]

/-- The pointwise stabilizer in `F` of an infinite path. -/
def pathStab (E : ℤ → G ⧸ f.range) : Subgroup (FreeGroup ι) where
  carrier := {x | ∀ s, f x • E s = E s}
  one_mem' s := by simp
  mul_mem' hx hy s := by rw [map_mul, mul_smul, hy s, hx s]
  inv_mem' {x} hx s := by rw [map_inv, inv_smul_eq_iff, hx s]

/-- The directions at the vertex `1` in which the limit set of `K` can be reached. If there are at
least two, then `1` lies on the hull of the limit set, and this set is its link in the hull. -/
def branches (K : Subgroup (FreeGroup ι)) : Set (Letter ι) :=
  {a | ∃ ξ ∈ Flow.limitSet K, ξ 1 = some a}

end Gersten
