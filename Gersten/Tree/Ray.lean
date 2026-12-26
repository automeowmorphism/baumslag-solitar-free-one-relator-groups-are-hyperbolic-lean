module

public import Gersten.Tree.Hull
public import Mathlib.Topology.Algebra.ConstMulAction

/-!
# Rays in the Cayley tree

The ray `Flow.ray f v` walks from the vertex `v` towards `f`. It converges to `f`, so the vertices
are dense among the flows.
-/

@[expose] public section

open Filter Topology

namespace Gersten.Flow

variable {ι : Type*}

/-- One step from `v` towards `f`. -/
def step (f : Flow ι) (v : FreeGroup ι) : FreeGroup ι := (f v).elim v fun a ↦ v * gen a

/-- The geodesic from `v` towards `f`. It stays at `f` if it arrives there. -/
def ray (f : Flow ι) (v : FreeGroup ι) (n : ℕ) : FreeGroup ι := (step f)^[n] v

variable {f ξ : Flow ι} {v w x : FreeGroup ι} {n : ℕ}

@[simp] lemma ray_zero (f : Flow ι) (v : FreeGroup ι) : ray f v 0 = v := rfl

lemma ray_succ (f : Flow ι) (v : FreeGroup ι) (n : ℕ) :
    ray f v (n + 1) = step f (ray f v n) := Function.iterate_succ_apply' ..

lemma ray_add (f : Flow ι) (v : FreeGroup ι) (m n : ℕ) :
    ray f v (m + n) = ray f (ray f v m) n := by
  rw [ray, add_comm, Function.iterate_add_apply]; rfl

lemma ray_eq_of_eq_none (h : f v = none) (n : ℕ) : ray f v n = v :=
  Function.iterate_fixed (by simp [step, h]) n

lemma smul_ray (g : FreeGroup ι) (f : Flow ι) (v : FreeGroup ι) (n : ℕ) :
    ray (g • f) (g * v) n = g * ray f v n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [ray_succ, ray_succ, ih, step, step, smul_apply, inv_mul_cancel_left]
    cases f (ray f v n) <;> simp [mul_assoc]

variable [DecidableEq ι]

lemma len_ray_succ_le (f : Flow ι) (v : FreeGroup ι) (n : ℕ) :
    len (ray f v n) (ray f v (n + 1)) ≤ 1 := by
  rw [ray_succ, step]
  cases f (ray f v n) <;> simp

lemma len_ray_and_mem_hull (h : ∀ m < n, f (ray f v m) ≠ none) :
    len v (ray f v n) = n ∧ ray f v n ∈ hull (ofVertex v) f := by
  induction n with
  | zero => simp [mem_hull]
  | succ n ih =>
    obtain ⟨h1, h2⟩ := ih fun m hm ↦ h m (by omega)
    obtain ⟨a, ha⟩ := Option.ne_none_iff_exists'.mp (h n n.lt_succ_self)
    have hr : ray f v (n + 1) = ray f v n * gen a := by simp [ray_succ, step, ha]
    have hd : dir (ray f v n) v ≠ some a := by
      rcases h2 with h2 | h2
      · simp_all
      · rwa [ha] at h2
    rw [hr]
    refine ⟨by rw [len_comm, len_eq_of_dir_ne hd, len_comm, h1], .inr ?_⟩
    rw [ofVertex_apply, not_not.mp (mt dir_eq_some_iff.mpr hd)]
    exact (f.eq_some_iff.mp ha).symm

/-- A ray is a geodesic until it arrives. -/
lemma len_ray (h : ∀ m < n, f (ray f v m) ≠ none) : len v (ray f v n) = n :=
  (len_ray_and_mem_hull h).1

lemma IsEnd.len_ray (h : ξ.IsEnd) (v : FreeGroup ι) (n : ℕ) : len v (ray ξ v n) = n :=
  Flow.len_ray fun _ _ ↦ h _

lemma IsEnd.ray_injective (h : ξ.IsEnd) (v : FreeGroup ι) : Function.Injective (ray ξ v) :=
  fun m n hmn ↦ by rw [← h.len_ray v m, hmn, h.len_ray]

lemma ray_mem_hull (f : Flow ι) (v : FreeGroup ι) (n : ℕ) :
    ray f v n ∈ hull (ofVertex v) f := by
  by_cases h : ∀ m < n, f (ray f v m) ≠ none
  · exact (len_ray_and_mem_hull h).2
  · push Not at h
    obtain ⟨m, hm, h⟩ := h
    obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hm.le
    rw [ray_add, ray_eq_of_eq_none h, hull_comm]
    exact .inl h

/-- A line through `v` that ends at `ξ` contains the ray from `v` to `ξ`. -/
lemma ray_mem_hull_of_mem (hv : v ∈ hull f ξ) (k : ℕ) : ray ξ v k ∈ hull f ξ := by
  by_contra hc
  simp only [mem_hull, not_or, not_not] at hc
  rcases eq_or_ne v (ray ξ v k) with h | h
  · rw [← h] at hc
    exact hv.elim hc.1 fun h ↦ h hc.2
  · have hd : dir (ray ξ v k) v ≠ ξ (ray ξ v k) :=
      (ray_mem_hull ξ v k).resolve_left (mt dir_eq_none.mp h.symm)
    have h1 := apply_eq_dir h hd
    have h2 := apply_eq_dir h (hc.2 ▸ hd)
    exact hv.elim (fun h0 ↦ h (dir_eq_none.mp (h2.symm.trans h0))) fun h0 ↦ h0 (h2.trans h1.symm)

/-- From a vertex `w` at distance less than `n` from `v`, the `n`-th vertex of the ray
lies in the same direction as the flow itself. -/
lemma dir_ray (h : len v w < n) : dir w (ray f v n) = f w := by
  by_cases hn : ∀ m < n, f (ray f v m) ≠ none
  · obtain ⟨h1, h2⟩ := len_ray_and_mem_hull hn
    by_contra hc
    have hw : w ≠ ray f v n := by
      rintro rfl
      omega
    have h3 := apply_eq_dir hw.symm hc
    have := len_add_len_of_dir_ne (z := ray f v n) (x := v) (y := w) <| by
      rcases h2 with h2 | h2
      · rw [← ofVertex_apply, h2]
        exact fun h ↦ hw (dir_eq_none.mp h.symm).symm
      · exact h3 ▸ h2
    omega
  · push Not at hn
    obtain ⟨m, hm, hn⟩ := hn
    obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hm.le
    rw [ray_add, ray_eq_of_eq_none hn, ← ofVertex_apply, ← eq_ofVertex hn]

/-- The vertices on the ray from `v` to `f` are exactly those of the geodesic between them. -/
lemma ray_len_of_mem_hull (h : x ∈ hull (ofVertex v) f) : ray f v (len v x) = x := by
  induction hn : len v x generalizing v with
  | zero => exact len_eq_zero.mp hn
  | succ n ih =>
    have hvx : v ≠ x := by
      rintro rfl
      simp at hn
    have hd : dir x v ≠ f x := h.resolve_left (mt dir_eq_none.mp hvx.symm)
    obtain ⟨a, ha⟩ := Option.ne_none_iff_exists'.mp (mt dir_eq_none.mp hvx)
    have hs : ray f v (n + 1) = ray f (v * gen a) n := by
      rw [add_comm, ray_add, ray_succ, ray_zero, step, apply_eq_dir hvx hd, ha]; rfl
    have := len_eq_of_dir_eq ha
    rw [hs]
    refine ih ?_ (by omega)
    by_cases hx : v * gen a = x
    · exact .inl (dir_eq_none.mpr hx.symm)
    · exact .inr (by rwa [ofVertex_apply, dir_mul_gen_of_dir_eq ha hx])

lemma ray_ofVertex_len (x y : FreeGroup ι) : ray (ofVertex y) x (len x y) = y :=
  ray_len_of_mem_hull (by simp [mem_hull_ofVertex])

/-- Rays from different vertices to the same end merge. -/
lemma IsEnd.exists_ray_eq (h : ξ.IsEnd) (v w : FreeGroup ι) :
    ∃ m n, ∀ k, ray ξ v (m + k) = ray ξ w (n + k) := by
  set r := ray ξ v (len v w + 1) with hr
  suffices hm : r ∈ hull (ofVertex w) ξ from
    ⟨len v w + 1, len w r, fun k ↦ by
      rw [ray_add ξ v (len v w + 1) k, ray_add ξ w, ray_len_of_mem_hull hm]⟩
  by_contra hc
  simp only [mem_hull, not_or, not_not, ofVertex_apply] at hc
  have h1 := h.len_ray v (len v w + 1)
  rw [← hr] at h1
  have h2 : dir r v ≠ dir r w := by
    rw [hc.2]
    exact (ray_mem_hull ξ v _).resolve_left fun h0 ↦ by
      rw [ofVertex_apply, dir_eq_none, ← hr] at h0
      rw [h0, len_self] at h1
      omega
  have := len_add_len_of_dir_ne h2
  omega

omit [DecidableEq ι] in
lemma tendsto_iff {α : Type*} {l : Filter α} {u : α → Flow ι} :
    Tendsto u l (𝓝 f) ↔ ∀ v, ∀ᶠ i in l, u i v = f v := by
  refine ⟨fun h v ↦ h ((isOpen_setOf_apply v {f v}).mem_nhds rfl), fun h ↦ ?_⟩
  let _ : TopologicalSpace (Option (Letter ι)) := ⊥
  have : DiscreteTopology (Option (Letter ι)) := ⟨rfl⟩
  rw [nhds_iInf, tendsto_iInf]
  intro v
  rw [nhds_induced, tendsto_comap_iff, nhds_discrete, tendsto_pure]
  exact h v

omit [DecidableEq ι] in
/-- A map to the flows is continuous if, for each `v`, the direction from `v` is locally
constant. -/
lemma continuous_iff {X : Type*} [TopologicalSpace X] {u : X → Flow ι} :
    Continuous u ↔ ∀ x v, ∀ᶠ y in 𝓝 x, u y v = u x v := by
  simp_rw [continuous_iff_continuousAt, ContinuousAt, tendsto_iff]

instance : ContinuousConstSMul (FreeGroup ι) (Flow ι) where
  continuous_const_smul g :=
    continuous_iff.mpr fun f v ↦ (isOpen_setOf_apply (g⁻¹ * v) {f (g⁻¹ * v)}).mem_nhds rfl

lemma eventually_dir_ray (f : Flow ι) (v w : FreeGroup ι) :
    ∀ᶠ n in atTop, dir w (ray f v n) = f w :=
  (eventually_gt_atTop (len v w)).mono fun _ ↦ dir_ray

/-- The ray from `v` towards `f` converges to `f`. -/
lemma tendsto_ray (f : Flow ι) (v : FreeGroup ι) :
    Tendsto (fun n ↦ ofVertex (ray f v n)) atTop (𝓝 f) :=
  tendsto_iff.mpr fun w ↦ eventually_dir_ray f v w

lemma denseRange_ofVertex : DenseRange (ofVertex (ι := ι)) := fun f ↦
  mem_closure_of_tendsto (tendsto_ray f 1) (.of_forall fun _ ↦ ⟨_, rfl⟩)

end Gersten.Flow
