module

public import Gersten.Current.Basic
public import Gersten.Tree.LimitSet

/-!
# Points near a line

We use pairs `p` of flows as lines, with vertex set `hull p.1 p.2`. This file proves the part
of `exp:transport` that we need: a vertex near a line stays near it under a pair of embeddings. It
also proves that two vertices near a line have the middle of their connecting segment on the line.
-/

@[expose] public section

namespace Gersten.Flow

variable {ι κ : Type*} [DecidableEq ι] [DecidableEq κ]

/-- The vertex `x` is within distance `D` of the line `p`. -/
def Near (D : ℕ) (p : Flow ι × Flow ι) (x : FreeGroup ι) : Prop :=
  ∃ w ∈ hull p.1 p.2, len x w ≤ D

variable {D D' : ℕ} {p : Flow ι × Flow ι} {g o w x y : FreeGroup ι}

lemma Near.mono (h : Near D p x) (hD : D ≤ D') : Near D' p x :=
  h.imp fun _ hw ↦ ⟨hw.1, hw.2.trans hD⟩

lemma near_smul : Near D (g • p) (g * x) ↔ Near D p x := by
  constructor
  · rintro ⟨w, hw, h⟩
    refine ⟨g⁻¹ * w, mem_hull_smul.mp hw, ?_⟩
    rwa [← len_mul_left g, mul_inv_cancel_left]
  · rintro ⟨w, hw, h⟩
    exact ⟨g * w, mem_hull_smul.mpr (by simpa using hw), by rwa [len_mul_left]⟩

lemma near_swap : Near D p.swap x ↔ Near D p x := by
  simp only [Near, Prod.fst_swap, Prod.snd_swap, hull_comm]

/-- The tree observation before `exp:trimming`: the middle of a segment between two vertices near a
line lies on the line. -/
lemma mem_hull_of_near (hx : Near D p x) (hy : Near D p y)
    (hw : w ∈ hull (ofVertex x) (ofVertex y)) (hxw : D < len x w) (hyw : D < len y w) :
    w ∈ hull p.1 p.2 := by
  obtain ⟨x', hx', hxx'⟩ := hx
  obtain ⟨y', hy', hyy'⟩ := hy
  rcases hull_subset_union _ _ (ofVertex x') hw with h | h
  · rw [mem_hull_ofVertex] at h
    omega
  rcases hull_subset_union _ _ (ofVertex y') h with h | h
  · exact mem_hull_of_between hx' hy' (mem_hull_ofVertex.mp h)
  · rw [mem_hull_ofVertex, len_comm y' w, len_comm w y, len_comm y' y] at h
    omega

lemma len_ray_le (f : Flow ι) (v : FreeGroup ι) (n : ℕ) : len v (ray f v n) ≤ n := by
  induction n with
  | zero => simp
  | succ n ih =>
    have := len_triangle v (ray f v n) (ray f v (n + 1))
    have := len_ray_succ_le f v n
    omega

/-- Of three vertices on a line, `w` lies between `x` and `y` if it is closer to some vertex
between them than to `x` and `y`. -/
lemma mem_hull_of_len_lt (hw : w ∈ hull p.1 p.2) (hx : x ∈ hull p.1 p.2) (hy : y ∈ hull p.1 p.2)
    (ho : o ∈ hull (ofVertex x) (ofVertex y)) (hox : len w o < len w x) (hoy : len w o < len w y) :
    w ∈ hull (ofVertex x) (ofVertex y) := by
  by_contra hc
  simp only [mem_hull, ofVertex_apply, dir_eq_none, not_or, not_not] at hc
  obtain ⟨hwx, hdir⟩ := hc
  have hwy : w ≠ y := by rintro rfl; simp at hoy
  -- Both `x` and `y` lie on the same ray from `w`.
  have key (r s : Flow ι) (hrs : ∀ z ∈ hull p.1 p.2, r z = none ∨ r z ≠ s z)
      (h : dir w x = r w) : False := by
    have hs : dir w x ≠ s w := by
      rw [h]
      refine (hrs w hw).resolve_left fun h0 ↦ hwx ?_
      rwa [h0, dir_eq_none] at h
    have on {z : FreeGroup ι} (hz : z ∈ hull p.1 p.2) (hzw : z ≠ w) (hd : dir w z = dir w x) :
        z ∈ hull (ofVertex w) r := by
      refine .inr ?_
      rw [ofVertex_apply, ← apply_eq_dir hzw (hd ▸ hs)]
      rcases hrs z hz with h0 | h0
      · rw [h0, apply_eq_dir hzw (hd ▸ hs)]
        exact fun h1 ↦ hzw (dir_eq_none.mp h1)
      · exact h0.symm
    have hx' := on hx (Ne.symm hwx) rfl
    have hy' := on hy (Ne.symm hwy) hdir.symm
    have ho' : o ∈ hull (ofVertex w) r := by
      rcases hull_subset_union _ _ (ofVertex w) ho with h | h
      · exact mem_hull_of_between (v := w) (.inl (by simp)) hx' (by
          rw [mem_hull_ofVertex] at h; rw [len_comm w o, len_comm o x, len_comm w x]; omega)
      · exact mem_hull_of_between (v := w) (.inl (by simp)) hy' (mem_hull_ofVertex.mp h)
    have ex := ray_len_of_mem_hull hx'
    have ey := ray_len_of_mem_hull hy'
    have eo := ray_len_of_mem_hull ho'
    have dist {u z : FreeGroup ι} (hu : ray r w (len w u) = u) (hz : ray r w (len w z) = z)
        (huz : len w u ≤ len w z) : len w u + len u z = len w z := by
      have h1 : len u z ≤ len w z - len w u := by
        conv_lhs => rw [← hz, ← Nat.add_sub_of_le huz, ray_add, hu]
        exact len_ray_le r u _
      have := len_triangle w u z
      omega
    have h1 := dist eo ex hox.le
    have h2 := dist eo ey hoy.le
    have h3 := mem_hull_ofVertex.mp ho
    rw [len_comm x o] at h3
    rcases le_total (len w x) (len w y) with h | h
    · have := dist ex ey h
      omega
    · have := dist ey ex h
      rw [len_comm y x] at this
      omega
  by_cases h : dir w x = p.1 w
  · exact key p.1 p.2 (fun z hz ↦ hz) h
  · refine key p.2 p.1 (fun z hz ↦ ?_) ?_
    · rwa [hull_comm] at hz
    · by_contra h2
      have e1 := apply_eq_dir (Ne.symm hwx) h
      have e2 := apply_eq_dir (Ne.symm hwx) h2
      rcases hx with hx | hx
      · exact hwx (dir_eq_none.mp (e1.symm.trans hx)).symm
      · exact hx (e1.trans e2.symm)

/-- If every vertex of a line is close to `E`, then its ends are limit points of `E`. -/
lemma mem_limitSet_of_near [Finite ι] {E : Subgroup (FreeGroup ι)} {p q : Flow ι} (hp : p.IsEnd)
    (ho : o ∈ hull p q) (h : ∀ w ∈ hull p q, ∃ e ∈ E, len w e ≤ D) : p ∈ limitSet E :=
  ⟨hp, hp.mem_closure_of_near (S := hull p q) (mem_closure_of_tendsto (tendsto_ray p o)
    (.of_forall fun n ↦ ⟨_, hull_comm q p ▸ ray_mem_hull_of_mem (hull_comm p q ▸ ho) n, rfl⟩)) D h⟩

variable [Finite ι] [Finite κ]

lemma isClopen_setOf_near (D : ℕ) (x : FreeGroup ι) : IsClopen {p : Flow ι × Flow ι | Near D p x} := by
  have : {p : Flow ι × Flow ι | Near D p x} =
      ⋃ w ∈ {w | len x w ≤ D}, {p : Flow ι × Flow ι | w ∈ hull p.1 p.2} := by
    ext p
    simp [Near, and_comm]
  rw [this]
  exact (finite_setOf_len_le x D).isClopen_biUnion fun w _ ↦ isClopen_through w

/-- The first part of `exp:transport`. A vertex near a line stays near it if we change the
embedding. -/
lemma exists_near_map {θ θ' : FreeGroup κ →* FreeGroup ι} (hθ : Function.Injective θ)
    (hθ' : Function.Injective θ') (D : ℕ) : ∃ D', ∀ (p : Flow κ × Flow κ) (x : FreeGroup κ),
      Near D (p.1.map θ hθ, p.2.map θ hθ) (θ x) →
        Near D' (p.1.map θ' hθ', p.2.map θ' hθ') (θ' x) := by
  obtain ⟨D₁, h₁⟩ := exists_hull_map_near hθ
  obtain ⟨D₂, h₂⟩ := exists_hull_map_near hθ'
  obtain ⟨A, hA⟩ := exists_len_le_mul_len_map hθ
  obtain ⟨R, hR⟩ := exists_len_map_le θ'
  refine ⟨R * (A * (D + D₁)) + D₂, fun p x ⟨w, hw, hxw⟩ ↦ ?_⟩
  obtain ⟨v, hv, hvw⟩ := (h₁ p.1 p.2).2 w hw
  obtain ⟨w', hw', hvw'⟩ := (h₂ p.1 p.2).1 v hv
  refine ⟨w', hw', ?_⟩
  have e1 := len_triangle (θ x) w (θ v)
  rw [len_comm w] at e1
  have e2 : len x v ≤ A * (D + D₁) := (hA x v).trans (Nat.mul_le_mul_left _ (by omega))
  have e3 := (hR x v).trans (Nat.mul_le_mul_left R e2)
  have := len_triangle (θ' x) (θ' v) w'
  omega

end Gersten.Flow
