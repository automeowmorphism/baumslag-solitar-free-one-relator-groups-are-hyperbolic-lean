module

public import Gersten.Tree.Ray

/-!
# The boundary map of an injective homomorphism

An injective homomorphism `θ` between free groups of finite rank extends to the vertices and ends
of their Cayley trees. The reason is that `dir v (θ x)` depends only on the directions of `x` from
finitely many vertices. The extension `Flow.map θ hθ` sends geodesics uniformly close to geodesics.
-/

@[expose] public section

open Filter Topology

namespace Gersten

variable {κ ι : Type*} [Finite κ] [DecidableEq κ] [DecidableEq ι]
  {θ : FreeGroup κ →* FreeGroup ι}

/-- A homomorphism from a free group of finite rank is Lipschitz. -/
lemma exists_len_map_le (θ : FreeGroup κ →* FreeGroup ι) :
    ∃ R, ∀ x y, len (θ x) (θ y) ≤ R * len x y := by
  obtain ⟨R, hR⟩ := (Set.finite_range fun a ↦ len 1 (θ (gen a))).bddAbove
  refine ⟨R, fun x y ↦ ?_⟩
  induction hn : len x y generalizing x with
  | zero => simp [len_eq_zero.mp hn]
  | succ n ih =>
    obtain ⟨a, ha⟩ : ∃ a, dir x y = some a := Option.ne_none_iff_exists'.mp fun h0 ↦ by
      rw [dir_eq_none.mp h0, len_self] at hn
      omega
    have h1 := len_eq_of_dir_eq ha
    have h2 := ih (x * gen a) (by omega)
    have h3 : len (θ x) (θ (x * gen a)) ≤ R := by
      have : len 1 (θ (gen a)) ≤ R := hR ⟨a, rfl⟩
      rwa [← len_mul_left (θ x), mul_one, ← map_mul] at this
    have := len_triangle (θ x) (θ (x * gen a)) (θ y)
    rw [Nat.mul_succ]
    omega

variable [Finite ι]

omit [Finite κ] [DecidableEq κ] in
lemma finite_setOf_len_map_le (hθ : Function.Injective θ) (v : FreeGroup ι) (n : ℕ) :
    {x | len v (θ x) ≤ n}.Finite := (finite_setOf_len_le v n).preimage hθ.injOn

omit [Finite ι] in
/-- The image of a geodesic passes uniformly close to each vertex between the images of its
ends. -/
lemma exists_len_map_le_of_mem_hull (θ : FreeGroup κ →* FreeGroup ι) :
    ∃ R, ∀ x y w, w ∈ Flow.hull (.ofVertex (θ x)) (.ofVertex (θ y)) →
      ∃ v ∈ Flow.hull (.ofVertex x) (.ofVertex y), len w (θ v) ≤ R := by
  obtain ⟨R, hR⟩ := exists_len_map_le θ
  refine ⟨R, fun x y w hw ↦ ?_⟩
  obtain ⟨i, -, hi⟩ := Flow.exists_len_le_of_coarse_path (R := R) (n := len x y)
    (x := fun n ↦ θ (Flow.ray (.ofVertex y) x n)) (v := w)
    (fun i _ ↦ (hR _ _).trans (mul_le_of_le_one_right' (Flow.len_ray_succ_le _ x i)))
    (by simpa [Flow.ray_ofVertex_len] using hw)
  exact ⟨_, Flow.ray_mem_hull _ x i, hi⟩

/-- The direction of `θ x` from `v` depends only on the directions of `x` from finitely many
vertices. -/
lemma exists_finite_dir_map (hθ : Function.Injective θ) (v : FreeGroup ι) :
    ∃ B : Set (FreeGroup κ), B.Finite ∧
      ∀ x y, (∀ b ∈ B, dir b x = dir b y) → dir v (θ x) = dir v (θ y) := by
  obtain ⟨R, hR⟩ := exists_len_map_le_of_mem_hull θ
  refine ⟨_, finite_setOf_len_map_le hθ v R, fun x y h ↦ ?_⟩
  by_contra hc
  obtain ⟨b, hb, hb'⟩ := hR x y v (.inr hc)
  rcases hb with hb | hb
  · have h1 := dir_eq_none.mp hb
    have h2 := dir_eq_none.mp ((h b hb').symm.trans hb)
    exact hc (by rw [← h1, ← h2])
  · exact hb (h b hb')

namespace Flow

lemma exists_radius (hθ : Function.Injective θ) (v : FreeGroup ι) :
    ∃ N, ∀ (f : Flow κ), ∀ n ≥ N, dir v (θ (ray f 1 n)) = dir v (θ (ray f 1 N)) := by
  obtain ⟨B, hB, h⟩ := exists_finite_dir_map hθ v
  obtain ⟨N, hN⟩ := (hB.image (len 1)).bddAbove
  have key (f : Flow κ) (b) (hb : b ∈ B) (n) (hn : n ≥ N + 1) : dir b (ray f 1 n) = f b :=
    dir_ray (Nat.lt_of_le_of_lt (hN ⟨b, hb, rfl⟩) hn)
  exact ⟨N + 1, fun f n hn ↦ h _ _ fun b hb ↦ by rw [key f b hb n hn, key f b hb _ le_rfl]⟩

/-- The extension of an injective homomorphism to vertices and ends. The direction from `v` to
`map θ hθ f` is the eventual direction from `v` to `θ x`, as `x` runs along the ray from `1` to
`f`. -/
noncomputable def map (θ : FreeGroup κ →* FreeGroup ι) (hθ : Function.Injective θ) (f : Flow κ) :
    Flow ι where
  toFun v := dir v (θ (ray f 1 (exists_radius hθ v).choose))
  toFun_eq_some_iff' v a := by
    rw [← (exists_radius hθ v).choose_spec f _ (le_max_left _ (exists_radius hθ _).choose),
      ← (exists_radius hθ (v * gen a)).choose_spec f _ (le_max_right (exists_radius hθ v).choose _)]
    exact dir_eq_some_iff

variable (hθ : Function.Injective θ) {f p q : Flow κ}

lemma eventually_dir_map_ray (f : Flow κ) (v : FreeGroup ι) :
    ∀ᶠ n in atTop, dir v (θ (ray f 1 n)) = map θ hθ f v :=
  (eventually_ge_atTop _).mono fun n hn ↦ (exists_radius hθ v).choose_spec f n hn

/-- A flow and its image can be approximated by a vertex and its image, as seen from finitely many
vertices. -/
lemma exists_approx (f : Flow κ) {S : Set (FreeGroup κ)} {T : Set (FreeGroup ι)} (hS : S.Finite)
    (hT : T.Finite) : ∃ x, (∀ v ∈ S, dir v x = f v) ∧ ∀ w ∈ T, dir w (θ x) = map θ hθ f w := by
  obtain ⟨n, h⟩ := (((hS.eventually_all (l := atTop)).mpr fun v _ ↦ eventually_dir_ray f 1 v).and
    ((hT.eventually_all).mpr fun w _ ↦ eventually_dir_map_ray hθ f w)).exists
  exact ⟨_, h⟩

lemma continuous_map : Continuous (map θ hθ) := by
  refine continuous_iff.mpr fun f v ↦ ?_
  obtain ⟨B, hB, h⟩ := exists_finite_dir_map hθ v
  refine ((hB.eventually_all).mpr fun b _ ↦
    (isOpen_setOf_apply b {f b}).mem_nhds rfl).mono fun g hg ↦ ?_
  obtain ⟨x, hx, hx'⟩ := exists_approx hθ f hB (Set.finite_singleton v)
  obtain ⟨y, hy, hy'⟩ := exists_approx hθ g hB (Set.finite_singleton v)
  rw [← hx' v rfl, ← hy' v rfl]
  exact h _ _ fun b hb ↦ by rw [hx b hb, hy b hb, hg b hb]

@[simp] lemma map_ofVertex (x : FreeGroup κ) : map θ hθ (ofVertex x) = ofVertex (θ x) := by
  ext1 v
  obtain ⟨n, h1, h2⟩ := ((eventually_dir_map_ray hθ (ofVertex x) v).and
    (eventually_dir_ray (ofVertex x) 1 x)).exists
  have hx := dir_eq_none.mp (h2.trans (dir_self x))
  rw [← h1, ← hx, ofVertex_apply]

/-- The boundary map sends ends to ends and vertices to vertices. -/
@[simp] lemma isEnd_map : (map θ hθ f).IsEnd ↔ f.IsEnd := by
  refine ⟨fun h v hv ↦ h (θ v) (by simp [eq_ofVertex hv]), fun h v hv ↦ ?_⟩
  obtain ⟨n, h1, h2⟩ := ((eventually_dir_map_ray hθ f v).and
    ((tendsto_add_atTop_nat 1).eventually (eventually_dir_map_ray hθ f v))).exists
  rw [hv, dir_eq_none] at h1 h2
  exact n.succ_ne_self (h.ray_injective 1 (hθ (h2.symm.trans h1)))

omit [Finite κ] in
/-- Two continuous maps out of the flows agree if they agree on vertices. -/
private lemma eq_of_ofVertex {X : Type*} [TopologicalSpace X] [T2Space X] {u u' : Flow κ → X}
    (hu : Continuous u) (hu' : Continuous u') (h : ∀ x, u (ofVertex x) = u' (ofVertex x))
    (f : Flow κ) : u f = u' f :=
  congrFun (denseRange_ofVertex.equalizer hu hu' (funext h)) f

protected lemma map_smul (g : FreeGroup κ) (f : Flow κ) : map θ hθ (g • f) = θ g • map θ hθ f :=
  eq_of_ofVertex ((continuous_map hθ).comp (continuous_const_smul g))
    ((continuous_map hθ).const_smul (θ g)) (by simp) f

protected lemma map_id (f : Flow κ) : map (.id _) Function.injective_id f = f :=
  eq_of_ofVertex (continuous_map _) continuous_id (by simp) f

lemma map_map {μ : Type*} [Finite μ] [DecidableEq μ] {φ : FreeGroup ι →* FreeGroup μ}
    (hφ : Function.Injective φ) (f : Flow κ) :
    map φ hφ (map θ hθ f) = map (φ.comp θ) (hφ.comp hθ) f :=
  eq_of_ofVertex ((continuous_map hφ).comp (continuous_map hθ)) (continuous_map _) (by simp) f

/-- Conjugating `θ` by `g` translates its boundary map by `g`. This is false for vertices, because
`g * θ x * g⁻¹` is not `g * θ x`. -/
lemma map_conj (g : FreeGroup ι) (hf : f.IsEnd) :
    map ((MulAut.conj g).toMonoidHom.comp θ) ((MulAut.conj g).injective.comp hθ) f =
      g • map θ hθ f := by
  ext1 v
  have h : ∀ᶠ n in atTop, len 1 g⁻¹ < len v (g * θ (ray f 1 n)) := by
    have := (finite_setOf_len_le v (len 1 g⁻¹)).preimage
      ((mul_right_injective g).comp (hθ.comp (hf.ray_injective 1))).injOn
    filter_upwards [Nat.cofinite_eq_atTop ▸ this.eventually_cofinite_notMem] with n hn
    exact not_le.mp hn
  obtain ⟨n, h1, h2, h3⟩ := ((eventually_dir_map_ray
    (θ := (MulAut.conj g).toMonoidHom.comp θ) ((MulAut.conj g).injective.comp hθ) f v).and
    ((eventually_dir_map_ray hθ f (g⁻¹ * v)).and h)).exists
  rw [smul_apply, ← h1, ← h2, ← dir_mul_left g (g⁻¹ * v), mul_inv_cancel_left]
  refine (dir_eq_of_len_lt ?_).symm
  rw [← len_mul_left (g * θ (ray f 1 n)), mul_one] at h3
  exact h3

end Flow

/-- A geodesic between two images lifts to a coarse path. -/
private lemma exists_coarse_lift (hθ : Function.Injective θ) :
    ∃ C R, ∀ x y, ∃ u : ℕ → FreeGroup κ, u 0 = x ∧ u (len (θ x) (θ y)) = y ∧
      (∀ i, len (u i) (u (i + 1)) ≤ C) ∧
      ∀ i, ∃ w ∈ Flow.hull (.ofVertex (θ x)) (.ofVertex (θ y)), len (θ (u i)) w ≤ R := by
  obtain ⟨R, hR⟩ := exists_len_map_le_of_mem_hull θ
  obtain ⟨C, hC⟩ := ((finite_setOf_len_map_le hθ 1 (R + 1 + R)).image (len 1)).bddAbove
  refine ⟨C, R, fun x y ↦ ?_⟩
  set w := Flow.ray (.ofVertex (θ y)) (θ x)
  have h (i : ℕ) : ∃ u, len (w i) (θ u) ≤ R ∧ (i = 0 → u = x) ∧
      (i = len (θ x) (θ y) → u = y) := by
    by_cases h0 : i = 0
    · exact ⟨x, by simp [h0, w], fun _ ↦ rfl, fun h ↦ hθ (len_eq_zero.mp (h.symm.trans h0))⟩
    by_cases h1 : i = len (θ x) (θ y)
    · exact ⟨y, by simp [h1, w, Flow.ray_ofVertex_len], fun h ↦ absurd h h0, fun _ ↦ rfl⟩
    · obtain ⟨u, -, hu⟩ := hR x y (w i) (Flow.ray_mem_hull _ _ i)
      exact ⟨u, hu, fun h ↦ absurd h h0, fun h ↦ absurd h h1⟩
  choose u hu h0 h1 using h
  refine ⟨u, h0 0 rfl, h1 _ rfl, fun i ↦ ?_, fun i ↦
    ⟨w i, Flow.ray_mem_hull _ _ i, len_comm _ (w i) ▸ hu i⟩⟩
  have h2 : len (θ (u i)) (θ (u (i + 1))) ≤ R + 1 + R := by
    have h1 := len_triangle (θ (u i)) (w i) (θ (u (i + 1)))
    have h2 := len_triangle (w i) (w (i + 1)) (θ (u (i + 1)))
    have h3 : len (w i) (w (i + 1)) ≤ 1 := Flow.len_ray_succ_le _ _ i
    have h4 := hu i
    have h5 := hu (i + 1)
    rw [len_comm] at h4
    omega
  rw [← len_mul_left (u i)⁻¹, inv_mul_cancel]
  refine hC ⟨_, ?_, rfl⟩
  rw [← len_mul_left (θ (u i))⁻¹, inv_mul_cancel, ← map_inv, ← map_mul] at h2
  exact h2

/-- An injective homomorphism does not shrink distances by more than a constant factor. -/
lemma exists_len_le_mul_len_map (hθ : Function.Injective θ) :
    ∃ A, ∀ x y, len x y ≤ A * len (θ x) (θ y) := by
  obtain ⟨C, _, h⟩ := exists_coarse_lift hθ
  refine ⟨C, fun x y ↦ ?_⟩
  obtain ⟨u, h0, h1, hu, -⟩ := h x y
  have (n : ℕ) : len (u 0) (u n) ≤ C * n := by
    induction n with
    | zero => simp
    | succ n ih =>
      have := len_triangle (u 0) (u n) (u (n + 1))
      have := hu n
      rw [Nat.mul_succ]
      omega
  simpa only [h0, h1] using this (len (θ x) (θ y))

/-- The image of a geodesic is uniformly close to the geodesic between the images of its ends, and
conversely. -/
theorem exists_hull_map_near (hθ : Function.Injective θ) : ∃ D, ∀ p q : Flow κ,
    (∀ v ∈ Flow.hull p q, ∃ w ∈ Flow.hull (p.map θ hθ) (q.map θ hθ), len (θ v) w ≤ D) ∧
    ∀ w ∈ Flow.hull (p.map θ hθ) (q.map θ hθ), ∃ v ∈ Flow.hull p q, len (θ v) w ≤ D := by
  obtain ⟨K, hK⟩ := exists_len_map_le θ
  obtain ⟨S, hS⟩ := exists_len_map_le_of_mem_hull θ
  obtain ⟨C, R, hC⟩ := exists_coarse_lift hθ
  refine ⟨K * C + R + S, fun p q ↦ ⟨fun v hv ↦ ?_, fun w hw ↦ ?_⟩⟩
  · have hT := finite_setOf_len_le (θ v) (K * C + R + S)
    obtain ⟨x, hx, hx'⟩ := Flow.exists_approx hθ p (Set.finite_singleton v) hT
    obtain ⟨y, hy, hy'⟩ := Flow.exists_approx hθ q (Set.finite_singleton v) hT
    obtain ⟨u, h0, h1, hu, hw⟩ := hC x y
    obtain ⟨i, -, hi⟩ := Flow.exists_len_le_of_coarse_path (v := v) (n := len (θ x) (θ y))
      (fun i _ ↦ hu i) (by
        rwa [h0, h1, Flow.mem_hull, Flow.ofVertex_apply, Flow.ofVertex_apply, hx v rfl, hy v rfl])
    obtain ⟨w, hw, hwi⟩ := hw i
    have h2 := (hK v (u i)).trans (Nat.mul_le_mul_left K hi)
    have h3 := len_triangle (θ v) (θ (u i)) w
    have h4 : len (θ v) w ≤ K * C + R + S := by omega
    refine ⟨w, ?_, h4⟩
    rwa [Flow.mem_hull, Flow.ofVertex_apply, Flow.ofVertex_apply, hx' w h4, hy' w h4] at hw
  · have hT := finite_setOf_len_map_le hθ w S
    obtain ⟨x, hx, hx'⟩ := Flow.exists_approx hθ p hT (Set.finite_singleton w)
    obtain ⟨y, hy, hy'⟩ := Flow.exists_approx hθ q hT (Set.finite_singleton w)
    obtain ⟨v, hv, hvw⟩ := hS x y w (by
      rwa [Flow.mem_hull, Flow.ofVertex_apply, Flow.ofVertex_apply, hx' w rfl, hy' w rfl])
    refine ⟨v, ?_, by rw [len_comm]; omega⟩
    rwa [Flow.mem_hull, Flow.ofVertex_apply, Flow.ofVertex_apply, hx v hvw, hy v hvw] at hv

namespace Flow

lemma map_injective (hθ : Function.Injective θ) : Function.Injective (map θ hθ) := by
  intro f g h
  by_cases hf : f.IsEnd
  · by_contra hfg
    obtain ⟨v, hv⟩ : ∃ v, f v ≠ g v := by
      by_contra! hc
      exact hfg (ext' hc)
    obtain ⟨D, hD⟩ := exists_hull_map_near hθ
    obtain ⟨w, hw, -⟩ := (hD f g).1 v (.inr hv)
    exact hw.elim ((isEnd_map hθ).mpr hf w) fun h' ↦ h' (h ▸ rfl)
  · have hg : ¬ g.IsEnd := by rwa [← isEnd_map hθ, ← h, isEnd_map hθ]
    simp only [IsEnd, not_forall, not_not] at hf hg
    obtain ⟨x, hx⟩ := hf
    obtain ⟨y, hy⟩ := hg
    rw [eq_ofVertex hx, eq_ofVertex hy, map_ofVertex, map_ofVertex] at h
    have : dir (θ x) (θ x) = dir (θ x) (θ y) := congrArg (fun f : Flow ι ↦ f (θ x)) h
    rw [dir_self, eq_comm, dir_eq_none] at this
    rw [eq_ofVertex hx, eq_ofVertex hy, hθ this]

end Flow

end Gersten
