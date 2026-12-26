module

public import Gersten.System.Return
public import Gersten.Tree.Near

/-!
# Finite failure of an expanding return

This file proves a replacement for `exp:trimming` and a part of `exp:finite-failure`. Lines of the
support that follow a long segment of the path stabilizer `M` are moved by the return map. The
segment grows by a factor of at least two and the measure does not drop, so at some time a line of
the support leaves the domain of the return map. The paper finds a periodic axis at this point; we
do this later, in the two places where it is used.
-/

@[expose] public section

open MeasureTheory Filter Topology
open scoped Pointwise ENNReal

namespace Gersten

variable {ι κ G : Type*} [Finite ι] [DecidableEq ι] [Finite κ] [DecidableEq κ] [Group G]
  {μ : Current ι}

open Flow

section Tree

variable {θ : FreeGroup κ →* FreeGroup ι}

/-- Let `1` be the middle of a long segment, and let the line `p` pass near the images of both of
its ends. Then `p` passes near `1`, and a large part of `p` stays near the image of `θ`. -/
lemma exists_near_one (hθ : Function.Injective θ) (Q : ℕ) : ∃ D, ∀ r, ∃ N, ∀ (p : Flow ι × Flow ι)
    (x y : FreeGroup κ), 1 ∈ hull (ofVertex x) (ofVertex y) → N ≤ len 1 x → N ≤ len 1 y →
      Near Q p (θ x) → Near Q p (θ y) → Near D p 1 ∧
        ∀ w ∈ hull p.1 p.2, len 1 w ≤ r → ∃ e ∈ θ.range, len w e ≤ D := by
  obtain ⟨D, hD⟩ := exists_hull_map_near hθ
  obtain ⟨A, hA⟩ := exists_len_le_mul_len_map hθ
  refine ⟨D, fun r ↦ ⟨A * (2 * r + 2 * D + 2 * Q + 1) + 1, fun p x y h1 hx hy hpx hpy ↦ ?_⟩⟩
  have far {z : FreeGroup κ} (hz : A * (2 * r + 2 * D + 2 * Q + 1) + 1 ≤ len 1 z) :
      2 * r + 2 * D + 2 * Q + 1 < len 1 (θ z) := by
    by_contra! h
    have := hA 1 z
    rw [map_one] at this
    have := this.trans (Nat.mul_le_mul_left A h)
    omega
  replace hx := far hx
  replace hy := far hy
  obtain ⟨o, ho, h1o⟩ := (hD (ofVertex x) (ofVertex y)).1 1 h1
  rw [map_ofVertex, map_ofVertex] at ho
  rw [map_one] at h1o
  have t1 := len_triangle 1 o (θ x)
  have t2 := len_triangle 1 o (θ y)
  have hop : o ∈ hull p.1 p.2 := mem_hull_of_near hpx hpy ho
    (by rw [len_comm]; omega) (by rw [len_comm]; omega)
  refine ⟨⟨o, hop, h1o⟩, fun w hw hwr ↦ ?_⟩
  obtain ⟨x', hx', hxx'⟩ := hpx
  obtain ⟨y', hy', hyy'⟩ := hpy
  have t3 := len_triangle w 1 o
  have t4 := len_triangle 1 x' (θ x)
  have t5 := len_triangle 1 y' (θ y)
  have t6 := len_triangle 1 w x'
  have t7 := len_triangle 1 w y'
  rw [len_comm w 1] at t3
  rw [len_comm x'] at t4
  rw [len_comm y'] at t5
  have ho' : o ∈ hull (ofVertex x') (ofVertex y') :=
    mem_hull_of_near (p := (ofVertex x', ofVertex y')) (D := Q)
      ⟨x', by simp [mem_hull_ofVertex], hxx'⟩ ⟨y', by simp [mem_hull_ofVertex], hyy'⟩ ho
      (by rw [len_comm]; omega) (by rw [len_comm]; omega)
  have hw' := mem_hull_of_len_lt hw hx' hy' ho' (by omega) (by omega)
  have hw'' : w ∈ hull (ofVertex (θ x)) (ofVertex (θ y)) :=
    mem_hull_of_near (p := (ofVertex (θ x), ofVertex (θ y))) (D := Q)
      ⟨θ x, by simp [mem_hull_ofVertex], by rwa [len_comm]⟩
      ⟨θ y, by simp [mem_hull_ofVertex], by rwa [len_comm]⟩ hw'
      (by rw [len_comm]; omega) (by rw [len_comm]; omega)
  rw [← map_ofVertex hθ, ← map_ofVertex hθ] at hw''
  obtain ⟨v, -, hv⟩ := (hD _ _).2 w hw''
  exact ⟨θ v, ⟨v, rfl⟩, by rwa [len_comm]⟩

/-- A replacement for `exp:trimming`, for segments. If a line passes near the ends of the image of a
segment, then it passes near the image of the rest of the segment, except for a bounded part at both
ends. The new bound `Q` does not depend on the old one. -/
lemma exists_trim (hθ : Function.Injective θ) : ∃ Q, ∀ C, ∃ R, ∀ (p : Flow ι × Flow ι)
    (x y z : FreeGroup κ), z ∈ hull (ofVertex x) (ofVertex y) → R ≤ len x z → R ≤ len y z →
      Near C p (θ x) → Near C p (θ y) → Near Q p (θ z) := by
  obtain ⟨D, hD⟩ := exists_hull_map_near hθ
  obtain ⟨A, hA⟩ := exists_len_le_mul_len_map hθ
  refine ⟨D, fun C ↦ ⟨A * (C + D) + 1, fun p x y z hz hxz hyz hx hy ↦ ?_⟩⟩
  have far {x : FreeGroup κ} (hx : A * (C + D) + 1 ≤ len x z) : C + D < len (θ x) (θ z) := by
    by_contra! h
    have := (hA x z).trans (Nat.mul_le_mul_left A h)
    omega
  obtain ⟨w, hw, hzw⟩ := (hD _ _).1 z hz
  rw [map_ofVertex, map_ofVertex] at hw
  have t1 := len_triangle (θ x) w (θ z)
  have t2 := len_triangle (θ y) w (θ z)
  have := far hxz
  have := far hyz
  rw [len_comm w] at t1 t2
  exact ⟨w, mem_hull_of_near hx hy hw (by omega) (by omega), hzw⟩

omit [Finite κ] in
/-- The segment that remains after deleting `R` edges at both ends. -/
lemma exists_shorten (x y : FreeGroup κ) {R : ℕ} (h : 2 * R ≤ len x y) : ∃ x' y',
    x' ∈ hull (ofVertex x) (ofVertex y) ∧ y' ∈ hull (ofVertex x) (ofVertex y) ∧
      R = len x x' ∧ R ≤ len y x' ∧ R ≤ len x y' ∧ R = len y y' ∧ len x y = len x' y' + 2 * R := by
  have on n (hn : n ≤ len x y) : len x (ray (ofVertex y) x n) = n ∧
      ray (ofVertex y) x n ∈ hull (ofVertex x) (ofVertex y) := by
    refine len_ray_and_mem_hull fun m hm h0 ↦ ?_
    rw [ofVertex_apply, dir_eq_none] at h0
    have := h0 ▸ len_ray_le (ofVertex y) x m
    omega
  obtain ⟨h1, h2⟩ := on R (by omega)
  obtain ⟨h3, h4⟩ := on (len x y - R) (by omega)
  refine ⟨_, _, h2, h4, h1.symm, ?_, by omega, ?_, ?_⟩
  · have := mem_hull_ofVertex.mp h2
    rw [len_comm (ray _ _ _) y] at this
    omega
  · have := mem_hull_ofVertex.mp h4
    rw [len_comm (ray _ _ _) y] at this
    omega
  · have e : len (ray (ofVertex y) x R) (ray (ofVertex y) x (len x y - R)) ≤ len x y - R - R := by
      conv_lhs => rw [show len x y - R = R + (len x y - R - R) by omega, ray_add]
      exact len_ray_le _ _ _
    have := len_triangle x (ray (ofVertex y) x R) (ray (ofVertex y) x (len x y - R))
    omega

end Tree

section Measure

lemma measure_near_lt_top (μ : Current ι) (D : ℕ) (x : FreeGroup ι) :
    μ.toMeasure {p | Near D p x} < ∞ := by
  refine (measure_mono (t := ⋃ w ∈ {w | len x w ≤ D}, through w) ?_).trans_lt ?_
  · rintro p ⟨w, hw, h⟩
    exact Set.mem_biUnion h hw
  · refine measure_biUnion_lt_top (finite_setOf_len_le x D) fun w _ ↦ ?_
    rw [μ.measure_through]
    exact μ.mass_lt_top

omit [DecidableEq ι] in
lemma measure_smul_set (μ : Current ι) (g : FreeGroup ι) {s : Set (Flow ι × Flow ι)}
    (hs : MeasurableSet s) : μ.toMeasure ((g • ·) ⁻¹' s) = μ.toMeasure s := by
  conv_rhs => rw [← μ.map_smul g]
  rw [Measure.map_apply (by fun_prop) hs]

variable {a : FreeGroup κ →* FreeGroup ι} {ha : Function.Injective a}

lemma measure_limitSet_eq_zero (h0 : (μ.comap a ha).mass = 0) :
    μ.toMeasure {p | p.1 ∈ limitSet a.range ∧ p.2 ∈ limitSet a.range} = 0 := by
  have : Countable κ := Finite.to_countable
  have : Countable (FreeGroup κ) := Quot.mk_surjective.countable
  have h : (μ.comap a ha).toMeasure Set.univ = 0 := by
    refine measure_mono_null (t := (⋃ v, through v)ᶜ ∪ ⋃ v, through v)
      (Set.compl_union_self _).superset
      (measure_union_null ?_ (measure_iUnion_null fun v ↦ by rwa [Current.measure_through]))
    exact ae_iff.mp ((μ.comap a ha).ae_mem_through.mono fun _ h ↦ Set.mem_iUnion.mpr h)
  rw [Current.comap_apply] at h
  refine measure_mono_null ?_ h
  rintro ⟨p, q⟩ ⟨hp, hq⟩
  rw [limitSet_range ha] at hp hq
  obtain ⟨p, -, rfl⟩ := hp
  obtain ⟨q, -, rfl⟩ := hq
  exact ⟨(p, q), trivial, rfl⟩

/-- If almost no line has both ends in the limit set of the image of `a`, then few lines follow a
long segment of this image. -/
lemma exists_measure_near_lt (hμ : μ.IsLine) (h0 : (μ.comap a ha).mass = 0) (Q : ℕ) {δ : ℝ≥0∞}
    (hδ : δ ≠ 0) : ∃ N, ∀ x y, N ≤ len x y →
      μ.toMeasure {p | Near Q p (a x) ∧ Near Q p (a y)} < δ := by
  obtain ⟨D, hD⟩ := exists_near_one ha Q
  by_contra! hc
  -- Center the segments at `1`.
  have hc' (n : ℕ) : ∃ x y : FreeGroup κ, 1 ∈ hull (ofVertex x) (ofVertex y) ∧ n ≤ len 1 x ∧
      n ≤ len 1 y ∧ δ ≤ μ.toMeasure {p | Near Q p (a x) ∧ Near Q p (a y)} := by
    obtain ⟨x, y, hxy, h⟩ := hc (2 * n)
    obtain ⟨m, -, hm, -, h1, h2, -⟩ := exists_shorten x y hxy
    refine ⟨m⁻¹ * x, m⁻¹ * y, ?_, ?_, ?_, h.trans_eq ?_⟩
    · rw [← smul_ofVertex, ← smul_ofVertex, mem_hull_smul]
      simpa using hm
    · rw [← len_mul_left m, mul_one, mul_inv_cancel_left, len_comm]
      exact h1.le
    · rwa [← len_mul_left m, mul_one, mul_inv_cancel_left, len_comm]
    · refine (measure_smul_set μ (a m)⁻¹ (s := {p | Near Q p (a (m⁻¹ * x)) ∧
        Near Q p (a (m⁻¹ * y))}) (((isClopen_setOf_near Q _).inter
        (isClopen_setOf_near Q _)).isOpen.measurableSet)).symm.trans ?_ |>.symm
      congr 1
      ext p
      simp only [map_mul, map_inv]
      exact and_congr (near_smul (g := (a m)⁻¹)) (near_smul (g := (a m)⁻¹))
  choose x y h1 hx hy hle using hc'
  let B (n : ℕ) : Set (Flow ι × Flow ι) :=
    ⋃ m ≥ n, {p | Near Q p (a (x m)) ∧ Near Q p (a (y m))}
  have hBm n : MeasurableSet (B n) := .biUnion (Set.to_countable _) fun m _ ↦
    ((isClopen_setOf_near Q _).inter (isClopen_setOf_near Q _)).isOpen.measurableSet
  have hanti : Antitone B := fun m n hmn p hp ↦ by
    obtain ⟨k, hk, h⟩ := Set.mem_iUnion₂.mp hp
    exact Set.mem_iUnion₂.mpr ⟨k, hmn.trans hk, h⟩
  obtain ⟨N, hN⟩ := hD 0
  have hfin : μ.toMeasure (B N) ≠ ∞ := by
    refine ((measure_mono fun p hp ↦ ?_).trans_lt (measure_near_lt_top μ D 1)).ne
    obtain ⟨m, hm, h2, h3⟩ := Set.mem_iUnion₂.mp hp
    exact (hN p _ _ (h1 m) (le_trans hm (hx m)) (le_trans hm (hy m)) h2 h3).1
  have hlim : δ ≤ μ.toMeasure (⋂ n, B n) := by
    refine ge_of_tendsto' (tendsto_measure_iInter_atTop (fun n ↦ (hBm n).nullMeasurableSet)
      hanti ⟨N, hfin⟩) fun n ↦ (hle n).trans (measure_mono ?_)
    exact fun p hp ↦ Set.mem_iUnion₂.mpr ⟨n, le_rfl, hp⟩
  refine hδ (le_antisymm (hlim.trans ?_) zero_le)
  refine (measure_mono_ae (hμ.mono fun p hp hB ↦ ?_)).trans_eq (measure_limitSet_eq_zero h0)
  have hnear : ∀ w ∈ hull p.1 p.2, ∃ e ∈ a.range, len w e ≤ D := fun w hw ↦ by
    obtain ⟨N, hN⟩ := hD (len 1 w)
    obtain ⟨m, hm, h2, h3⟩ := Set.mem_iUnion₂.mp (Set.mem_iInter.mp hB N)
    exact (hN p _ _ (h1 m) (le_trans hm (hx m)) (le_trans hm (hy m)) h2 h3).2 w hw le_rfl
  obtain ⟨m, -, ⟨o, ho, -⟩, -⟩ := Set.mem_iUnion₂.mp (Set.mem_iInter.mp hB 0)
  exact ⟨mem_limitSet_of_near hp.1 ho hnear,
    mem_limitSet_of_near hp.2.1 (hull_comm _ _ ▸ ho) fun w hw ↦ hnear w (hull_comm _ _ ▸ hw)⟩

end Measure

variable {f : FreeGroup ι →* G} {t : G} {height : G →* Multiplicative ℤ} {E : ℤ → G ⧸ f.range}
  {k : ℕ} {a : FreeGroup (Fin k) →* FreeGroup ι} {ha : Function.Injective a}
  {β γ : MulAut (FreeGroup (Fin k))} {q : ℕ} {v : G} {l : ℝ}

/-- The return map `γ`, forwards or backwards, extends from the path stabilizer to the stabilizer
of a window, and there it preserves the current. -/
private lemma IsReturn.exists_param (hS : IsSystem f t height) (hμ : IsStationary f t μ)
    (hE : IsPath f t E) (hR : IsReturn μ E a ha β q v l) (hγ : γ = β ∨ γ = β⁻¹) :
    ∃ (m : ℕ) (θ θ' : FreeGroup (Fin m) →* FreeGroup ι) (hθ : Function.Injective θ)
      (hθ' : Function.Injective θ'), θ.range = windowStab q q E ∧
        μ.comap θ hθ = μ.comap θ' hθ' ∧ ∀ x, ∃ y, θ y = a x ∧ θ' y = a (γ x) := by
  obtain ⟨m, θ, hθ, hrange⟩ := exists_injective_range_eq (hS.fg_windowStab (hE q))
  obtain ⟨s, h, hs, hEs, hγ⟩ : ∃ (s : ℤ) (h : G), s ∈ Set.Icc (-q : ℤ) q ∧ E s = h ∧
      ∀ x, f (a (γ x)) = h⁻¹ * f (a x) * h := by
    rcases hγ with rfl | rfl
    · refine ⟨q, v, ⟨by omega, le_rfl⟩, ?_, hR.apply_eq⟩
      rw [← zero_add (q : ℤ), ← hR.smul_eq, (hE 0).zero, MulAction.Quotient.smul_mk]
      simp
    · refine ⟨-q, v⁻¹, ⟨le_rfl, by omega⟩, ?_, fun x ↦ ?_⟩
      · have := hR.smul_eq (-q)
        rw [neg_add_cancel, (hE 0).zero] at this
        rw [eq_inv_smul_iff.mpr this, MulAction.Quotient.smul_mk]
        simp
      · have := hR.apply_eq (β⁻¹ x)
        rw [MulAut.apply_inv_self] at this
        rw [this]
        group
  have hconj x : ∃ y, f y = h⁻¹ * f (θ x) * h := by
    have hx : f (θ x) • E s = E s := (hrange ▸ ⟨x, rfl⟩ : θ x ∈ windowStab q q E) s hs
    rw [hEs, MulAction.Quotient.smul_mk, eq_comm, QuotientGroup.eq] at hx
    simpa [mul_assoc] using hx
  choose g hg using hconj
  let θ' : FreeGroup (Fin m) →* FreeGroup ι := .mk' g fun x y ↦ hS.injective (by
    simp only [map_mul, hg]
    group)
  have hθ' : Function.Injective θ' := fun x y hxy ↦ hθ (hS.injective (by
    have : h⁻¹ * f (θ x) * h = h⁻¹ * f (θ y) * h := by rw [← hg, ← hg]; exact congrArg f hxy
    simpa using this))
  refine ⟨m, θ, θ', hθ, hθ', hrange, ?_, fun x ↦ ?_⟩
  · refine hμ.comap_eq hS (hE q) hs hEs hθ hθ' (fun x ↦ ?_) hrange.le
    change _ = h * f (g x) * h⁻¹
    rw [hg]
    group
  · obtain ⟨y, hy⟩ : a x ∈ θ.range := by
      rw [hrange]
      exact pathStab_le q q (hR.range_eq ▸ ⟨x, rfl⟩)
    exact ⟨y, hy, hS.injective ((hg y).trans (by rw [hy, hγ]))⟩

/-- Some line of the support passes near the images of `x` and `y` but does not have both ends in
the limit set of the stabilizer of the window that defines the return map. -/
def Fails (μ : Current ι) (E : ℤ → G ⧸ f.range) (a : FreeGroup (Fin k) →* FreeGroup ι) (q Q : ℕ)
    (x y : FreeGroup (Fin k)) : Prop :=
  ∃ p ∈ supportLines μ, Near Q p (a x) ∧ Near Q p (a y) ∧
    ¬(p.1 ∈ limitSet (windowStab q q E) ∧ p.2 ∈ limitSet (windowStab q q E))

/-- One step of the return map, in place of `exp:trimming`. -/
private lemma IsReturn.exists_step (hS : IsSystem f t height) (hμ : IsStationary f t μ)
    (hE : IsPath f t E) (hR : IsReturn μ E a ha β q v l) (hγ : γ = β ∨ γ = β⁻¹) :
    ∃ Q₀, ∀ Q, ∃ R, ∀ x y x' y', x' ∈ hull (ofVertex (γ x)) (ofVertex (γ y)) →
      y' ∈ hull (ofVertex (γ x)) (ofVertex (γ y)) → R ≤ len (γ x) x' → R ≤ len (γ y) x' →
      R ≤ len (γ x) y' → R ≤ len (γ y) y' → ¬Fails μ E a q Q x y →
        μ.toMeasure {p | Near Q p (a x) ∧ Near Q p (a y)} ≤
          μ.toMeasure {p | Near Q₀ p (a x') ∧ Near Q₀ p (a y')} := by
  obtain ⟨m, θ, θ', hθ, hθ', hrange, hcomap, hγa⟩ := hR.exists_param hS hμ hE hγ
  obtain ⟨Q₀, hQ₀⟩ := exists_trim ha
  refine ⟨Q₀, fun Q ↦ ?_⟩
  obtain ⟨C, hC⟩ := exists_near_map hθ hθ' Q
  obtain ⟨R, hR⟩ := hQ₀ C
  refine ⟨R, fun x y x' y' hx' hy' h1 h2 h3 h4 hF ↦ ?_⟩
  obtain ⟨x₁, hx₁, hx₂⟩ := hγa x
  obtain ⟨y₁, hy₁, hy₂⟩ := hγa y
  let S : Set (Flow (Fin m) × Flow (Fin m)) := {p | Near Q (p.1.map θ hθ, p.2.map θ hθ) (a x) ∧
    Near Q (p.1.map θ hθ, p.2.map θ hθ) (a y)}
  calc
    _ ≤ μ.toMeasure (Prod.map (Flow.map θ hθ) (Flow.map θ hθ) '' S) := by
      refine measure_mono_ae ((ae_mem_supportLines μ).mono fun p hp h ↦ ?_)
      have hW : p.1 ∈ limitSet θ.range ∧ p.2 ∈ limitSet θ.range := by
        by_contra hc
        exact hF ⟨p, hp, h.1, h.2, by rwa [← hrange]⟩
      rw [limitSet_range hθ] at hW
      obtain ⟨⟨r, -, hr⟩, ⟨s, -, hs⟩⟩ := hW
      have : Prod.map (Flow.map θ hθ) (Flow.map θ hθ) (r, s) = p := Prod.ext hr hs
      refine ⟨(r, s), ?_, this⟩
      change Near Q (Prod.map (Flow.map θ hθ) (Flow.map θ hθ) (r, s)) _ ∧
        Near Q (Prod.map (Flow.map θ hθ) (Flow.map θ hθ) (r, s)) _
      rw [this]
      exact h
    _ = μ.toMeasure (Prod.map (Flow.map θ' hθ') (Flow.map θ' hθ') '' S) := by
      rw [← Current.comap_apply, ← Current.comap_apply, hcomap]
    _ ≤ _ := by
      refine measure_mono ?_
      rintro _ ⟨p, ⟨hpx, hpy⟩, rfl⟩
      rw [← hx₁] at hpx
      rw [← hy₁] at hpy
      have ex := hx₂ ▸ hC p _ hpx
      have ey := hy₂ ▸ hC p _ hpy
      exact ⟨hR _ _ _ _ hx' h1 h2 ex ey, hR _ _ _ _ hy' h3 h4 ex ey⟩

/-- Part of `exp:finite-failure`. Follow a segment of the path stabilizer that is expanded by the
return map `γ`, and suppose that some line of the support passes near it. At some time `n` the
segment has grown by a factor of at least `2 ^ n`, and some line of the support near it leaves the
domain of the return map. The segment stays on the image under `γ ^ n` of each line that contains
it. -/
theorem IsReturn.exists_fails (hS : IsSystem f t height) (hμ : IsStationary f t μ)
    (hE : IsPath f t E) (hR : IsReturn μ E a ha β q v l) (Q₁ : ℕ) :
    ∃ Q ≥ Q₁, ∃ L : ℕ, ∀ γ, (γ = β ∨ γ = β⁻¹) → ∀ x y, L ≤ len x y →
      l * len x y ≤ len (γ x) (γ y) → (∃ p ∈ supportLines μ, Near Q p (a x) ∧ Near Q p (a y)) →
        ∃ n x' y', 2 ^ n * len x y ≤ len x' y' ∧ Fails μ E a q Q x' y' ∧
          ∀ r s : Flow (Fin k), x ∈ hull r s → y ∈ hull r s →
            x' ∈ hull (r.map (γ ^ n).toMonoidHom (γ ^ n).injective)
              (s.map (γ ^ n).toMonoidHom (γ ^ n).injective) ∧
            y' ∈ hull (r.map (γ ^ n).toMonoidHom (γ ^ n).injective)
              (s.map (γ ^ n).toMonoidHom (γ ^ n).injective) := by
  obtain ⟨Qf, hQf⟩ := hR.exists_step hS hμ hE (γ := β) (.inl rfl)
  obtain ⟨Qb, hQb⟩ := hR.exists_step hS hμ hE (γ := β⁻¹) (.inr rfl)
  set Q := max Q₁ (max Qf Qb)
  obtain ⟨Rf, hRf⟩ := hQf Q
  obtain ⟨Rb, hRb⟩ := hQb Q
  obtain ⟨Bf, hBf⟩ := exists_hull_map_near (θ := β.toMonoidHom) β.injective
  obtain ⟨Bb, hBb⟩ := exists_hull_map_near (θ := β⁻¹.toMonoidHom) β⁻¹.injective
  obtain ⟨Kf, hKf⟩ := exists_len_map_le β.toMonoidHom
  obtain ⟨Kb, hKb⟩ := exists_len_map_le β⁻¹.toMonoidHom
  let R := max (max Rf Rb) (max Bf Bb) + 1
  let K := max Kf Kb
  have hexp x y : l * len x y ≤ max (len (β x) (β y) : ℝ) (len (β⁻¹ x) (β⁻¹ y)) := by
    have := hR.expand (x⁻¹ * y)
    simpa only [len, map_mul, map_inv, inv_one, one_mul] using this
  refine ⟨Q, le_max_left _ _, R + 2 * (K * R) + 1, fun γ hγ x y hL hxy hp ↦ ?_⟩
  -- The constants do not depend on the direction.
  have hstep x y x' y' (hx : x' ∈ hull (ofVertex (γ x)) (ofVertex (γ y)))
      (hy : y' ∈ hull (ofVertex (γ x)) (ofVertex (γ y))) (h1 : R ≤ len (γ x) x')
      (h2 : R ≤ len (γ y) x') (h3 : R ≤ len (γ x) y') (h4 : R ≤ len (γ y) y')
      (hF : ¬Fails μ E a q Q x y) : μ.toMeasure {p | Near Q p (a x) ∧ Near Q p (a y)} ≤
        μ.toMeasure {p | Near Q p (a x') ∧ Near Q p (a y')} := by
    rcases hγ with rfl | rfl
    · refine (hRf x y x' y' hx hy ?_ ?_ ?_ ?_ hF).trans (measure_mono fun p h ↦
        ⟨h.1.mono (by omega), h.2.mono (by omega)⟩) <;> omega
    · refine (hRb x y x' y' hx hy ?_ ?_ ?_ ?_ hF).trans (measure_mono fun p h ↦
        ⟨h.1.mono (by omega), h.2.mono (by omega)⟩) <;> omega
  have hnear (r s : Flow (Fin k)) x (hx : x ∈ hull r s) :
      Near (R - 1) (r.map γ.toMonoidHom γ.injective, s.map γ.toMonoidHom γ.injective) (γ x) := by
    rcases hγ with rfl | rfl
    · obtain ⟨w, hw, h⟩ := (hBf r s).1 x hx
      exact ⟨w, hw, h.trans (by omega)⟩
    · obtain ⟨w, hw, h⟩ := (hBb r s).1 x hx
      exact ⟨w, hw, h.trans (by omega)⟩
  have hexp' x y : l * len x y ≤ max (len (γ x) (γ y) : ℝ) (len (γ⁻¹ x) (γ⁻¹ y)) := by
    rcases hγ with rfl | rfl
    · exact hexp x y
    · rw [inv_inv, max_comm]
      exact hexp x y
  have hlip x y : len (γ⁻¹ x) (γ⁻¹ y) ≤ K * len x y := by
    rcases hγ with rfl | rfl
    · exact (hKb x y).trans (Nat.mul_le_mul_right _ (le_max_right _ _))
    · rw [inv_inv]
      exact (hKf x y).trans (Nat.mul_le_mul_right _ (le_max_left _ _))
  by_contra! hno
  set δ := μ.toMeasure {p | Near Q p (a x) ∧ Near Q p (a y)}
  have hδ : δ ≠ 0 := by
    obtain ⟨p, hp, h⟩ := hp
    exact (measure_pos_of_mem_supportLines hp
      ((isClopen_setOf_near Q _).inter (isClopen_setOf_near Q _)) h).ne'
  -- Without a failure the segment grows forever, and the measure does not drop.
  have key n : ∃ x' y', 2 ^ n * len x y ≤ len x' y' ∧
      δ ≤ μ.toMeasure {p | Near Q p (a x') ∧ Near Q p (a y')} ∧
      l * len x' y' ≤ len (γ x') (γ y') ∧ ∀ r s : Flow (Fin k), x ∈ hull r s → y ∈ hull r s →
        x' ∈ hull (r.map (γ ^ n).toMonoidHom (γ ^ n).injective)
          (s.map (γ ^ n).toMonoidHom (γ ^ n).injective) ∧
        y' ∈ hull (r.map (γ ^ n).toMonoidHom (γ ^ n).injective)
          (s.map (γ ^ n).toMonoidHom (γ ^ n).injective) := by
    induction n with
    | zero =>
      refine ⟨x, y, by simp, le_rfl, hxy, fun r s hx hy ↦ ?_⟩
      have h0 (r : Flow (Fin k)) : r.map (γ ^ 0).toMonoidHom (γ ^ 0).injective = r := Flow.map_id r
      rw [h0, h0]
      exact ⟨hx, hy⟩
    | succ n ih =>
      obtain ⟨x₁, y₁, hlen, hle, he, hon⟩ := ih
      have hF : ¬Fails μ E a q Q x₁ y₁ := fun hF ↦ by
        obtain ⟨r, s, hx, hy, h⟩ := hno n x₁ y₁ hlen hF
        exact h (hon r s hx hy).1 (hon r s hx hy).2
      have hL₁ : R + 2 * (K * R) + 1 ≤ len x₁ y₁ :=
        (hL.trans (Nat.le_mul_of_pos_left _ (by positivity))).trans hlen
      have hl := hR.four_lt
      have hL₂ : (R + 2 * (K * R) + 1 : ℝ) ≤ len x₁ y₁ := by exact_mod_cast hL₁
      have hKR : (0 : ℝ) ≤ K * R := by positivity
      have hR0 : (0 : ℝ) ≤ R := by positivity
      have h4 : 4 * (len x₁ y₁ : ℝ) ≤ len (γ x₁) (γ y₁) := by nlinarith
      have h4' : 4 * len x₁ y₁ ≤ len (γ x₁) (γ y₁) := by exact_mod_cast h4
      obtain ⟨x₂, y₂, hx₂, hy₂, e1, e2, e3, e4, e5⟩ :=
        exists_shorten (γ x₁) (γ y₁) (R := R) (by omega)
      have h2 : 2 * len x₁ y₁ ≤ len x₂ y₂ := by omega
      refine ⟨x₂, y₂, ?_, hle.trans (hstep _ _ _ _ hx₂ hy₂ e1.le e2 e3 e4.le hF), ?_,
        fun r s hx hy ↦ ?_⟩
      · rw [pow_succ']
        calc 2 * 2 ^ n * len x y = 2 * (2 ^ n * len x y) := by ring
          _ ≤ _ := by omega
      · refine (le_max_iff.mp (hexp' x₂ y₂)).resolve_right fun hc ↦ ?_
        have t1 := len_triangle (γ⁻¹ x₂) x₁ (γ⁻¹ y₂)
        have t2 := len_triangle x₁ y₁ (γ⁻¹ y₂)
        have t3 := hlip x₂ (γ x₁)
        have t4 := hlip (γ y₁) y₂
        rw [MulAut.inv_apply_self, len_comm x₂, ← e1] at t3
        rw [MulAut.inv_apply_self, ← e4] at t4
        have t5 : len (γ⁻¹ x₂) (γ⁻¹ y₂) ≤ len x₁ y₁ + 2 * (K * R) := by omega
        have t6 : (len (γ⁻¹ x₂) (γ⁻¹ y₂) : ℝ) ≤ len x₁ y₁ + 2 * (K * R) := by exact_mod_cast t5
        have t7 : 2 * (len x₁ y₁ : ℝ) ≤ len x₂ y₂ := by exact_mod_cast h2
        nlinarith
      · have hs (r : Flow (Fin k)) : r.map (γ ^ (n + 1)).toMonoidHom (γ ^ (n + 1)).injective =
            (r.map (γ ^ n).toMonoidHom (γ ^ n).injective).map γ.toMonoidHom γ.injective := by
          refine Eq.trans ?_ (Flow.map_map (γ ^ n).injective γ.injective r).symm
          congr 1
          rw [pow_succ']
          rfl
        have nx := hnear _ _ _ (hon r s hx hy).1
        have ny := hnear _ _ _ (hon r s hx hy).2
        rw [hs, hs]
        exact ⟨mem_hull_of_near nx ny hx₂ (by omega) (by omega),
          mem_hull_of_near nx ny hy₂ (by omega) (by omega)⟩
  obtain ⟨N, hN⟩ := exists_measure_near_lt hμ.isLine hR.mass_eq_zero Q hδ
  obtain ⟨x', y', h1, h2, -⟩ := key N
  refine absurd h2 (hN x' y' ?_).not_ge
  have : N < 2 ^ N := Nat.lt_two_pow_self
  calc N ≤ 2 ^ N * 1 := by omega
    _ ≤ 2 ^ N * len x y := Nat.mul_le_mul_left _ (by omega)
    _ ≤ _ := h1

end Gersten
