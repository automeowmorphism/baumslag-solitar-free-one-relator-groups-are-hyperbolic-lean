module

public import Gersten.External.Cluster
public import Mathlib.GroupTheory.Coset.Defs
import Mathlib.Tactic.Group

/-!
# Counting essential edges

Let `K` be a subgroup of a free group and `A` a connected `K`-invariant set of vertices of the
Cayley tree, with finite quotient. We use an order on the free group that is invariant on both
sides. Then an edge kills at most one vertex, and if `A` is infinite, every vertex is killed. So the
number of orbits of essential edges is the number of orbits of edges minus the number of orbits of
vertices.

Counting essential edges with an invariant order is the method of Mineyev and Dicks for the Hanna
Neumann conjecture.
-/

@[expose] public section

namespace Gersten

variable {ι : Type*} {K : Subgroup (FreeGroup ι)} {A : Set (FreeGroup ι)} {u v r : FreeGroup ι}
  {e f : Edge ι}

/-- The orbit of `v` under left multiplication by `K`, written as a left coset. -/
def orbit (K : Subgroup (FreeGroup ι)) (v : FreeGroup ι) : FreeGroup ι ⧸ K := (v⁻¹ : FreeGroup ι)

lemma orbit_eq_iff : orbit K u = orbit K v ↔ ∃ k ∈ K, v = k * u := by
  rw [orbit, orbit, eq_comm, QuotientGroup.eq]
  exact ⟨fun h ↦ ⟨_, h, by group⟩, by rintro ⟨k, hk, rfl⟩; simpa using hk⟩

/-- The orbit of an edge. -/
def edgeOrbit (K : Subgroup (FreeGroup ι)) (e : Edge ι) : ι × (FreeGroup ι ⧸ K) :=
  (e.letter, orbit K e.start)

lemma edgeOrbit_eq_iff : edgeOrbit K e = edgeOrbit K f ↔ ∃ k ∈ K, f = e.shift k := by
  simp only [edgeOrbit, Prod.mk.injEq, orbit_eq_iff, Edge.ext_iff, Edge.shift_letter,
    Edge.shift_start]
  exact ⟨fun ⟨h, k, hk, h'⟩ ↦ ⟨k, hk, h.symm, h'⟩, fun ⟨k, hk, h, h'⟩ ↦ ⟨h.symm, k, hk, h'⟩⟩

/-- A connected set of vertices that is invariant under `K` and has finite quotient. -/
structure IsCocompact (K : Subgroup (FreeGroup ι)) (A : Set (FreeGroup ι)) : Prop where
  one_mem : 1 ∈ A
  mul_mem : ∀ k ∈ K, ∀ v ∈ A, k * v ∈ A
  joined : ∀ u ∈ A, ∀ v ∈ A, Joined (edges A) u v
  finite : (orbit K '' A).Finite

lemma IsCocompact.shift_mem (hA : IsCocompact K A) {k : FreeGroup ι} (hk : k ∈ K)
    (he : e ∈ edges A) : e.shift k ∈ edges A :=
  ⟨by simpa using hA.mul_mem k hk _ he.1, by simpa using hA.mul_mem k hk _ he.2⟩

lemma edges_mono {B : Set (FreeGroup ι)} (h : A ⊆ B) : edges A ⊆ edges B :=
  fun _ he ↦ ⟨h he.1, h he.2⟩

lemma IsCocompact.finite_edgeOrbit [Finite ι] (hA : IsCocompact K A) :
    (edgeOrbit K '' edges A).Finite := by
  refine ((Set.finite_univ (α := ι)).prod hA.finite).subset ?_
  rintro _ ⟨e, he, rfl⟩
  exact ⟨trivial, _, he.1, rfl⟩

lemma Joined.mem {S : Set (Edge ι)} (hS : S ⊆ edges A) (h : Joined S u v) (hu : u ∈ A) :
    v ∈ A := by
  by_contra hc
  obtain ⟨e, he, x, y, hxy, -, hy⟩ := h.exists_crossing hu hc
  rcases hxy with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  exacts [hy (hS he).2, hy (hS he).1]

variable [LinearOrder ι] [LinearOrder (FreeGroup ι)] [MulLeftStrictMono (FreeGroup ι)]

omit [MulLeftStrictMono (FreeGroup ι)] in
lemma Kills.mem (h : Kills (edges A) e r) : r ∈ A := by
  obtain ⟨he, v, w, hvw, -, hr, -⟩ := h
  refine Joined.mem Set.inter_subset_left hr.1 ?_
  rcases hvw with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  exacts [he.1, he.2]

section Shift

variable {S S' : Set (Edge ι)} {g : FreeGroup ι}

lemma Joined.shift_Iio (hS : ∀ e ∈ S, e.shift g ∈ S') (h : Joined (S ∩ Set.Iio e) u v) :
    Joined (S' ∩ Set.Iio (e.shift g)) (g * u) (g * v) :=
  h.shift (S := S ∩ Set.Iio e) fun f hf ↦ ⟨hS f hf.1, Edge.shift_lt_shift g hf.2⟩

omit [LinearOrder ι] [LinearOrder (FreeGroup ι)] [MulLeftStrictMono (FreeGroup ι)] in
lemma Edge.IsEnds.shift (h : e.IsEnds u v) (g : FreeGroup ι) :
    (e.shift g).IsEnds (g * u) (g * v) := by
  rcases h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> simp [Edge.IsEnds]

lemma cluster_shift (hS : ∀ e, e.shift g ∈ S' ↔ e ∈ S) (v : FreeGroup ι) :
    cluster (S' ∩ Set.Iio (e.shift g)) (g * v) = (g * ·) '' cluster (S ∩ Set.Iio e) v := by
  ext u
  constructor
  · intro h
    refine ⟨g⁻¹ * u, ?_, by simp⟩
    have := Joined.shift_Iio (g := g⁻¹) (S' := S) (fun f hf ↦ (hS _).mp (by
      simpa [Edge.shift] using hf)) h
    simpa [Edge.shift, cluster] using this
  · rintro ⟨u, hu, rfl⟩
    exact Joined.shift_Iio (fun f ↦ (hS f).mpr) hu

lemma IsEssentialEdge.shift (hS : ∀ e, e.shift g ∈ S' ↔ e ∈ S) (h : IsEssentialEdge S e) :
    IsEssentialEdge S' (e.shift g) := by
  refine ⟨(hS e).mpr h.1, fun v w hvw ↦ ?_⟩
  have := cluster_shift (e := e) hS (g⁻¹ * v)
  rw [mul_inv_cancel_left] at this
  rw [this]
  refine (h.2 (g⁻¹ * v) (g⁻¹ * w) ?_).image (mul_right_injective g).injOn
  simpa [Edge.shift] using hvw.shift g⁻¹

lemma Kills.shift (hS : ∀ e, e.shift g ∈ S' ↔ e ∈ S) (h : Kills S e r) :
    Kills S' (e.shift g) (g * r) := by
  obtain ⟨he, v, w, hvw, hv, ⟨hr, hr'⟩, h⟩ := h
  refine ⟨(hS e).mpr he, _, _, hvw.shift g, ?_⟩
  rw [cluster_shift hS, cluster_shift hS]
  refine ⟨hv.image _, ⟨Set.mem_image_of_mem _ hr, ?_⟩, h.imp (fun h ↦ ?_) ?_⟩
  · rintro _ ⟨u, hu, rfl⟩
    exact (hr' hu).lt_or_eq.elim (fun h ↦ (mul_lt_mul_right h g).le) fun h ↦ (congrArg _ h).le
  · exact h.image (mul_right_injective g).injOn
  · rintro ⟨u, hu, h⟩
    exact ⟨_, Set.mem_image_of_mem _ hu, mul_lt_mul_right h g⟩

end Shift

variable (hA : IsCocompact K A)
include hA

omit [LinearOrder ι] [LinearOrder (FreeGroup ι)] [MulLeftStrictMono (FreeGroup ι)] in
lemma IsCocompact.shift_mem_iff {k : FreeGroup ι} (hk : k ∈ K) (e : Edge ι) :
    e.shift k ∈ edges A ↔ e ∈ edges A :=
  ⟨fun h ↦ by simpa [Edge.shift] using hA.shift_mem (K.inv_mem hk) h, hA.shift_mem hk⟩

variable [MulRightStrictMono (FreeGroup ι)]

/-- A finite cluster meets every orbit at most once. -/
lemma IsCocompact.injOn_orbit {D : Set (Edge ι)} (hD : IsLowerSet D)
    (hfin : (cluster (edges A ∩ D) r).Finite) :
    Set.InjOn (orbit K) (cluster (edges A ∩ D) r) := by
  have key {k u} (hk : k ∈ K) (hu : u ∈ cluster (edges A ∩ D) r)
      (hku : k * u ∈ cluster (edges A ∩ D) r) : ¬k < 1 := by
    intro hk1
    obtain ⟨m, hm, hm'⟩ := Set.exists_min_image _ id hfin ⟨u, hu⟩
    have h : Joined (edges A ∩ D) (k * u) (k * m) :=
      Joined.shift (S := edges A ∩ D)
        (fun e he ↦ ⟨hA.shift_mem hk he.1, hD (Edge.shift_lt hk1 e).le he.2⟩)
        ((Joined.symm hu).trans hm)
    exact (hm' _ (Joined.trans hku h)).not_gt (by simpa using hk1)
  intro u hu v hv huv
  obtain ⟨k, hk, rfl⟩ := orbit_eq_iff.mp huv
  rcases lt_trichotomy k 1 with h | rfl | h
  · exact absurd h (key hk hu hv)
  · simp
  · exact absurd (Left.inv_lt_one_iff.mpr h) (key (K.inv_mem hk) hv (by simpa using hu))

/-- Every vertex is killed. -/
lemma IsCocompact.exists_kills [Finite ι] (hinf : A.Infinite) (hr : r ∈ A) :
    ∃ e, Kills (edges A) e r := by
  -- Take the largest finite cluster in which `r` is the least vertex.
  let P (n : ℕ) : Prop := ∃ D : Set (Edge ι), IsLowerSet D ∧
    (cluster (edges A ∩ D) r).Finite ∧ IsLeast (cluster (edges A ∩ D) r) r ∧
      (cluster (edges A ∩ D) r).ncard = n
  have hsub (D : Set (Edge ι)) : cluster (edges A ∩ D) r ⊆ A :=
    fun u hu ↦ Joined.mem Set.inter_subset_left hu hr
  have hP {n} (h : P n) : n ≤ (orbit K '' A).ncard := by
    obtain ⟨D, hD, hfin, -, rfl⟩ := h
    exact Set.ncard_le_ncard_of_injOn _ (fun u hu ↦ Set.mem_image_of_mem _ (hsub D hu))
      (hA.injOn_orbit hD hfin) hA.finite
  have hbot : cluster ∅ r = {r} := by
    ext u
    refine ⟨fun h ↦ ?_, by rintro rfl; exact Joined.refl _ _⟩
    by_contra hu
    obtain ⟨e, he, -⟩ := Joined.exists_crossing (U := {r}) h rfl hu
    exact he
  have h1 : P 1 := ⟨∅, isLowerSet_empty, by simp [hbot], by simp [hbot], by simp [hbot]⟩
  classical
  obtain ⟨D, hD, hfin, hleast, hn⟩ := Nat.findGreatest_spec (hP h1) h1
  have hmax {n} (h : P n) := Nat.le_findGreatest (hP h) h
  rw [← hn] at hmax
  set U := cluster (edges A ∩ D) r
  -- Let `e` be the least edge that leaves it.
  let B : Set (Edge ι) := {e | e ∈ edges A ∧ ∃ x y, e.IsEnds x y ∧ x ∈ U ∧ y ∉ U}
  have hB : B.Nonempty := by
    obtain ⟨v, hv, hvU⟩ := hinf.exists_notMem_finite hfin
    obtain ⟨e, he, h⟩ := (hA.joined r hr v hv).exists_crossing (U := U) (Joined.refl _ _) hvU
    exact ⟨e, he, h⟩
  have hBfin : B.Finite := by
    refine ((Set.finite_univ (α := ι)).prod hfin |>.image
      (fun p ↦ (⟨p.1, p.2⟩ : Edge ι)) |>.union ((Set.finite_univ (α := ι)).prod hfin |>.image
        (fun p ↦ (⟨p.1, p.2 * (.of p.1)⁻¹⟩ : Edge ι)))).subset ?_
    rintro e ⟨-, x, y, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩, hx, -⟩
    · exact .inl ⟨(e.letter, e.start), ⟨trivial, hx⟩, rfl⟩
    · exact .inr ⟨(e.letter, e.stop), ⟨trivial, hx⟩, by simp [Edge.stop]⟩
  obtain ⟨e, ⟨he, v, w, hvw, hv, hw⟩, hmin⟩ := Set.exists_min_image B id hBfin hB
  have heD : e ∉ D := fun h ↦ hw (Joined.trans hv (.of_isEnds ⟨he, h⟩ hvw))
  have hU : cluster (edges A ∩ Set.Iio e) r = U := by
    refine subset_antisymm (fun u hu ↦ ?_) fun u hu ↦ Joined.mono ?_ hu
    · by_contra hc
      obtain ⟨f, hf, h⟩ := Joined.exists_crossing hu (U := U) (Joined.refl _ _) hc
      exact (hmin f ⟨hf.1, h⟩).not_gt hf.2
    · exact fun f hf ↦ ⟨hf.1, _root_.not_le.mp fun h ↦ heD (hD h hf.2)⟩
  have hvU : cluster (edges A ∩ Set.Iio e) v = U := by
    rw [← hU] at hv ⊢
    exact (Joined.cluster_eq hv).symm
  refine ⟨e, he, v, w, hvw, by rwa [hvU], by rwa [hvU], ?_⟩
  -- Otherwise adding `e` gives a larger cluster of the same kind.
  by_contra! hc
  obtain ⟨hwfin, hwr⟩ := hc
  have hU' : cluster (edges A ∩ Set.Iic e) r ⊆ U ∪ cluster (edges A ∩ Set.Iio e) w := by
    intro u hu
    rcases Joined.of_Iic hu with h | ⟨x, y, hxy, -, h⟩
    · exact .inl (hU ▸ h)
    · rcases hxy.eq_or_eq hvw with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> rcases h with h | h
      exacts [.inl (hvU ▸ h.symm), .inr h.symm, .inr h.symm, .inl (hvU ▸ h.symm)]
  have hss : U ⊆ cluster (edges A ∩ Set.Iic e) r := by
    rw [← hU]
    exact fun u hu ↦ Joined.mono (Set.inter_subset_inter_right _ Set.Iio_subset_Iic_self) hu
  have hfin' := (hfin.union hwfin).subset hU'
  have hw' : w ∈ cluster (edges A ∩ Set.Iic e) r :=
    Joined.trans (hss hv) (.of_isEnds ⟨he, Set.mem_Iic.mpr le_rfl⟩ hvw)
  refine (hmax ⟨Set.Iic e, IsLowerSet.Iic e, hfin', ⟨Joined.refl _ _, fun u hu ↦ ?_⟩, rfl⟩).not_gt
    (Set.ncard_lt_ncard ⟨hss, fun h ↦ hw (h hw')⟩ hfin')
  exact (hU' hu).elim (hleast.2 ·) (hwr u)

omit [LinearOrder ι] [LinearOrder (FreeGroup ι)] [MulLeftStrictMono (FreeGroup ι)]
  [MulRightStrictMono (FreeGroup ι)] hA in
/-- Compare two sets along a relation. -/
lemma ncard_le_of_rel {α β : Type*} {s : Set α} {t : Set β} (ht : t.Finite)
    (R : α → β → Prop) (h : ∀ a ∈ s, ∃ b ∈ t, R a b)
    (h' : ∀ a ∈ s, ∀ a' ∈ s, ∀ b ∈ t, R a b → R a' b → a = a') : s.ncard ≤ t.ncard := by
  obtain rfl | ⟨a, ha⟩ := s.eq_empty_or_nonempty
  · simp
  have : Nonempty β := ⟨(h a ha).choose⟩
  choose! f hf hR using h
  exact Set.ncard_le_ncard_of_injOn f hf
    (fun a ha a' ha' h ↦ h' a ha a' ha' _ (hf a ha) (hR a ha) (h ▸ hR a' ha')) ht

/-- The orbits of essential edges. -/
def essentialOrbits (K : Subgroup (FreeGroup ι)) (A : Set (FreeGroup ι)) :
    Set (ι × (FreeGroup ι ⧸ K)) := edgeOrbit K '' {e | IsEssentialEdge (edges A) e}

omit [MulLeftStrictMono (FreeGroup ι)] [MulRightStrictMono (FreeGroup ι)] hA in
lemma essentialOrbits_subset : essentialOrbits K A ⊆ edgeOrbit K '' edges A :=
  Set.image_mono fun _ h ↦ h.1

omit [MulRightStrictMono (FreeGroup ι)] in
private lemma kills_orbit_left (hK : Kills (edges A) e r) (hK' : Kills (edges A) f v)
    (h : orbit K r = orbit K v) : edgeOrbit K e = edgeOrbit K f := by
  obtain ⟨k, hk, rfl⟩ := orbit_eq_iff.mp h
  exact edgeOrbit_eq_iff.mpr ⟨k, hk, hK'.left_unique (hK.shift (hA.shift_mem_iff hk))⟩

omit [MulRightStrictMono (FreeGroup ι)] in
private lemma kills_orbit_right (hK : Kills (edges A) e r) (hK' : Kills (edges A) f v)
    (h : edgeOrbit K e = edgeOrbit K f) : orbit K r = orbit K v := by
  obtain ⟨k, hk, rfl⟩ := edgeOrbit_eq_iff.mp h
  exact orbit_eq_iff.mpr ⟨k, hk, hK'.right_unique (hK.shift (hA.shift_mem_iff hk))⟩

omit [MulRightStrictMono (FreeGroup ι)] in
lemma IsCocompact.edgeOrbit_mem_essentialOrbits :
    edgeOrbit K e ∈ essentialOrbits K A ↔ IsEssentialEdge (edges A) e := by
  refine ⟨?_, fun h ↦ ⟨e, h, rfl⟩⟩
  rintro ⟨f, hf, h⟩
  obtain ⟨k, hk, rfl⟩ := edgeOrbit_eq_iff.mp h
  exact IsEssentialEdge.shift (hA.shift_mem_iff hk) hf

variable [Finite ι]

omit [MulRightStrictMono (FreeGroup ι)] in
/-- There are at least as many orbits of essential edges as the Euler characteristic predicts. -/
lemma IsCocompact.ncard_edges_le :
    (edgeOrbit K '' edges A).ncard ≤ (essentialOrbits K A).ncard + (orbit K '' A).ncard := by
  rw [← Set.ncard_sdiff_add_ncard_of_subset essentialOrbits_subset hA.finite_edgeOrbit, add_comm]
  refine Nat.add_le_add_left (ncard_le_of_rel hA.finite
    (fun x y ↦ ∃ e r, edgeOrbit K e = x ∧ orbit K r = y ∧ Kills (edges A) e r) ?_ ?_) _
  · rintro _ ⟨⟨e, he, rfl⟩, h⟩
    rw [hA.edgeOrbit_mem_essentialOrbits] at h
    obtain ⟨r, hr⟩ := exists_kills_of_not_isEssentialEdge he h
    exact ⟨_, Set.mem_image_of_mem _ (hr.mem), e, r, rfl, rfl, hr⟩
  · rintro _ - _ - _ - ⟨e, r, rfl, rfl, h⟩ ⟨f, v, rfl, hv, h'⟩
    exact kills_orbit_left hA h h' hv.symm

/-- There are at most as many orbits of essential edges as the Euler characteristic predicts. -/
lemma IsCocompact.ncard_essentialOrbits_add_le (hinf : A.Infinite) :
    (essentialOrbits K A).ncard + (orbit K '' A).ncard ≤ (edgeOrbit K '' edges A).ncard := by
  rw [← Set.ncard_sdiff_add_ncard_of_subset essentialOrbits_subset hA.finite_edgeOrbit, add_comm]
  refine Nat.add_le_add_right (ncard_le_of_rel (hA.finite_edgeOrbit.subset Set.sdiff_subset)
    (fun x y ↦ ∃ e r, edgeOrbit K e = y ∧ orbit K r = x ∧ Kills (edges A) e r) ?_ ?_) _
  · rintro _ ⟨r, hr, rfl⟩
    obtain ⟨e, he⟩ := hA.exists_kills hinf hr
    refine ⟨_, ⟨Set.mem_image_of_mem _ he.1, ?_⟩, e, r, rfl, rfl, he⟩
    rw [hA.edgeOrbit_mem_essentialOrbits]
    exact he.not_isEssentialEdge
  · rintro _ - _ - _ - ⟨e, r, rfl, rfl, h⟩ ⟨f, v, hf, rfl, h'⟩
    exact kills_orbit_right hA h h' hf.symm

end Gersten
