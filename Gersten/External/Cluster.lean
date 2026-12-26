module

public import Gersten.Tree.Dir
public import Mathlib.Algebra.Order.Monoid.Unbundled.Basic
public import Mathlib.Data.Set.Card
public import Mathlib.Order.Bounds.Basic
public import Mathlib.Data.Set.Finite.Lemmas

/-!
# Clusters in the Cayley tree of a free group

We order the edges of the Cayley tree and add them one at a time, as in Kruskal's algorithm. The
components at each stage are called clusters. An edge kills a vertex if it joins the finite cluster
whose least vertex this is to a cluster that is infinite or has a smaller vertex. In a subtree with
finite quotient this matches the vertices with the edges that are not essential.
-/

@[expose] public section

namespace Gersten

variable {ι : Type*}

/-- The edge of the Cayley tree from `start` to `start * letter`. -/
@[ext] structure Edge (ι : Type*) where
  letter : ι
  start : FreeGroup ι

namespace Edge

/-- The other end of an edge. -/
def stop (e : Edge ι) : FreeGroup ι := e.start * .of e.letter

/-- The left translate of an edge. -/
def shift (g : FreeGroup ι) (e : Edge ι) : Edge ι := ⟨e.letter, g * e.start⟩

@[simp] lemma shift_letter (g : FreeGroup ι) (e : Edge ι) : (e.shift g).letter = e.letter := rfl

@[simp] lemma shift_start (g : FreeGroup ι) (e : Edge ι) : (e.shift g).start = g * e.start := rfl

@[simp] lemma shift_stop (g : FreeGroup ι) (e : Edge ι) : (e.shift g).stop = g * e.stop := by
  simp [stop, mul_assoc]

/-- `v` and `w` are the two ends of `e`. -/
def IsEnds (e : Edge ι) (v w : FreeGroup ι) : Prop :=
  v = e.start ∧ w = e.stop ∨ v = e.stop ∧ w = e.start

variable [LinearOrder ι] [LinearOrder (FreeGroup ι)]

/-- Edges are compared by their letters first. -/
noncomputable instance : LinearOrder (Edge ι) :=
  LinearOrder.lift' (fun e ↦ toLex (e.letter, e.start)) fun e f h ↦ by
    simpa [Edge.ext_iff] using h

lemma lt_iff {e f : Edge ι} :
    e < f ↔ e.letter < f.letter ∨ e.letter = f.letter ∧ e.start < f.start :=
  Prod.Lex.toLex_lt_toLex

lemma letter_le {e f : Edge ι} (h : e ≤ f) : e.letter ≤ f.letter := by
  rcases h.lt_or_eq with h | rfl
  · rcases lt_iff.mp h with h | h
    exacts [h.le, h.1.le]
  · rfl

lemma shift_lt_shift [MulLeftStrictMono (FreeGroup ι)] (g : FreeGroup ι) {e f : Edge ι}
    (h : e < f) : e.shift g < f.shift g := by
  simpa [lt_iff] using lt_iff.mp h

lemma shift_lt [MulRightStrictMono (FreeGroup ι)] {g : FreeGroup ι} (hg : g < 1) (e : Edge ι) :
    e.shift g < e := by
  simp [lt_iff, hg]

end Edge

/-- `u` and `v` are joined by a path with edges in `S`. -/
def Joined (S : Set (Edge ι)) : FreeGroup ι → FreeGroup ι → Prop :=
  Relation.EqvGen fun u v ↦ ∃ e ∈ S, e.start = u ∧ e.stop = v

/-- The component of `v` in the graph with edges `S`. -/
def cluster (S : Set (Edge ι)) (v : FreeGroup ι) : Set (FreeGroup ι) := {u | Joined S v u}

/-- The edges with both ends in `A`. -/
def edges (A : Set (FreeGroup ι)) : Set (Edge ι) := {e | e.start ∈ A ∧ e.stop ∈ A}

variable {S S' : Set (Edge ι)} {u v w : FreeGroup ι} {e : Edge ι}

namespace Joined

lemma refl (S : Set (Edge ι)) (v : FreeGroup ι) : Joined S v v := Relation.EqvGen.refl v

lemma symm (h : Joined S u v) : Joined S v u := Relation.EqvGen.symm _ _ h

lemma trans (h : Joined S u v) (h' : Joined S v w) : Joined S u w :=
  Relation.EqvGen.trans _ _ _ h h'

lemma of_mem (he : e ∈ S) : Joined S e.start e.stop := .rel _ _ ⟨e, he, rfl, rfl⟩

lemma of_isEnds (he : e ∈ S) (h : e.IsEnds v w) : Joined S v w := by
  rcases h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  exacts [of_mem he, (of_mem he).symm]

lemma shift {g : FreeGroup ι} (hS : ∀ e ∈ S, e.shift g ∈ S') (h : Joined S u v) :
    Joined S' (g * u) (g * v) := by
  induction h with
  | rel _ _ h =>
    obtain ⟨e, he, rfl, rfl⟩ := h
    simpa using of_mem (hS e he)
  | refl => exact refl _ _
  | symm _ _ _ ih => exact ih.symm
  | trans _ _ _ _ _ ih ih' => exact ih.trans ih'

lemma mono (hS : S ⊆ S') (h : Joined S u v) : Joined S' u v := by
  simpa using h.shift (g := 1) (S' := S') fun e he ↦ by simpa [Edge.shift] using hS he

/-- A path that leaves a set crosses its boundary. -/
lemma exists_crossing (h : Joined S u v) {U : Set (FreeGroup ι)} (hu : u ∈ U) (hv : v ∉ U) :
    ∃ e ∈ S, ∃ x y, e.IsEnds x y ∧ x ∈ U ∧ y ∉ U := by
  by_contra! hc
  refine hv ?_
  suffices u ∈ U ↔ v ∈ U from this.mp hu
  clear hu hv
  induction h with
  | rel _ _ h =>
    obtain ⟨e, he, rfl, rfl⟩ := h
    exact ⟨hc e he _ _ (.inl ⟨rfl, rfl⟩), hc e he _ _ (.inr ⟨rfl, rfl⟩)⟩
  | refl => rfl
  | symm _ _ _ ih => exact ih.symm
  | trans _ _ _ _ _ ih ih' => exact ih.trans ih'

/-- An edge of the tree separates its ends. -/
lemma not_joined_ends (he : e ∉ S) : ¬Joined S e.start e.stop := by
  classical
  intro h
  have hgen : FreeGroup.of e.letter = gen (e.letter, true) := rfl
  obtain ⟨f, hf, x, y, hxy, hx, hy⟩ := h.symm.exists_crossing
    (U := {x | dir e.start x = some (e.letter, true)}) (by simp [Edge.stop, hgen]) (by simp)
  simp only [Set.mem_ofPred_eq] at hx hy
  -- The crossing edge starts or ends at `e.start`.
  have h1 := len_add_len_of_dir_ne (x := x) (y := y) (z := e.start) (by rw [hx]; exact Ne.symm hy)
  have h2 : len x y = 1 := by
    rcases hxy with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact len_mul_gen _ (f.letter, true)
    · rw [len_comm]; exact len_mul_gen _ (f.letter, true)
  have h3 := len_eq_of_dir_eq hx
  rw [len_comm] at h1
  have h4 : e.start = y := len_eq_zero.mp (by omega)
  have h5 : e.start * gen (e.letter, true) = x := len_eq_zero.mp (by omega)
  subst h4 h5
  rcases hxy with ⟨h, h'⟩ | ⟨h, h'⟩
  · have h6 : FreeGroup.of e.letter * FreeGroup.of f.letter = 1 := by
      rw [Edge.stop, ← h, mul_assoc] at h'
      simpa [hgen] using h'.symm
    have h7 := congrArg (FreeGroup.lift fun _ ↦ Multiplicative.ofAdd (1 : ℤ)) h6
    simp only [map_mul, FreeGroup.lift_apply_of, map_one, ← ofAdd_add, ofAdd_eq_one] at h7
    omega
  · rw [Edge.stop, ← h', ← hgen] at h
    refine he ?_
    rwa [show e = f from Edge.ext (FreeGroup.of_injective (mul_left_cancel h)) h']

end Joined

lemma Joined.cluster_eq (h : Joined S u v) : cluster S u = cluster S v :=
  Set.ext fun _ ↦ ⟨h.symm.trans, h.trans⟩

lemma Edge.IsEnds.symm (h : e.IsEnds v w) : e.IsEnds w v := by
  rcases h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  exacts [.inr ⟨rfl, rfl⟩, .inl ⟨rfl, rfl⟩]

lemma Edge.IsEnds.eq_or_eq {v' w' : FreeGroup ι} (h : e.IsEnds v w) (h' : e.IsEnds v' w') :
    v = v' ∧ w = w' ∨ v = w' ∧ w = v' := by
  rcases h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> rcases h' with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> simp

section Order

variable [LinearOrder ι] [LinearOrder (FreeGroup ι)]

/-- Adding the edge `e` can only merge the clusters of its two ends. -/
lemma Joined.of_Iic (h : Joined (S ∩ Set.Iic e) u v) : Joined (S ∩ Set.Iio e) u v ∨
    ∃ x y, e.IsEnds x y ∧ (Joined (S ∩ Set.Iio e) u x ∨ Joined (S ∩ Set.Iio e) u y) ∧
      (Joined (S ∩ Set.Iio e) v x ∨ Joined (S ∩ Set.Iio e) v y) := by
  suffices Joined (S ∩ Set.Iio e) u v ∨
      (Joined (S ∩ Set.Iio e) u e.start ∨ Joined (S ∩ Set.Iio e) u e.stop) ∧
      (Joined (S ∩ Set.Iio e) v e.start ∨ Joined (S ∩ Set.Iio e) v e.stop) from
    this.imp_right fun h ↦ ⟨_, _, .inl ⟨rfl, rfl⟩, h⟩
  induction h with
  | rel _ _ h =>
    obtain ⟨f, ⟨hf, hfe⟩, rfl, rfl⟩ := h
    rcases (Set.mem_Iic.mp hfe).lt_or_eq with h | rfl
    · exact .inl (.of_mem ⟨hf, h⟩)
    · exact .inr ⟨.inl (.refl _ _), .inr (.refl _ _)⟩
  | refl => exact .inl (.refl _ _)
  | symm _ _ _ ih => exact ih.imp Joined.symm And.symm
  | trans _ _ _ _ _ ih ih' =>
    rcases ih with h | ⟨h, h'⟩ <;> rcases ih' with k | ⟨k, k'⟩
    · exact .inl (h.trans k)
    · exact .inr ⟨k.imp h.trans h.trans, k'⟩
    · exact .inr ⟨h, h'.imp k.symm.trans k.symm.trans⟩
    · exact .inr ⟨h, k'⟩

/-- An edge of `S` is essential if its ends lie in infinite clusters of smaller edges. -/
def IsEssentialEdge (S : Set (Edge ι)) (e : Edge ι) : Prop :=
  e ∈ S ∧ ∀ v w, e.IsEnds v w → (cluster (S ∩ Set.Iio e) v).Infinite

/-- `e` joins the finite cluster with least vertex `r` to a cluster that is infinite or has a
smaller vertex. -/
def Kills (S : Set (Edge ι)) (e : Edge ι) (r : FreeGroup ι) : Prop :=
  e ∈ S ∧ ∃ v w, e.IsEnds v w ∧ (cluster (S ∩ Set.Iio e) v).Finite ∧
    IsLeast (cluster (S ∩ Set.Iio e) v) r ∧
    ((cluster (S ∩ Set.Iio e) w).Infinite ∨ ∃ u ∈ cluster (S ∩ Set.Iio e) w, u < r)

lemma Joined.not_of_isEnds (h : e.IsEnds v w) : ¬Joined (S ∩ Set.Iio e) v w := by
  have := Joined.not_joined_ends (S := S ∩ Set.Iio e) (e := e) (by simp)
  rcases h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  exacts [this, fun h ↦ this h.symm]

namespace Kills

variable {r r' : FreeGroup ι} {e' : Edge ι}

lemma not_isEssentialEdge (h : Kills S e r) : ¬IsEssentialEdge S e := by
  obtain ⟨-, v, w, hvw, hv, -⟩ := h
  exact fun h ↦ h.2 v w hvw hv

/-- An edge kills at most one vertex. -/
lemma right_unique (h : Kills S e r) (h' : Kills S e r') : r = r' := by
  obtain ⟨-, v, w, hvw, hv, hr, h⟩ := h
  obtain ⟨-, v', w', hvw', hv', hr', h'⟩ := h'
  rcases hvw.eq_or_eq hvw' with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · exact hr.unique hr'
  · obtain ⟨u, hu, hur⟩ := h.resolve_left (Set.not_infinite.mpr hv')
    obtain ⟨u', hu', hur'⟩ := h'.resolve_left (Set.not_infinite.mpr hv)
    exact absurd ((hr'.2 hu).trans_lt hur) ((hr.2 hu').trans_lt hur').asymm

private lemma not_lt_of_kills (h : Kills S e r) (h' : Kills S e' r) : ¬e < e' := by
  obtain ⟨he, v, w, hvw, -, hr, h⟩ := h
  obtain ⟨-, v', -, -, hv', hr', -⟩ := h'
  intro hlt
  have hS : S ∩ Set.Iio e ⊆ S ∩ Set.Iio e' :=
    Set.inter_subset_inter_right _ (Set.Iio_subset_Iio hlt.le)
  have hsub : cluster (S ∩ Set.Iio e) w ⊆ cluster (S ∩ Set.Iio e') v' := fun u hu ↦
    (Joined.trans hr'.1 ((Joined.symm hr.1).mono hS)).trans
      ((Joined.of_isEnds (S := S ∩ Set.Iio e') ⟨he, hlt⟩ hvw).trans (Joined.mono hS hu))
  rcases h with h | ⟨u, hu, hur⟩
  · exact h (hv'.subset hsub)
  · exact (hr'.2 (hsub hu)).not_gt hur

/-- A vertex is killed at most once. -/
lemma left_unique (h : Kills S e r) (h' : Kills S e' r) : e = e' :=
  le_antisymm (_root_.not_lt.mp (h'.not_lt_of_kills h)) (_root_.not_lt.mp (h.not_lt_of_kills h'))

end Kills

/-- An edge that is not essential kills a vertex. -/
lemma exists_kills_of_not_isEssentialEdge (he : e ∈ S) (h : ¬IsEssentialEdge S e) :
    ∃ r, Kills S e r := by
  have key {v w} (hvw : e.IsEnds v w) (hv : (cluster (S ∩ Set.Iio e) v).Finite) :
      ∃ r, Kills S e r := by
    obtain ⟨r, hr, hr'⟩ := Set.exists_min_image _ id hv ⟨v, Joined.refl _ _⟩
    by_cases hw : (cluster (S ∩ Set.Iio e) w).Finite
    · obtain ⟨u, hu, hu'⟩ := Set.exists_min_image _ id hw ⟨w, Joined.refl _ _⟩
      have hne : u ≠ r := by
        rintro rfl
        exact Joined.not_of_isEnds hvw (Joined.trans hr (Joined.symm hu))
      rcases hne.lt_or_gt with h | h
      · exact ⟨r, he, v, w, hvw, hv, ⟨hr, hr'⟩, .inr ⟨u, hu, h⟩⟩
      · exact ⟨u, he, w, v, hvw.symm, hw, ⟨hu, hu'⟩, .inr ⟨r, hr, h⟩⟩
    · exact ⟨r, he, v, w, hvw, hv, ⟨hr, hr'⟩, .inl hw⟩
  simp only [IsEssentialEdge, he, true_and, not_forall, Set.not_infinite] at h
  obtain ⟨v, w, hvw, hv⟩ := h
  exact key hvw hv

end Order

end Gersten
