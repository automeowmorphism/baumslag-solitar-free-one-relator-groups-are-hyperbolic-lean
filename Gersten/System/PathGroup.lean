module

public import Gersten.System.Transfer
import Gersten.System.Branches

/-!
# Stabilizers of two-sided paths

The paper passes to a subsequence of the cores of window stabilizers and keeps the edges whose
labels stay bounded (`car:small-graph`). We work with two-sided paths directly. A path at which the
hulls of all its window stabilizers branch is a natural vertex of the limit graph. There are only
finitely many, and this replaces `car:finite-carriers` and gives the return map of `car:return`.
-/

public section

open Filter
open scoped Pointwise

namespace Gersten

variable {ι G : Type*} [Finite ι] [DecidableEq ι] [Group G] {f : FreeGroup ι →* G} {t : G}
  {height : G →* Multiplicative ℤ} {E : ℤ → G ⧸ f.range} {x y z : FreeGroup ι}

omit [Finite ι] [DecidableEq ι] in
lemma windowStab_anti {l r l' r' : ℕ} (hl : l ≤ l') (hr : r ≤ r') :
    windowStab l' r' E ≤ windowStab l r E := fun _ hx s hs ↦
  hx s ⟨by have := hs.1; omega, by have := hs.2; omega⟩

omit [Finite ι] [DecidableEq ι] in
lemma pathStab_le (l r : ℕ) : pathStab E ≤ windowStab l r E := fun _ hx s _ ↦ hx s

omit [Finite ι] [DecidableEq ι] in
lemma windowStab_smul (x : FreeGroup ι) (l r : ℕ) (E : ℤ → G ⧸ f.range) :
    windowStab l r (f x • E) = MulAut.conj x • windowStab l r E := by
  ext y
  simp only [Subgroup.mem_pointwise_smul_iff_inv_smul_mem, ← map_inv, MulAut.smul_def,
    MulAut.conj_apply, inv_inv]
  refine forall₂_congr fun s _ ↦ ?_
  simp only [Pi.smul_apply, map_mul, map_inv, mul_smul]
  exact (inv_smul_eq_iff (g := f x)).symm

omit [Finite ι] [DecidableEq ι] in
lemma IsPath.smul (hE : IsPath f t E) (x : FreeGroup ι) : IsPath f t (f x • E) := fun n ↦ by
  refine ⟨?_, fun s hs ↦ ?_⟩
  · rw [Pi.smul_apply, (hE n).zero, MulAction.Quotient.smul_mk, QuotientGroup.eq]
    simp
  · obtain ⟨h, p, h1, h2⟩ := (hE n).step s hs
    exact ⟨f x * h, p, by rw [Pi.smul_apply, h1]; rfl,
      by rw [Pi.smul_apply, h2, mul_assoc, mul_assoc, mul_assoc]; rfl⟩

/-- The path `E`, seen from the vertex `x`, branches at every level. -/
def IsNatural (E : ℤ → G ⧸ f.range) (x : FreeGroup ι) : Prop :=
  ∀ n, 3 ≤ (branches (windowStab n n ((f x)⁻¹ • E))).ncard

omit [Finite ι] in
lemma isNatural_iff : IsNatural E x ↔
    ∀ n, 3 ≤ (branches (MulAut.conj x⁻¹ • windowStab n n E)).ncard := by
  simp only [IsNatural, ← map_inv, windowStab_smul]

/-- Only finitely many paths branch at every level. -/
theorem IsSystem.finite_setOf_branches (hS : IsSystem f t height) :
    {E : ℤ → G ⧸ f.range | IsPath f t E ∧ ∀ n, 3 ≤ (branches (windowStab n n E)).ncard}.Finite := by
  classical
  by_contra hinf
  obtain ⟨T, hT, hcard⟩ := Set.Infinite.exists_subset_card_eq hinf
    (2 * reducedRank (FreeGroup ι) + 1)
  -- Some window separates the paths in `T`.
  have hsep (p : (ℤ → G ⧸ f.range) × (ℤ → G ⧸ f.range)) :
      ∃ n : ℕ, (∀ s ∈ Set.Icc (-n : ℤ) n, p.1 s = p.2 s) → p.1 = p.2 := by
    by_cases h : p.1 = p.2
    · exact ⟨0, fun _ ↦ h⟩
    · obtain ⟨s, hs⟩ := Function.ne_iff.mp h
      exact ⟨s.natAbs, fun h' ↦ absurd (h' s ⟨by omega, by omega⟩) hs⟩
  choose N hN using hsep
  set n := (T ×ˢ T).sup N
  have := hS.card_le_of_branches (l := n) (r := n) T (fun E hE ↦ ⟨(hT hE).1 n, (hT hE).2 n⟩)
    fun E hE E' hE' h ↦ hN (E, E') fun s hs ↦ by
      have : N (E, E') ≤ n := Finset.le_sup (f := N) (Finset.mk_mem_product hE hE')
      exact h s ⟨by have := hs.1; omega, by have := hs.2; omega⟩
  omega

lemma IsSystem.finite_setOf_isNatural (hS : IsSystem f t height) (hE : IsPath f t E) :
    ((fun x ↦ (f x)⁻¹ • E) '' {x | IsNatural E x}).Finite :=
  hS.finite_setOf_branches.subset (by
    rintro _ ⟨x, hx, rfl⟩
    exact ⟨by simpa using hE.smul x⁻¹, hx⟩)

omit [Finite ι] [DecidableEq ι] in
lemma mul_inv_mem_pathStab (h : (f x)⁻¹ • E = (f y)⁻¹ • E) : x * y⁻¹ ∈ pathStab E := fun s ↦ by
  have := congrFun h s
  rw [Pi.smul_apply, Pi.smul_apply, inv_smul_eq_iff] at this
  rw [map_mul, map_inv, mul_smul]
  exact this.symm

/-- If the hull of every window stabilizer branches at vertices arbitrarily far along the ray to
`ξ`, the same vertices for all windows, then `ξ` is in the limit set of the stabilizer of the
whole path. -/
theorem IsSystem.mem_limitSet_pathStab (hS : IsSystem f t height) (hE : IsPath f t E) {ξ : Flow ι}
    (hξ : ξ.IsEnd)
    (h : ∀ k, ∃ m ≥ k, ∀ n,
      3 ≤ (branches (MulAut.conj (Flow.ray ξ 1 m)⁻¹ • windowStab n n E)).ncard) :
    ξ ∈ Flow.limitSet (pathStab E) := by
  have hinf : {m | IsNatural E (Flow.ray ξ 1 m)}.Infinite := by
    refine Set.infinite_of_forall_exists_gt fun k ↦ ?_
    obtain ⟨m, hm, h⟩ := h (k + 1)
    exact ⟨m, isNatural_iff.mpr h, by omega⟩
  -- Infinitely many of these vertices look alike.
  obtain ⟨m₀, hm₀⟩ : ∃ m₀, {m | (f (Flow.ray ξ 1 m))⁻¹ • E =
      (f (Flow.ray ξ 1 m₀))⁻¹ • E}.Infinite := by
    by_contra! hc
    have hfin : ((fun m ↦ (f (Flow.ray ξ 1 m))⁻¹ • E) ''
        {m | IsNatural E (Flow.ray ξ 1 m)}).Finite :=
      (hS.finite_setOf_isNatural hE).subset (by rintro _ ⟨m, hm, rfl⟩; exact ⟨_, hm, rfl⟩)
    refine hinf (Set.Finite.of_finite_fibers _ hfin ?_)
    rintro _ ⟨m, -, rfl⟩
    exact (hc m).subset fun _ h ↦ h.2
  refine ⟨hξ, hξ.mem_closure_of_near (S := {x | x * (Flow.ray ξ 1 m₀)⁻¹ ∈ pathStab E}) ?_
    (len 1 (Flow.ray ξ 1 m₀)⁻¹) fun x hx ↦ ⟨_, hx, ?_⟩⟩
  · refine mem_closure_of_frequently_of_tendsto ?_ (Flow.tendsto_ray ξ 1)
    exact (Nat.frequently_atTop_iff_infinite.mpr hm₀).mono fun m hm ↦
      ⟨_, mul_inv_mem_pathStab hm, rfl⟩
  · conv_lhs => rw [← mul_one x, mul_assoc, one_mul]
    rw [len_mul_left]

/-- If an element `c` fixes the whole path, then the path branches at every level at some vertex. -/
private lemma exists_isNatural (hcyc : ∀ n, ¬IsCyclic (windowStab n n E)) (hne : pathStab E ≠ ⊥) :
    ∃ x, IsNatural E x := by
  obtain ⟨c, hcE, hc⟩ := (pathStab E).bot_or_exists_ne_one.resolve_left hne
  obtain ⟨D, hD⟩ := exists_branches_near hc
  by_contra! hno
  simp only [isNatural_iff, not_forall] at hno
  choose N hN using hno
  have hfin := finite_setOf_len_le (1 : FreeGroup ι) D
  obtain ⟨x, hx, h⟩ := hD _ (hcyc (hfin.toFinset.sup N)) (pathStab_le _ _ hcE)
  have hle : N x ≤ hfin.toFinset.sup N := Finset.le_sup (by simpa using hx)
  exact hN x (h.trans (Set.ncard_le_ncard (branches_mono
    (Subgroup.pointwise_smul_le_pointwise_smul_iff.mpr (windowStab_anti hle hle)))
    (Set.toFinite _)))

omit [Finite ι] [DecidableEq ι] in
/-- An element that fixes the edge with frame `h` is conjugated into the edge group by `h`. -/
private lemma exists_conj_eq {h : G} {s : ℤ} (hs : E s = h) (hx : f x • E s = E s) :
    ∃ y, f y = h⁻¹ * f x * h := by
  rw [hs, MulAction.Quotient.smul_mk, eq_comm, QuotientGroup.eq] at hx
  simpa [mul_assoc] using hx

omit [Finite ι] [DecidableEq ι] in
private lemma not_isCyclic_shiftPath (hf : Function.Injective f) {h : G} {s : ℤ} (hs : E s = h)
    (hcyc : ∀ n, ¬IsCyclic (windowStab n n E)) (n : ℕ) :
    ¬IsCyclic (windowStab n n (shiftPath h s E)) := by
  intro hc
  set W := windowStab n n (shiftPath h s E)
  have hW : IsCyclic (W.map f) := isCyclic_of_surjective _ (f.subgroupMap_surjective W)
  set K := windowStab (n + s.natAbs) (n + s.natAbs) E
  let g : K →* W.map f := (((MulAut.conj h⁻¹).toMonoidHom.comp f).comp K.subtype).codRestrict _
    fun x ↦ by
      obtain ⟨y, hy⟩ := exists_conj_eq hs (x.2 s ⟨by omega, by omega⟩)
      refine ⟨y, fun j hj ↦ ?_, by simpa using hy⟩
      have := x.2 (s + j) ⟨by have := hj.1; omega, by have := hj.2; omega⟩
      rw [shiftPath, hy, smul_smul, mul_assoc, mul_assoc, mul_inv_cancel, mul_one, mul_smul]
      exact congrArg _ this
  refine hcyc _ (isCyclic_of_injective g ?_)
  refine (MonoidHom.injective_codRestrict _ _ _).mpr ?_
  exact ((MulAut.conj h⁻¹).injective.comp hf).comp K.subtype_injective

omit [Finite ι] [DecidableEq ι] in
lemma IsPath.exists_step (hE : IsPath f t E) (s : ℤ) :
    ∃ (h : G) (p : FreeGroup ι), E s = h ∧ E (s + 1) = (h * f p * t : G) :=
  (hE (s.natAbs + 1)).step s ⟨by omega, by omega⟩

omit [Finite ι] [DecidableEq ι] in
/-- The height of a frame is the position of its edge. -/
lemma IsSystem.height_eq (hS : IsSystem f t height) (hE : IsPath f t E) (s : ℤ) :
    ∀ h : G, E s = h → height h = .ofAdd s := by
  have change {h h' : G} (hh : (h : G ⧸ f.range) = h') : height h = height h' := by
    obtain ⟨y, hy⟩ := QuotientGroup.eq.mp hh
    rw [← mul_inv_cancel_left h h', ← hy, map_mul, hS.height_apply, mul_one]
  induction s using Int.induction_on with
  | zero => exact fun h hh ↦ by rw [← change ((hE 0).zero.symm.trans hh), map_one]; rfl
  | succ s ih =>
    intro h hh
    obtain ⟨h', p, h1, h2⟩ := hE.exists_step s
    rw [← change (h2.symm.trans hh), map_mul, map_mul, hS.height_apply, hS.height_t, ih h' h1]
    simp [← ofAdd_add]
  | pred s ih =>
    intro h hh
    obtain ⟨h', p, h1, h2⟩ := hE.exists_step (-s - 1)
    have := ih _ (by simpa using h2)
    rw [map_mul, map_mul, hS.height_apply, hS.height_t, change (h1.symm.trans hh)] at this
    rw [sub_eq_add_neg, ofAdd_add, ← this]
    simp

omit [Finite ι] in
/-- Three vertices have a median. -/
private lemma exists_vertex_median (x y w : FreeGroup ι) : ∃ z, len x z + len z y = len x y ∧
    len x z + len z w = len x w ∧ len y z + len z w = len y w := by
  induction hn : len x y generalizing x with
  | zero => exact ⟨x, by simp [hn], by simp, by simp [len_eq_zero.mp hn]⟩
  | succ n ih =>
    by_cases h : dir x y = dir x w
    · obtain ⟨a, ha⟩ := Option.ne_none_iff_exists'.mp
        (show dir x y ≠ none from fun h ↦ by simp [dir_eq_none.mp h] at hn)
      have h1 := len_eq_of_dir_eq ha
      have h2 := len_eq_of_dir_eq (h ▸ ha)
      obtain ⟨z, hz1, hz2, hz3⟩ := ih (x * gen a) (by omega)
      have h3 := len_triangle x (x * gen a) z
      have h4 := len_triangle x z y
      have h5 := len_triangle x z w
      rw [len_mul_gen] at h3
      exact ⟨z, by omega, by omega, hz3⟩
    · exact ⟨x, by simp [hn], by simp, len_add_len_of_dir_ne h⟩

omit [Finite ι] [DecidableEq ι] in
private lemma smul_eq_of_mem {m : FreeGroup ι} (hm : m ∈ pathStab E) :
    (f (m * x))⁻¹ • E = (f x)⁻¹ • E := by
  rw [map_mul, mul_inv_rev, mul_smul]
  congr 1
  exact inv_smul_eq_iff.mpr (funext fun s ↦ (hm s).symm)

omit [Finite ι] in
lemma IsNatural.mul {m : FreeGroup ι} (hx : IsNatural E x) (hm : m ∈ pathStab E) :
    IsNatural E (m * x) := fun n ↦ by rw [smul_eq_of_mem hm]; exact hx n

/-- There is a bound `N` such that from each natural vertex one gets to each other natural vertex
by steps of length at most `N` between natural vertices. -/
lemma IsSystem.exists_step_bound (hS : IsSystem f t height) (hE : IsPath f t E) :
    ∃ N, ∀ y y', IsNatural E y → IsNatural E y' → y ≠ y' →
      ∃ z, IsNatural E z ∧ len y z ≤ N ∧ len z y' < len y y' := by
  classical
  let φ := fun x : FreeGroup ι ↦ (f x)⁻¹ • E
  let L (E' : ℤ → G ⧸ f.range) (a : Letter ι) : ℕ :=
    sInf {n | ∃ y y', IsNatural E y ∧ φ y = E' ∧ IsNatural E y' ∧ dir y y' = some a ∧ len y y' = n}
  have hfin : (φ '' {x | IsNatural E x}).Finite := hS.finite_setOf_isNatural hE
  refine ⟨(hfin.toFinset ×ˢ (Set.toFinite (Set.univ : Set (Letter ι))).toFinset).sup
    fun q ↦ L q.1 q.2, fun y y' hy hy' hne ↦ ?_⟩
  -- Take the first natural vertex `z` on the way from `y` to `y'`.
  have hex : ∃ n z, IsNatural E z ∧ z ≠ y ∧ len y z + len z y' = len y y' ∧ len y z = n :=
    ⟨_, y', hy', hne.symm, by simp, rfl⟩
  obtain ⟨z, hz, hzy, hbet, hlen⟩ := Nat.find_spec hex
  have hmin w (hw : IsNatural E w) (hwy : w ≠ y) (hb : len y w + len w y' = len y y') :
      len y z ≤ len y w := hlen ▸ Nat.find_min' hex ⟨w, hw, hwy, hb, rfl⟩
  obtain ⟨a, ha⟩ := Option.ne_none_iff_exists'.mp
    (show dir y z ≠ none from fun h ↦ hzy (dir_eq_none.mp h).symm)
  have hpos : len y z ≠ 0 := fun h ↦ hzy (len_eq_zero.mp h).symm
  refine ⟨z, hz, le_trans ?_ (Finset.le_sup (f := fun q : (ℤ → G ⧸ f.range) × Letter ι ↦ L q.1 q.2)
    (b := (φ y, a)) (by simpa using ⟨y, hy, rfl⟩)), by omega⟩
  -- Let `w` be the closest natural vertex in the same direction.
  obtain ⟨y₁, w₁, hy₁, hφ, hw₁, hdir, hL⟩ : L (φ y) a ∈ {n | ∃ y₁ y', IsNatural E y₁ ∧
      φ y₁ = φ y ∧ IsNatural E y' ∧ dir y₁ y' = some a ∧ len y₁ y' = n} :=
    Nat.sInf_mem ⟨_, y, z, hy, rfl, hz, ha, rfl⟩
  have hm : y * y₁⁻¹ ∈ pathStab E := mul_inv_mem_pathStab hφ.symm
  set w := y * y₁⁻¹ * w₁
  have hyw : y = y * y₁⁻¹ * y₁ := by group
  have hw : IsNatural E w := hw₁.mul hm
  have hwd : dir y w = some a := by rw [hyw, dir_mul_left]; exact hdir
  have hwl : len y w = L (φ y) a := by
    rw [← hL]
    conv_lhs => rw [hyw, len_mul_left]
  change len y z ≤ L (φ y) a
  rw [← hwl]
  by_contra! hlt
  obtain ⟨v, h1, h2, h3⟩ := exists_vertex_median y w z
  have hvy : v ≠ y := by
    rintro rfl
    have := len_lt_of_dir_eq hwd ha
    rw [len_comm w v] at this
    simp only [len_comm w v] at h3
    omega
  have hb : len y v + len v y' = len y y' := by
    have := len_triangle v z y'
    have := len_triangle y v y'
    omega
  have hvz : v ≠ z := by rintro rfl; omega
  have hvw : v ≠ w := by
    rintro rfl
    exact absurd (hmin _ hw hvy hb) (by omega)
  have hvn : IsNatural E v := isNatural_iff.mpr fun n ↦ by
    obtain ⟨b₁, hb₁⟩ := Option.ne_none_iff_exists'.mp (mt dir_eq_none.mp hvy)
    obtain ⟨b₂, hb₂⟩ := Option.ne_none_iff_exists'.mp (mt dir_eq_none.mp hvw)
    obtain ⟨b₃, hb₃⟩ := Option.ne_none_iff_exists'.mp (mt dir_eq_none.mp hvz)
    have ne {p q : FreeGroup ι} {b c : Letter ι} (hp : dir v p = some b) (hq : dir v q = some c)
        (h : len p v + len v q = len p q) : b ≠ c := by
      rintro rfl
      have := len_lt_of_dir_eq hp hq
      omega
    exact three_le_ncard (mem_branches_conj_of_dir (isNatural_iff.mp hy n) hb₁)
      (mem_branches_conj_of_dir (isNatural_iff.mp hw n) hb₂)
      (mem_branches_conj_of_dir (isNatural_iff.mp hz n) hb₃) (ne hb₁ hb₂ h1) (ne hb₁ hb₃ h2)
      (ne hb₂ hb₃ h3)
  have := hmin v hvn hvy hb
  have := len_eq_zero.not.mpr hvz
  omega

/-- The stabilizer of a path is finitely generated if the path has a natural vertex. -/
private lemma IsSystem.fg_pathStab (hS : IsSystem f t height) (hE : IsPath f t E)
    (hy₀ : IsNatural E y) : (pathStab E).FG := by
  obtain ⟨N, hN⟩ := hS.exists_step_bound hE
  -- A finite set of representatives of the natural vertices.
  obtain ⟨R, hR, hRfin, hRφ⟩ := Set.exists_subset_bijOn {x | IsNatural E x}
    (fun x ↦ (f x)⁻¹ • E) |>.imp fun R h ↦ (⟨h.1, h.2.finite_iff_finite.mpr
      (hS.finite_setOf_isNatural hE), h.2.surjOn⟩ : R ⊆ {x | IsNatural E x} ∧ R.Finite ∧
        Set.SurjOn (fun x ↦ (f x)⁻¹ • E) R _)
  set S := {m | m ∈ pathStab E ∧ ∃ r ∈ insert y R, ∃ r' ∈ insert y R, len r (m * r') ≤ N}
  have hSfin : S.Finite := by
    refine ((hRfin.insert y).biUnion fun r _ ↦ (hRfin.insert y).biUnion fun r' _ ↦
      (finite_setOf_len_le r N).image (· * r'⁻¹)).subset ?_
    rintro m ⟨-, r, hr, r', hr', h⟩
    exact Set.mem_biUnion hr (Set.mem_biUnion hr' ⟨m * r', h, by simp⟩)
  have hle : Subgroup.closure S ≤ pathStab E := (Subgroup.closure_le _).mpr fun m hm ↦ hm.1
  have reach (n : ℕ) : ∀ x x', IsNatural E x → IsNatural E x' → len x x' ≤ n →
      (∃ g ∈ Subgroup.closure S, ∃ r ∈ insert y R, x = g * r) →
      ∃ g ∈ Subgroup.closure S, ∃ r ∈ insert y R, x' = g * r := by
    induction n with
    | zero =>
      intro x x' _ _ h hx
      rwa [← len_eq_zero.mp (Nat.le_zero.mp h)]
    | succ n ih =>
      intro x x' hx hx' h hxS
      by_cases hne : x = x'
      · rwa [← hne]
      obtain ⟨z, hz, hz1, hz2⟩ := hN x x' hx hx' hne
      refine ih z x' hz hx' (by omega) ?_
      obtain ⟨g, hg, r, hr, rfl⟩ := hxS
      obtain ⟨r', hr', hrz⟩ := hRφ ⟨z, hz, rfl⟩
      have hm := mul_inv_mem_pathStab (E := E) hrz.symm
      refine ⟨z * r'⁻¹, ?_, r', .inr hr', by simp⟩
      rw [← mul_inv_cancel_left g (z * r'⁻¹)]
      refine mul_mem hg (Subgroup.subset_closure ⟨mul_mem (inv_mem (hle hg)) hm, r, hr, r',
        .inr hr', ?_⟩)
      rw [← len_mul_left g]
      simpa [mul_assoc] using hz1
  rw [show pathStab E = Subgroup.closure S from le_antisymm (fun m hm ↦ ?_) hle]
  · exact (Subgroup.fg_iff _).mpr ⟨S, rfl, hSfin⟩
  obtain ⟨g, hg, r, hr, h⟩ := reach _ y (m * y) hy₀ (hy₀.mul hm) le_rfl
    ⟨1, one_mem _, y, .inl rfl, by simp⟩
  rw [← mul_inv_cancel_left g m]
  refine mul_mem hg (Subgroup.subset_closure ⟨mul_mem (inv_mem (hle hg)) hm, r, hr, y, .inl rfl, ?_⟩)
  rw [mul_assoc, h]
  simp

/-- A replacement for `car:return`. A path with a nontrivial stabilizer, all of whose windows have a
noncyclic stabilizer, is periodic: some `v` of positive height translates it along itself. Its
stabilizer is finitely generated and not cyclic. -/
theorem IsSystem.exists_return (hS : IsSystem f t height) (hE : IsPath f t E)
    (hcyc : ∀ n, ¬IsCyclic (windowStab n n E)) (hne : pathStab E ≠ ⊥) :
    ¬IsCyclic (pathStab E) ∧ (pathStab E).FG ∧
      ∃ (q : ℕ) (v : G), 1 ≤ q ∧ ∀ s, v • E s = E (s + q) := by
  obtain ⟨y, hy⟩ := exists_isNatural hcyc hne
  obtain ⟨c, hcE, hc1⟩ := (pathStab E).bot_or_exists_ne_one.resolve_left hne
  -- Each edge of the path has a frame from which the path branches at every level.
  have hframe (s : ℕ) : ∃ g : G, E s = g ∧ shiftPath g s E ∈
      {E : ℤ → G ⧸ f.range | IsPath f t E ∧ ∀ n, 3 ≤ (branches (windowStab n n E)).ncard} := by
    obtain ⟨h, hh⟩ := QuotientGroup.mk_surjective (E s)
    obtain ⟨c', hc'⟩ := exists_conj_eq hh.symm (hcE s)
    have hbot : pathStab (shiftPath h s E) ≠ ⊥ := by
      refine Subgroup.ne_bot_iff_exists_ne_one.mpr ⟨⟨c', fun j ↦ ?_⟩, fun h1 ↦ hc1 ?_⟩
      · rw [shiftPath, hc', smul_smul, mul_assoc, mul_assoc, mul_inv_cancel, mul_one, mul_smul]
        exact congrArg _ (hcE (s + j))
      · rw [show c' = 1 from congrArg Subtype.val h1, map_one] at hc'
        exact hS.injective (by rw [map_one, ← mul_inv_cancel_left h (f c), ← mul_inv_cancel_right
          (h⁻¹ * f c) h, ← hc']; simp)
    obtain ⟨x, hx⟩ := exists_isNatural (not_isCyclic_shiftPath hS.injective hh.symm hcyc) hbot
    have heq : shiftPath (h * f x) s E = (f x⁻¹) • shiftPath h s E := by
      funext j
      simp [shiftPath, mul_smul]
    refine ⟨h * f x, ?_, ?_⟩
    · rw [← hh, QuotientGroup.eq]; simp
    · rw [heq]
      exact ⟨(hE.shiftPath hh.symm).smul _, by rw [map_inv]; exact hx⟩
  choose g hg hgE using hframe
  obtain ⟨s, s', hlt, hss⟩ : ∃ s s' : ℕ, s < s' ∧ shiftPath (g s) s E = shiftPath (g s') s' E := by
    obtain ⟨s, -, s', -, hne, h⟩ := Set.infinite_univ.exists_ne_map_eq_of_mapsTo
      (f := fun s : ℕ ↦ shiftPath (g s) s E) (fun s _ ↦ hgE s) hS.finite_setOf_branches
    rcases hne.lt_or_gt with h' | h'
    exacts [⟨s, s', h', h⟩, ⟨s', s, h', h.symm⟩]
  have hv j : (g s' * (g s)⁻¹) • E j = E (j + (s' - s : ℕ)) := by
    have := congrFun hss (j - s)
    simp only [shiftPath] at this
    rw [mul_smul, show j = s + (j - s) by ring, this, smul_inv_smul]
    congr 1
    push_cast [hlt.le]
    ring
  refine ⟨fun hcy ↦ ?_, hS.fg_pathStab hE hy, s' - s, g s' * (g s)⁻¹, by omega, hv⟩
  -- The translation normalizes the stabilizer, which cannot be cyclic.
  set v := g s' * (g s)⁻¹
  have hvc j : (v * f c * v⁻¹) • E j = E j := by
    have h1 : v⁻¹ • E j = E (j - (s' - s : ℕ)) := by
      rw [inv_smul_eq_iff, hv, sub_add_cancel]
    rw [mul_smul, mul_smul, h1, hcE, hv, sub_add_cancel]
  obtain ⟨c', hc'⟩ : v * f c * v⁻¹ ∈ f.range := by
    have := hvc 0
    rw [(hE 0).zero, MulAction.Quotient.smul_mk, eq_comm, QuotientGroup.eq] at this
    simpa using this
  have hc'E : c' ∈ pathStab E := fun j ↦ hc' ▸ hvc j
  have hc'1 : c' ≠ 1 := fun h ↦ hc1 (hS.injective (by
    rw [h, map_one, eq_comm, mul_inv_eq_one, mul_eq_left] at hc'
    rw [hc', map_one]))
  obtain ⟨z, hz⟩ := IsCyclic.exists_generator (α := pathStab E)
  obtain ⟨m, hm⟩ := hz ⟨c, hcE⟩
  obtain ⟨n, hn⟩ := hz ⟨c', hc'E⟩
  have hm' : (z : FreeGroup ι) ^ m = c := congrArg Subtype.val hm
  have hn' : (z : FreeGroup ι) ^ n = c' := congrArg Subtype.val hn
  refine hS.not_commensurates hc1 (v := v) (m := m) (n := n) ?_ ?_ ?_ ?_
  · rw [map_mul, map_inv, hS.height_eq hE s' _ (hg s'), hS.height_eq hE s _ (hg s), ← ofAdd_neg,
      ← ofAdd_add]
    intro h
    have : (s' : ℤ) + -s = 0 := h
    omega
  · rintro rfl
    exact hc1 (by simpa using hm'.symm)
  · rintro rfl
    exact hc'1 (by simpa using hn'.symm)
  · rw [← conj_zpow, ← hc', ← map_zpow, ← map_zpow, ← hm', ← hn', ← zpow_mul, ← zpow_mul, mul_comm]

end Gersten
