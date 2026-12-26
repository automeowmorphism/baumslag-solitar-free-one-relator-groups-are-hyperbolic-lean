module

public import Gersten.System.Periodic
import Gersten.System.Branches
import Gersten.Tree.Near

/-!
# Special ends

An end is special if the ray to it from `1` has two different pasts in the support. This file proves
`ray:finite`: there are only finitely many special ends, and there is at least one.
-/

public section

open Filter Topology

namespace Gersten

variable {ι G : Type*} [Finite ι] [DecidableEq ι] [Group G] {f : FreeGroup ι →* G} {t : G}
  {height : G →* Multiplicative ℤ} {μ : Current ι} {E : ℤ → G ⧸ f.range}

open Flow

section Tree

variable {ζ ζ' ξ ξ' : Flow ι} {u v : FreeGroup ι} {k : ℕ}

omit [Finite ι] in
private lemma apply_ray_ne (hk : 0 < k) (hξ : ξ.IsEnd) : dir (ray ξ v k) v ≠ ξ (ray ξ v k) := by
  refine (ray_mem_hull ξ v k).resolve_left fun h ↦ ?_
  have := hξ.len_ray v k
  rw [dir_eq_none.mp h] at this
  simp at this
  omega

omit [Finite ι] in
/-- The rays from `u` to two different ends separate at some vertex. -/
private lemma exists_ray_eq_apply_ne (h : ξ ≠ ξ') (u : FreeGroup ι) :
    ∃ k, ray ξ u k = ray ξ' u k ∧ ξ (ray ξ u k) ≠ ξ' (ray ξ u k) := by
  by_contra! hc
  have key k : ray ξ u k = ray ξ' u k := by
    induction k with
    | zero => rfl
    | succ k ih => rw [ray_succ, ray_succ, step, step, hc k ih, ih]
  refine h (tendsto_nhds_unique (tendsto_ray ξ u) ?_)
  simp only [key]
  exact tendsto_ray ξ' u

omit [Finite ι] in
/-- Three different ends have a median vertex. -/
lemma exists_apply_ne (hζ : ζ.IsEnd) (hζ' : ζ'.IsEnd) (hξ : ξ.IsEnd) (h : ζ ≠ ζ') (h₁ : ζ ≠ ξ)
    (h₂ : ζ' ≠ ξ) : ∃ v, ζ v ≠ ξ v ∧ ζ' v ≠ ξ v ∧ ζ v ≠ ζ' v := by
  obtain ⟨u, hu⟩ : ∃ u, ζ u ≠ ζ' u := by
    by_contra! hc
    exact h (Flow.ext' hc)
  have key {p q : Flow ι} (hp : p.IsEnd) (hpξ : p ≠ ξ) (hpq : p u ≠ q u) (hu : p u = ξ u) :
      ∃ v, p v ≠ ξ v ∧ q v ≠ ξ v ∧ p v ≠ q v := by
    obtain ⟨k, hk, hne⟩ := exists_ray_eq_apply_ne hpξ u
    have hk0 : 0 < k := Nat.pos_of_ne_zero fun h ↦ hne (by simpa [h] using hu)
    have h1 := apply_ray_ne (v := u) hk0 hp
    have h2 := apply_ray_ne (v := u) hk0 hξ
    rw [← hk] at h2
    have h3 : dir u (ray p u k) = p u := dir_ray (by simpa using hk0)
    have h4 : q (ray p u k) = dir (ray p u k) u := by
      refine apply_eq_dir (fun h ↦ ?_) (h3 ▸ hpq)
      rw [h, dir_self] at h3
      exact hp u h3.symm
    exact ⟨_, hne, h4 ▸ h2, h4 ▸ h1.symm⟩
  by_cases h3 : ζ u = ξ u
  · exact key hζ h₁ hu h3
  by_cases h4 : ζ' u = ξ u
  · obtain ⟨v, h5, h6, h7⟩ := key hζ' h₂ hu.symm h4
    exact ⟨v, h6, h5, h7.symm⟩
  · exact ⟨u, h3, h4, hu⟩

end Tree

omit [DecidableEq ι] in
/-- Compactness of the support: lines that pass through finitely many vertices have a limit. -/
lemma exists_tendsto_supportLines {α : Type*} (u : Ultrafilter α) {x : α → Flow ι × Flow ι}
    (hx : ∀ a, x a ∈ supportLines μ) {W : Set (FreeGroup ι)} (hW : W.Finite)
    (h : ∀ a, ∃ w ∈ W, x a ∈ through w) : ∃ q ∈ supportLines μ, Tendsto x u (𝓝 q) := by
  obtain ⟨q, -, hq⟩ := isCompact_univ.ultrafilter_le_nhds (u.map x) (by simp)
  have hq : Tendsto x u (𝓝 q) := hq
  obtain ⟨w, -, hw⟩ := (Ultrafilter.eventually_exists_mem_iff hW).mp (.of_forall h : ∀ᶠ a in u, _)
  exact ⟨q, mem_supportLines_of_tendsto (.of_forall hx) hq
    ((isClopen_through w).1.mem_of_tendsto hq hw), hq⟩

/-- The ends of the rays from `1` that have two different pasts in the support. -/
@[expose] def specialEnds (μ : Current ι) : Set (Flow ι) :=
  {ξ | ∃ ζ ζ', (ζ, ξ) ∈ supportLines μ ∧ (ζ', ξ) ∈ supportLines μ ∧
    ζ 1 ≠ ξ 1 ∧ ζ' 1 ≠ ξ 1 ∧ ζ 1 ≠ ζ' 1}

/-- Two support lines with one end in common have the same trajectory. -/
lemma IsStationary.trajectory_unique (hbr : BrinkmannExpansion) (hS : IsSystem f t height)
    (hμ : IsStationary f t μ) {E' : ℤ → G ⧸ f.range} {p p' : Flow ι × Flow ι}
    (hp : p ∈ supportLines μ) (hE : IsTrajectoryOf t μ E p) (hE' : IsTrajectoryOf t μ E' p')
    (h : p.2 = p'.2) : E = E' := by
  funext s
  exact hS.eq_of_mem_limitSet (hE.isPath s.natAbs) (hE'.isPath s.natAbs)
    (hμ.not_isRational hbr hS hp).2 (hE.mem_limitSet _).2 (h ▸ (hE'.mem_limitSet _).2) s
    ⟨by omega, by omega⟩

/-- The segment between two natural vertices stays close to the stabilizer of the path. -/
private lemma IsSystem.exists_len_le_of_isNatural (hS : IsSystem f t height) (hE : IsPath f t E) :
    ∃ D, ∀ y y', IsNatural E y → IsNatural E y' → ∀ w ∈ hull (ofVertex y) (ofVertex y'),
      ∃ e ∈ pathStab E, len w e ≤ D := by
  obtain ⟨N, hN⟩ := hS.exists_step_bound hE
  have near (n : ℕ) : ∀ y y', len y y' ≤ n → IsNatural E y → IsNatural E y' →
      ∀ w ∈ hull (ofVertex y) (ofVertex y'), ∃ z, IsNatural E z ∧ len w z ≤ N := by
    induction n with
    | zero =>
      intro y y' h hy _ w hw
      rw [mem_hull_ofVertex] at hw
      exact ⟨y, hy, by rw [len_comm]; omega⟩
    | succ n ih =>
      intro y y' h hy hy' w hw
      by_cases hne : y = y'
      · rw [mem_hull_ofVertex, hne, len_self] at hw
        exact ⟨y', hy', by omega⟩
      obtain ⟨z, hz, h1, h2⟩ := hN y y' hy hy' hne
      rcases hull_subset_union _ _ (ofVertex z) hw with hw | hw
      · rw [mem_hull_ofVertex] at hw
        exact ⟨y, hy, by rw [len_comm]; omega⟩
      · exact ih z y' (by omega) hz hy' w hw
  have hfin := hS.finite_setOf_isNatural hE
  choose! r hr using fun c (hc : c ∈ (fun x ↦ (f x)⁻¹ • E) '' {x | IsNatural E x}) ↦ hc
  obtain ⟨R, hR⟩ := (hfin.image fun c ↦ len 1 (r c)⁻¹).bddAbove
  refine ⟨N + R, fun y y' hy hy' w hw ↦ ?_⟩
  obtain ⟨z, hz, hwz⟩ := near _ y y' le_rfl hy hy' w hw
  have hc := Set.mem_image_of_mem (fun x ↦ (f x)⁻¹ • E) (show z ∈ {x | IsNatural E x} from hz)
  refine ⟨_, mul_inv_mem_pathStab (hr _ hc).2.symm, (len_triangle _ z _).trans
    (add_le_add hwz ?_)⟩
  have h1 := len_mul_left z 1 (r ((f z)⁻¹ • E))⁻¹
  rw [mul_one] at h1
  exact h1.trans_le (hR ⟨_, hc, rfl⟩)

/-- Only finitely many ends of support lines through `1` have a given trajectory `E` that branches
at `1`. Such an end `ξ` is determined by the last branch point `u` of `E` on the ray to `ξ` and the
next letter. If `u` can be arbitrarily far from `1`, then a limit of translates is a support line
close to the stabilizer of `E`. -/
private lemma IsStationary.finite_ends (hbr : BrinkmannExpansion) (hS : IsSystem f t height)
    (hμ : IsStationary f t μ) (hE : IsPath f t E) (hcyc : ∀ n, ¬IsCyclic (windowStab n n E))
    (h1 : IsNatural E 1) : {ξ | (∃ ζ, (ζ, ξ) ∈ supportLines μ ∧ 1 ∈ hull ζ ξ) ∧
      ∀ n, ξ ∈ limitSet (windowStab n n E)}.Finite := by
  set X := {ξ | (∃ ζ, (ζ, ξ) ∈ supportLines μ ∧ 1 ∈ hull ζ ξ) ∧
    ∀ n, ξ ∈ limitSet (windowStab n n E)}
  have hend {ξ} (hξ : ξ ∈ X) : ξ.IsEnd := (hξ.2 0).1
  have hlast : ∀ ξ ∈ X, ∃ m, IsNatural E (ray ξ 1 m) ∧
      ∀ m', IsNatural E (ray ξ 1 m') → m' ≤ m := by
    intro ξ hξ
    obtain ⟨⟨ζ, hζ, -⟩, -⟩ := id hξ
    have h := mt (hS.mem_limitSet_pathStab hE (hend hξ))
      (hμ.notMem_limitSet_pathStab hbr hS hE hcyc hζ).2
    simp only [not_forall, not_exists, not_and] at h
    obtain ⟨k, hk⟩ := h
    have hfin : {m | IsNatural E (ray ξ 1 m)}.Finite := by
      refine (Set.finite_lt_nat k).subset fun m hm ↦ ?_
      change m < k
      by_contra hkm
      obtain ⟨n, hn⟩ := hk m (not_lt.mp hkm)
      exact hn (isNatural_iff.mp hm n)
    obtain ⟨m, hm, hmax⟩ := Set.exists_max_image _ id hfin ⟨0, h1⟩
    exact ⟨m, hm, hmax⟩
  choose! m hm hmax using hlast
  have hinj : X.InjOn fun ξ ↦ (ray ξ 1 (m ξ), ξ (ray ξ 1 (m ξ))) := by
    intro ξ hξ ξ' hξ' h
    obtain ⟨h2, h3⟩ := Prod.mk.inj h
    have hmm : m ξ = m ξ' := by
      rw [← (hend hξ).len_ray 1 (m ξ), h2, (hend hξ').len_ray]
    by_contra hne
    obtain ⟨k, hk, hk'⟩ := exists_ray_eq_apply_ne hne (ray ξ 1 (m ξ))
    have hk0 : 0 < k := Nat.pos_of_ne_zero fun h ↦ hk' (by rw [h, ray_zero, h3, h2])
    have hz : IsNatural E (ray ξ 1 (m ξ + k)) := isNatural_iff.mpr fun n ↦ by
      obtain ⟨a, ha⟩ := Option.ne_none_iff_exists'.mp
        (hend hξ (ray ξ (ray ξ 1 (m ξ)) k))
      obtain ⟨b, hb⟩ := Option.ne_none_iff_exists'.mp
        (hend hξ' (ray ξ (ray ξ 1 (m ξ)) k))
      have h4 := apply_ray_ne (v := ray ξ 1 (m ξ)) hk0 (hend hξ)
      have h5 := apply_ray_ne (v := ray ξ 1 (m ξ)) hk0 (hend hξ')
      rw [← hk] at h5
      obtain ⟨c, hc⟩ := Option.ne_none_iff_exists'.mp
        (show dir (ray ξ (ray ξ 1 (m ξ)) k) (ray ξ 1 (m ξ)) ≠ none from fun h ↦ by
          have := (hend hξ).len_ray (ray ξ 1 (m ξ)) k
          rw [dir_eq_none.mp h, len_self] at this
          omega)
      rw [ray_add]
      rw [ha, hb] at hk'
      rw [hc, ha] at h4
      rw [hc, hb] at h5
      exact three_le_ncard (mem_branches_conj.mpr ⟨ξ, hξ.2 n, ha⟩)
        (mem_branches_conj.mpr ⟨ξ', hξ'.2 n, hb⟩)
        (mem_branches_conj_of_dir (isNatural_iff.mp (hm ξ hξ) n) hc) (by simpa using hk')
        (by simpa using h4.symm) (by simpa using h5.symm)
    have := hmax ξ hξ _ hz
    omega
  by_contra hinf
  -- Otherwise the last branch points are arbitrarily far from `1`.
  have hfar (n : ℕ) : ∃ ξ ∈ X, 2 * n < m ξ := by
    by_contra! hc
    refine hinf (Set.Finite.of_finite_image ((((finite_setOf_len_le 1 (2 * n)).prod
      Set.finite_univ)).subset ?_) hinj)
    rintro _ ⟨ξ, hξ, rfl⟩
    exact ⟨by simpa [(hend hξ).len_ray] using hc ξ hξ, trivial⟩
  choose ξ hξ hmξ using hfar
  choose ζ hζ h1ζ using fun n ↦ (hξ n).1
  obtain ⟨D, hD⟩ := hS.exists_len_le_of_isNatural hE
  have hseg n : ray (ξ n) 1 n ∈ hull (ofVertex 1) (ofVertex (ray (ξ n) 1 (m (ξ n)))) := by
    rw [mem_hull_ofVertex, (hend (hξ n)).len_ray, (hend (hξ n)).len_ray]
    have h2 := (hend (hξ n)).len_ray (ray (ξ n) 1 n) (m (ξ n) - n)
    rw [← ray_add, Nat.add_sub_cancel' (by have := hmξ n; omega)] at h2
    have := hmξ n
    omega
  choose e he hce using fun n ↦ hD _ _ h1 (hm _ (hξ n)) _ (hseg n)
  -- Translate the middle vertices `c n` near `1`.
  let c n := ray (ξ n) 1 n
  have hc n : c n ∈ hull (ζ n) (ξ n) := ray_mem_hull_of_mem (h1ζ n) n
  have hlen n : len 1 ((e n)⁻¹ * c n) ≤ D := by
    rw [← len_mul_left (e n), mul_one, mul_inv_cancel_left, len_comm]
    exact hce n
  obtain ⟨q, hq, hlim⟩ := exists_tendsto_supportLines (hyperfilter ℕ)
    (fun n ↦ smul_mem_supportLines (e n)⁻¹ (hζ n)) (finite_setOf_len_le 1 D)
    fun n ↦ ⟨(e n)⁻¹ * c n, hlen n, mem_hull_smul.mpr (by simpa using hc n)⟩
  have hnear : ∀ w ∈ hull q.1 q.2, ∃ e' ∈ pathStab E, len w e' ≤ D := by
    intro w hw
    obtain ⟨n, hn, hwn⟩ := (((eventually_gt_atTop (2 * (len 1 w + D))).filter_mono
      Nat.hyperfilter_le_atTop).and
        (hlim ((isClopen_through w).2.mem_nhds hw))).exists
    have hw' : e n * w ∈ hull (ζ n) (ξ n) := by simpa using mem_hull_smul.mp hwn
    have h2 : len (e n * w) (c n) ≤ len 1 w + D := by
      rw [← len_mul_left (e n)⁻¹, inv_mul_cancel_left]
      have := len_triangle w 1 ((e n)⁻¹ * c n)
      have := hlen n
      rw [len_comm w 1] at *
      omega
    have h3 : len 1 (c n) = n := (hend (hξ n)).len_ray 1 n
    have h4 := mem_hull_ofVertex.mp (hseg n)
    rw [(hend (hξ n)).len_ray, (hend (hξ n)).len_ray] at h4
    change n + len (c n) _ = _ at h4
    have h5 := len_triangle 1 (e n * w) (c n)
    have h6 := len_triangle (c n) (e n * w) (ray (ξ n) 1 (m (ξ n)))
    rw [len_comm (c n) (e n * w)] at h6
    rw [len_comm 1 (e n * w)] at h5
    have h7 := hmξ n
    obtain ⟨e', he', h8⟩ := hD _ _ h1 (hm _ (hξ n)) _ (mem_hull_of_len_lt (p := (ζ n, ξ n)) hw'
      (h1ζ n) (ray_mem_hull_of_mem (h1ζ n) _) (hseg n) (by change len _ (c n) < _; omega)
      (by change len _ (c n) < _; omega))
    exact ⟨(e n)⁻¹ * e', mul_mem (inv_mem (he n)) he', by
      rwa [← len_mul_left (e n), mul_inv_cancel_left]⟩
  obtain ⟨-, w, hw⟩ := id hq
  exact (hμ.notMem_limitSet_pathStab hbr hS hE hcyc hq).1
    (mem_limitSet_of_near (isLine_of_mem_supportLines hμ.isLine hq).1 hw hnear)

/-- `ray:finite` -/
theorem IsStationary.finite_specialEnds (hbr : BrinkmannExpansion) (hS : IsSystem f t height)
    (hμ : IsStationary f t μ) : (specialEnds μ).Finite := by
  let A : Set (ℤ → G ⧸ f.range) := {E | (IsPath f t E ∧
    ∀ n, 3 ≤ (branches (windowStab n n E)).ncard) ∧ ∀ n, ¬IsCyclic (windowStab n n E)}
  have hA : A.Finite := hS.finite_setOf_branches.subset fun E hE ↦ hE.1
  refine (hA.biUnion fun E hE ↦ hμ.finite_ends hbr hS hE.1.1 hE.2
    (isNatural_iff.mpr (by simpa using hE.1.2))).subset ?_
  rintro ξ ⟨ζ, ζ', h, h', h1, h2, h3⟩
  obtain ⟨E, hE⟩ := hμ.exists_isTrajectoryOf hS h
  obtain ⟨E', hE'⟩ := hμ.exists_isTrajectoryOf hS h'
  obtain rfl := hμ.trajectory_unique hbr hS h hE hE' rfl
  refine Set.mem_biUnion (x := E) ⟨⟨hE.isPath, fun n ↦ ?_⟩, hE.not_isCyclic⟩
    ⟨⟨ζ, h, .inr h1⟩, fun n ↦ (hE.mem_limitSet n).2⟩
  obtain ⟨a, ha⟩ := Option.ne_none_iff_exists'.mp ((hE.mem_limitSet n).1.1 1)
  obtain ⟨b, hb⟩ := Option.ne_none_iff_exists'.mp ((hE'.mem_limitSet n).1.1 1)
  obtain ⟨c, hc⟩ := Option.ne_none_iff_exists'.mp ((hE.mem_limitSet n).2.1 1)
  dsimp only at ha hb hc
  rw [ha, hc] at h1
  rw [hb, hc] at h2
  rw [ha, hb] at h3
  exact three_le_ncard ⟨ζ, (hE.mem_limitSet n).1, ha⟩ ⟨ζ', (hE'.mem_limitSet n).1, hb⟩
    ⟨ξ, (hE.mem_limitSet n).2, hc⟩ (by simpa using h3) (by simpa using h1) (by simpa using h2)

/-- If there is no special end, then finitely many letters of a support line after `1` determine the
letter before `1`. -/
private lemma exists_past_eq (hμ : μ.IsLine) (h : ¬(specialEnds μ).Nonempty) :
    ∃ N, ∀ p ∈ supportLines μ, ∀ q ∈ supportLines μ, 1 ∈ hull p.1 p.2 → 1 ∈ hull q.1 q.2 →
      (∀ k ≤ N, ray p.2 1 k = ray q.2 1 k) → p.1 1 = q.1 1 := by
  by_contra! hc
  choose p hp q hq hp1 hq1 hray hne using hc
  obtain ⟨p', hp', hlp⟩ := exists_tendsto_supportLines (hyperfilter ℕ) hp (Set.finite_singleton 1)
    fun n ↦ ⟨1, rfl, hp1 n⟩
  obtain ⟨q', hq', hlq⟩ := exists_tendsto_supportLines (hyperfilter ℕ) hq (Set.finite_singleton 1)
    fun n ↦ ⟨1, rfl, hq1 n⟩
  have h2 : p'.2 = q'.2 := Flow.ext' fun v ↦ by
    have h3 := tendsto_iff.mp ((continuous_snd.tendsto p').comp hlp) v
    have h4 := tendsto_iff.mp ((continuous_snd.tendsto q').comp hlq) v
    obtain ⟨n, h3, h4, hn⟩ := (h3.and (h4.and ((eventually_gt_atTop (len 1 v)).filter_mono
      Nat.hyperfilter_le_atTop))).exists
    rw [← h3, ← h4, Function.comp_apply, Function.comp_apply, ← dir_ray hn, ← dir_ray hn,
      hray n n le_rfl]
  have h5 : p'.1 1 ≠ q'.1 1 := by
    have h3 := tendsto_iff.mp ((continuous_fst.tendsto p').comp hlp) 1
    have h4 := tendsto_iff.mp ((continuous_fst.tendsto q').comp hlq) 1
    obtain ⟨n, h3, h4⟩ := (h3.and h4).exists
    rw [← h3, ← h4]
    exact hne n
  have on {x : ℕ → Flow ι × Flow ι} {y} (hy : y ∈ supportLines μ)
      (hx : ∀ n, 1 ∈ hull (x n).1 (x n).2) (hl : Tendsto x (hyperfilter ℕ) (𝓝 y)) :
      y.1 1 ≠ y.2 1 :=
    ((isClopen_through 1).1.mem_of_tendsto hl (.of_forall hx)).resolve_left
      ((isLine_of_mem_supportLines hμ hy).1 1)
  exact h ⟨p'.2, p'.1, q'.1, hp', h2 ▸ hq', on hp' hp1 hlp, h2 ▸ on hq' hq1 hlq, h5⟩

theorem IsStationary.nonempty_specialEnds (hbr : BrinkmannExpansion) (hS : IsSystem f t height)
    (hμ : IsStationary f t μ) : (specialEnds μ).Nonempty := by
  by_contra h
  obtain ⟨N, hN⟩ := exists_past_eq hμ.isLine h
  obtain ⟨p, hp1, hp⟩ : ∃ p ∈ through 1, p ∈ supportLines μ := by
    by_contra! hc
    exact hμ.mass_ne_zero (MeasureTheory.measure_mono_null (fun p hp ↦ hc p hp)
      (MeasureTheory.ae_iff.mp (ae_mem_supportLines μ)))
  obtain ⟨hp₁, hp₂, -⟩ := isLine_of_mem_supportLines hμ.isLine hp
  -- Follow the line backwards.
  let v n := ray p.1 1 n
  let x n := (v n)⁻¹ • p
  have hx n : x n ∈ supportLines μ := smul_mem_supportLines _ hp
  have hv n : v n ∈ hull p.1 p.2 := by
    rw [hull_comm]
    exact ray_mem_hull_of_mem (by rwa [hull_comm]) n
  have hx1 n : 1 ∈ hull (x n).1 (x n).2 := mem_hull_smul.mpr (by simpa using hv n)
  have hstep n : x (n + 1) = (step (x n).1 1)⁻¹ • x n ∧ v (n + 1) = v n * step (x n).1 1 := by
    have h1 : v (n + 1) = v n * step (x n).1 1 := by
      obtain ⟨a, ha⟩ := Option.ne_none_iff_exists'.mp (hp₁ (v n))
      have ha' : (x n).1 1 = some a := by simpa [x] using ha
      simp only [v] at ha ⊢
      rw [ray_succ, step, step, ha, ha']
      simp
    exact ⟨by simp only [x, h1, mul_inv_rev, mul_smul], h1⟩
  have hend n : (x n).2.IsEnd := isEnd_smul.mpr hp₂
  -- One step back, the next letters are the last letter and the old ones.
  have hback n k : ray (x (n + 1)).2 1 (k + 1) = (step (x n).1 1)⁻¹ * ray (x n).2 1 k := by
    obtain ⟨a, ha⟩ : ∃ a, (x n).1 1 = some a :=
      Option.ne_none_iff_exists'.mp (isEnd_smul.mpr hp₁ 1)
    have hs : step (x n).1 1 = gen a := by simp [step, ha]
    have hne : (x n).2 1 ≠ some a := ha ▸ ((hx1 n).resolve_left (by simp [ha])).symm
    have h2 : (x (n + 1)).2 1 = some a.bar := by
      rw [(hstep n).1, hs]
      change (x n).2 (_⁻¹⁻¹ * 1) = _
      by_contra hc
      exact hne ((x n).2.eq_some_iff.mpr (by simpa using hc))
    rw [Nat.add_comm k, ray_add _ _ 1 k, ray_succ _ _ 0, ray_zero, step, h2, hs, ← smul_ray,
      Option.elim_some, gen_bar, one_mul, mul_one, (hstep n).1, hs]
    rfl
  obtain ⟨i, j, hij, hr⟩ : ∃ i j, i < j ∧ ∀ k ≤ N, ray (x i).2 1 k = ray (x j).2 1 k := by
    have hfin : {g : Fin (N + 1) → FreeGroup ι | ∀ k, g k ∈ {w | len 1 w ≤ N}}.Finite :=
      Set.Finite.pi' fun _ ↦ finite_setOf_len_le 1 N
    have hm : Set.MapsTo (fun n (k : Fin (N + 1)) ↦ ray (x n).2 1 (k : ℕ)) Set.univ
        {g | ∀ k, g k ∈ {w | len 1 w ≤ N}} := fun n _ k ↦
      ((hend n).len_ray 1 k).trans_le (Nat.le_of_lt_succ k.2)
    obtain ⟨i, -, j, -, hne, h⟩ := Set.infinite_univ.exists_ne_map_eq_of_mapsTo hm hfin
    have h' k (hk : k ≤ N) : ray (x i).2 1 k = ray (x j).2 1 k :=
      congrFun h ⟨k, Nat.lt_succ_of_le hk⟩
    rcases hne.lt_or_gt with hlt | hlt
    exacts [⟨i, j, hlt, h'⟩, ⟨j, i, hlt, fun k hk ↦ (h' k hk).symm⟩]
  have key n : (∀ k ≤ N, ray (x (i + n)).2 1 k = ray (x (j + n)).2 1 k) ∧
      (v i)⁻¹ * v (i + n) = (v j)⁻¹ * v (j + n) := by
    induction n with
    | zero => exact ⟨hr, by simp⟩
    | succ n ih =>
      have hs : step (x (i + n)).1 1 = step (x (j + n)).1 1 := by
        rw [step, step, hN _ (hx _) _ (hx _) (hx1 _) (hx1 _) ih.1]
      refine ⟨fun k hk ↦ ?_, ?_⟩
      · rcases k with _ | k
        · rfl
        · rw [← add_assoc, ← add_assoc, hback, hback, hs, ih.1 k (by omega)]
      · rw [← add_assoc, ← add_assoc, (hstep _).2, (hstep _).2, ← mul_assoc, ← mul_assoc, ih.2, hs]
  have hray (i n : ℕ) : ray ((v i)⁻¹ • p.1) 1 n = (v i)⁻¹ * v (i + n) := by
    simp only [v]
    rw [ray_add, ← smul_ray, inv_mul_cancel]
  have heq : (v i)⁻¹ • p.1 = (v j)⁻¹ • p.1 := by
    refine tendsto_nhds_unique (tendsto_ray _ 1) ?_
    simp only [hray, (key _).2]
    simpa only [hray] using tendsto_ray ((v j)⁻¹ • p.1) 1
  refine (hμ.not_isRational hbr hS hp).1 ⟨hp₁, v j * (v i)⁻¹, fun h ↦ ?_, ?_⟩
  · exact hij.ne (hp₁.ray_injective 1 (mul_inv_eq_one.mp h).symm)
  · rw [mul_smul, heq, smul_inv_smul]

end Gersten
