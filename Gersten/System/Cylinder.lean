module

public import Gersten.System.Special
import Gersten.System.Lag

/-!
# A cylinder that cannot lose mass

This file proves parts of `ray:forcing` and the last step of `ann:combination`. The lines in the
support that contain a long segment of the ray to a special end `ξ` are mapped to lines that contain
a longer segment. So the lines that contain the whole ray have positive measure, which is
impossible. The lines may contain the segment in either direction, so we do not have to keep track
of orientations.
-/

public section

open MeasureTheory Filter Topology
open scoped ENNReal

namespace Gersten

variable {ι κ G : Type*} [Finite ι] [DecidableEq ι] [Finite κ] [DecidableEq κ] [Group G]
  {f : FreeGroup ι →* G} {t : G} {height : G →* Multiplicative ℤ} {μ : Current ι} {ξ : Flow ι}
  {p₀ : Flow ι × Flow ι}

open Flow

omit [Finite ι] in
/-- The translates of an irrational end that move the vertices of a ray to `1` are different. -/
private lemma injective_inv_ray_smul (hξ : ξ.IsEnd) (hirr : ¬ξ.IsRational) (v : FreeGroup ι) :
    Function.Injective fun n ↦ (ray ξ v n)⁻¹ • ξ := by
  intro n m h
  by_contra hnm
  refine hirr ⟨hξ, ray ξ v m * (ray ξ v n)⁻¹, fun h1 ↦ ?_, ?_⟩
  · exact hnm (hξ.ray_injective v (mul_inv_eq_one.mp h1).symm)
  · simp only at h
    rw [mul_smul, h, smul_inv_smul]

/-- Almost no line through `v` ends at a given irrational end. The translates of these lines along
the ray to the end are disjoint, have equal measure and pass through `1`. -/
private lemma measure_snd_eq_zero (μ : Current ι) (hξ : ξ.IsEnd) (hirr : ¬ξ.IsRational)
    (v : FreeGroup ι) : μ.toMeasure (through v ∩ {p | p.2 = ξ}) = 0 := by
  set A := through v ∩ {p : Flow ι × Flow ι | p.2 = ξ}
  have hA : MeasurableSet A := (isClopen_through v).isOpen.measurableSet.inter
    (isClosed_eq continuous_snd continuous_const).measurableSet
  let T (n : ℕ) : Set (Flow ι × Flow ι) := (ray ξ v n • ·) ⁻¹' A
  have hT n : μ.toMeasure (T n) = μ.toMeasure A := by
    rw [← Measure.map_apply (by fun_prop) hA, μ.map_smul]
  have hTm n : MeasurableSet (T n) := hA.preimage (by fun_prop)
  have hdisj : Pairwise (Function.onFun Disjoint T) := fun n m hnm ↦
    Set.disjoint_left.mpr fun p hn hm ↦ hnm (injective_inv_ray_smul hξ hirr v (by
      have h1 : ray ξ v n • p.2 = ξ := hn.2
      have h2 : ray ξ v m • p.2 = ξ := hm.2
      simp only
      rw [← eq_inv_smul_iff.mpr h1, ← eq_inv_smul_iff.mpr h2]))
  have hsub : ⋃ n, T n ⊆ through 1 := by
    refine Set.iUnion_subset fun n p hp ↦ ?_
    obtain ⟨h1, h2⟩ := hp
    have h2 : ray ξ v n • p.2 = ξ := h2
    have h1 : v ∈ hull (ray ξ v n • p.1) (ray ξ v n • p.2) := h1
    rw [h2] at h1
    refine (smul_through (ray ξ v n) 1).le ?_
    change _ * 1 ∈ hull (ray ξ v n • p.1) (ray ξ v n • p.2)
    rw [h2, mul_one]
    exact ray_mem_hull_of_mem h1 n
  by_contra h0
  have h1 := measure_iUnion (μ := μ.toMeasure) hdisj hTm
  simp only [hT, ENNReal.tsum_const_eq_top_of_ne_zero h0] at h1
  exact ((measure_mono hsub).trans_lt μ.mass_lt_top).ne h1

omit [Finite ι] in
/-- A line that contains a ray to `ξ` ends at `ξ`. -/
private lemma eq_of_forall_ray_mem {p : Flow ι × Flow ι} (hξ : ξ.IsEnd) (h₁ : p.1.IsEnd) {s : ℕ}
    (h : ∀ n ≥ s, ray ξ 1 n ∈ hull p.1 p.2) : p.1 = ξ ∨ p.2 = ξ := by
  by_contra! hc
  have key {q : Flow ι} (hq : q ≠ ξ) :
      ∃ w, ∀ n, len 1 w < n → q (ray ξ 1 n) = dir (ray ξ 1 n) w := by
    obtain ⟨w, hw⟩ : ∃ w, q w ≠ ξ w := by
      by_contra! h
      exact hq (Flow.ext' h)
    refine ⟨w, fun n hn ↦ apply_eq_dir (fun h ↦ ?_) (by rw [dir_ray hn]; exact hw.symm)⟩
    rw [← h, hξ.len_ray] at hn
    exact lt_irrefl _ hn
  obtain ⟨w, hw⟩ := key hc.1
  obtain ⟨w', hw'⟩ := key hc.2
  set n := 2 * len 1 w + len 1 w' + 1 + s
  refine ((h n (by omega)).resolve_left (h₁ _)) ?_
  rw [hw n (by omega), hw' n (by omega)]
  refine dir_eq_of_len_lt ?_
  have h1 := len_triangle w 1 w'
  have h2 := len_triangle 1 w (ray ξ 1 n)
  rw [hξ.len_ray] at h2
  rw [len_comm w 1] at h1
  rw [len_comm w] at h2
  omega

/-- What holds for the support lines that contain the whole ray to `ξ` from `ray ξ 1 s` on, and is
an open condition, holds for the support lines that contain a long part of this ray. -/
private lemma exists_forall_mem (hξ : ξ.IsEnd) (s : ℕ) {K : Set (Flow ι × Flow ι)} (hK : IsOpen K)
    (h : ∀ p ∈ supportLines μ, (∀ n ≥ s, ray ξ 1 n ∈ hull p.1 p.2) → p ∈ K) :
    ∃ N₀, ∀ N ≥ N₀, ∀ p ∈ supportLines μ, ray ξ 1 s ∈ hull p.1 p.2 → ray ξ 1 N ∈ hull p.1 p.2 →
      p ∈ K := by
  by_contra! hc
  choose N hN p hp hs hpN hpK using hc
  obtain ⟨q, hq, hlim⟩ := exists_tendsto_supportLines (hyperfilter ℕ) hp
    (Set.finite_singleton (ray ξ 1 s)) fun n ↦ ⟨_, rfl, hs n⟩
  refine hK.isClosed_compl.mem_of_tendsto hlim (.of_forall hpK) (h q hq fun n hn ↦ ?_)
  refine (isClopen_through (ray ξ 1 n)).1.mem_of_tendsto hlim ?_
  filter_upwards [(eventually_ge_atTop n).filter_mono Nat.hyperfilter_le_atTop] with m hm
  have := hN m
  refine mem_hull_of_between (hs m) (hpN m) ?_
  rw [hξ.len_ray_ray, hξ.len_ray_ray, hξ.len_ray_ray]
  omega

variable (hbr : BrinkmannExpansion) (hS : IsSystem f t height) (hμ : IsStationary f t μ)
  (hp₀ : p₀ ∈ supportLines μ)

include hbr hS hμ hp₀

/-- The second part of `ray:forcing`: the support lines that contain a long segment of the ray to
`ξ` have the same windows as the line `p₀`, which ends at `ξ`. -/
lemma IsStationary.exists_forall_mem_limitSet {E : ℤ → G ⧸ f.range} (hE : IsTrajectoryOf t μ E p₀)
    (l r s : ℕ) : ∃ N₀, ∀ N ≥ N₀, ∀ p ∈ supportLines μ, ray p₀.2 1 s ∈ hull p.1 p.2 →
      ray p₀.2 1 N ∈ hull p.1 p.2 →
        p.1 ∈ limitSet (windowStab l r E) ∧ p.2 ∈ limitSet (windowStab l r E) := by
  have hξ := (isLine_of_mem_supportLines hμ.isLine hp₀).2.1
  have hirr := (hμ.not_isRational hbr hS hp₀).2
  have restrict {E p} (hE : IsTrajectoryOf t μ E p) : IsWindow f t l r E ∧
      ¬IsCyclic (windowStab l r E) ∧
        p.1 ∈ limitSet (windowStab l r E) ∧ p.2 ∈ limitSet (windowStab l r E) := by
    have hle : windowStab (l + r) (l + r) E ≤ windowStab l r E :=
      windowStab_anti (by omega) (by omega)
    refine ⟨⟨(hE.isPath 0).zero, fun s hs ↦ hE.isPath.exists_step s⟩, fun hc ↦ ?_,
      limitSet_mono hle (hE.mem_limitSet _).1, limitSet_mono hle (hE.mem_limitSet _).2⟩
    exact hE.not_isCyclic (l + r)
      (isCyclic_of_injective (Subgroup.inclusion hle) (Subgroup.inclusion_injective hle))
  have congr {E E' : ℤ → G ⧸ f.range} (h : ∀ s ∈ Set.Icc (-l : ℤ) r, E s = E' s) :
      windowStab l r E = windowStab l r E' :=
    Subgroup.ext fun x ↦ forall₂_congr fun s hs ↦ by rw [h s hs]
  obtain ⟨T, hT⟩ := hS.exists_finset_window l r (ray p₀.2 1 s)
  -- The lines that do not lie in the domain of another window through `ray p₀.2 1 s`.
  let K : Set (Flow ι × Flow ι) := ⋂ E' ∈ {E' ∈ (T : Set (ℤ → G ⧸ f.range)) |
    p₀.2 ∉ limitSet (windowStab l r E')}, (limitSet (windowStab l r E') ×ˢ
      limitSet (windowStab l r E'))ᶜ
  have hK : IsOpen K := (T.finite_toSet.sep _).isOpen_biInter fun E' _ ↦
    ((isClosed_limitSet _).prod (isClosed_limitSet _)).isOpen_compl
  obtain ⟨N₀, hN₀⟩ := exists_forall_mem (μ := μ) hξ s hK fun p hp h ↦ by
    refine Set.mem_iInter₂.mpr fun E' hE' h' ↦ hE'.2 ?_
    rcases eq_of_forall_ray_mem hξ (isLine_of_mem_supportLines hμ.isLine hp).1 h with h | h
    · exact h ▸ h'.1
    · exact h ▸ h'.2
  refine ⟨N₀, fun N hN p hp hs hpN ↦ ?_⟩
  obtain ⟨E₁, hE₁⟩ := hμ.exists_isTrajectoryOf hS hp
  obtain ⟨hw, hcyc, h1, h2⟩ := restrict hE₁
  obtain ⟨E', hE'T, hE'⟩ := hT E₁ hw hcyc ⟨_, h1, _, h2, hs⟩
  have hmem : p₀.2 ∈ limitSet (windowStab l r E₁) := by
    by_contra hc
    exact Set.mem_iInter₂.mp (hN₀ N hN p hp hs hpN) E' ⟨hE'T, congr hE' ▸ hc⟩
      (congr hE' ▸ ⟨h1, h2⟩)
  have h3 := hS.eq_of_mem_limitSet hw (restrict hE).1 hirr hmem (restrict hE).2.2.2
  rw [← congr h3]
  exact ⟨h1, h2⟩

variable (h1 : 1 ∈ hull p₀.1 p₀.2)

include h1

/-- Part of `ray:forcing`: a support line that contains the ray to `ξ` from some vertex on also
contains the vertex `ray ξ 1 n₀`. The paper assumes only that the line contains a long segment. -/
private lemma IsStationary.exists_forall_ray_mem : ∃ n₀, ∀ s ≥ n₀, ∀ p ∈ supportLines μ,
    (∀ n ≥ s, ray p₀.2 1 n ∈ hull p.1 p.2) → ray p₀.2 1 n₀ ∈ hull p.1 p.2 := by
  obtain ⟨ξ₀, ξ⟩ := p₀
  obtain ⟨-, hξ, -⟩ := isLine_of_mem_supportLines hμ.isLine hp₀
  dsimp only at hξ h1 ⊢
  obtain ⟨n₀, hn₀⟩ := ((hμ.finite_specialEnds hbr hS).preimage
    (injective_inv_ray_smul hξ (hμ.not_isRational hbr hS hp₀).2 1).injOn).bddAbove
  -- One step back along the ray.
  have back {n : ℕ} (hn : n₀ ≤ n) {ζ} (hζ : (ζ, ξ) ∈ supportLines μ)
      (h : ray ξ 1 (n + 1) ∈ hull ζ ξ) : ray ξ 1 n ∈ hull ζ ξ := by
    have hend := (isLine_of_mem_supportLines hμ.isLine hζ).1
    have hend₀ := (isLine_of_mem_supportLines hμ.isLine hp₀).1
    by_contra hc
    have hc : ζ (ray ξ 1 n) = ξ (ray ξ 1 n) := by
      simp only [mem_hull, not_or, not_not] at hc
      exact hc.2
    obtain ⟨a, ha⟩ := Option.ne_none_iff_exists'.mp (hξ (ray ξ 1 n))
    have hr : ray ξ 1 (n + 1) = ray ξ 1 n * gen a := by rw [ray_succ, step, ha]; rfl
    have h2 : ζ (ray ξ 1 (n + 1)) ≠ some a.bar := hr ▸ ζ.eq_some_iff.mp (hc.trans ha)
    have h3 : ξ₀ (ray ξ 1 (n + 1)) = some a.bar := by
      by_contra h3
      rw [hr] at h3
      exact ((ray_mem_hull_of_mem h1 n).resolve_left (hend₀ _))
        ((ξ₀.eq_some_iff.mpr h3).trans ha.symm)
    have h4 : n + 1 ≤ n₀ := hn₀ (show _ ∈ specialEnds μ from
      ⟨(ray ξ 1 (n + 1))⁻¹ • ζ, (ray ξ 1 (n + 1))⁻¹ • ξ₀, smul_mem_supportLines _ hζ,
        smul_mem_supportLines _ hp₀, by simpa using h.resolve_left (hend _),
        by simpa using (ray_mem_hull_of_mem h1 (n + 1)).resolve_left (hend₀ _),
        by simpa [h3] using h2⟩)
    omega
  have key (k : ℕ) {ζ} (hζ : (ζ, ξ) ∈ supportLines μ) (h : ray ξ 1 (n₀ + k) ∈ hull ζ ξ) :
      ray ξ 1 n₀ ∈ hull ζ ξ := by
    induction k with
    | zero => exact h
    | succ k ih => exact ih (back (by omega) hζ h)
  refine ⟨n₀, fun s hs p hp h ↦ ?_⟩
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hs
  obtain ⟨ζ, ζ'⟩ := p
  rcases eq_of_forall_ray_mem hξ (isLine_of_mem_supportLines hμ.isLine hp).1 h with rfl | rfl
  · rw [hull_comm]
    exact key k (swap_mem_supportLines hp) (hull_comm ζ ζ' ▸ h _ le_rfl)
  · exact key k hp (h _ le_rfl)

/-- The end of the proof of `ann:combination`. The embeddings `θ` and `θ'` parametrize the domain
and the image of a partial conjugation that fixes the end `ξ` of `p₀` and preserves the current. The
partial conjugation cannot move the ray to `ξ` towards `ξ`. -/
theorem IsStationary.false_of_lag {θ θ' : FreeGroup κ →* FreeGroup ι} (hθ : Function.Injective θ)
    (hθ' : Function.Injective θ') (hcomap : μ.comap θ hθ = μ.comap θ' hθ') {η : Flow κ}
    (hdom : ∀ s, ∃ N₀, ∀ N ≥ N₀, ∀ p ∈ supportLines μ, ray p₀.2 1 s ∈ hull p.1 p.2 →
      ray p₀.2 1 N ∈ hull p.1 p.2 → p.1 ∈ limitSet θ.range ∧ p.2 ∈ limitSet θ.range)
    {D : ℕ} {i i' : ℕ → ℕ} (hi : ∀ n, len (θ (ray η 1 n)) (ray p₀.2 1 (i n)) ≤ D)
    (hsurj : ∀ m, ∃ n, len (θ (ray η 1 n)) (ray p₀.2 1 m) ≤ D)
    (hi' : ∀ n, len (θ' (ray η 1 n)) (ray p₀.2 1 (i' n)) ≤ D)
    (hlag : ∀ B, ∀ᶠ n in atTop, i n + B ≤ i' n) : False := by
  have hline {p} (hp : p ∈ supportLines μ) := isLine_of_mem_supportLines hμ.isLine hp
  have hirr := (hμ.not_isRational hbr hS hp₀).2
  obtain ⟨n₀, hn₀⟩ := hμ.exists_forall_ray_mem hbr hS hp₀ h1
  set ξ := p₀.2
  have hξ : ξ.IsEnd := (hline hp₀).2.1
  obtain ⟨D', hD'⟩ := exists_near_map hθ hθ' D
  obtain ⟨a, ha⟩ := hsurj n₀
  set s := n₀ + (i' a + D' + D + 1)
  obtain ⟨N₁, hN₁⟩ := exists_forall_mem hξ s (isClopen_through (ray ξ 1 n₀)).isOpen
    fun p hp h ↦ hn₀ s (by omega) p hp h
  obtain ⟨N₂, hN₂⟩ := hdom s
  obtain ⟨L, hL⟩ := eventually_atTop.mp (hlag (3 * D + D' + 2))
  obtain ⟨M, hM⟩ := ((Set.finite_lt_nat L).image i).bddAbove
  let U N : Set (Flow ι × Flow ι) := through (ray ξ 1 s) ∩ through (ray ξ 1 N)
  have hU N : IsClopen (U N) := (isClopen_through _).inter (isClopen_through _)
  set N₀ := N₁ + N₂ + M + 2 * D + s + 1
  -- The images of the lines in `U N` contain a longer segment.
  have hmaps N (hN : N₀ ≤ N) (m : Flow κ × Flow κ)
      (hm : m.map (map θ hθ) (map θ hθ) ∈ U N ∩ supportLines μ) :
      m.map (map θ' hθ') (map θ' hθ') ∈ U (N + 1) := by
    obtain ⟨⟨hs, hmN⟩, hmμ⟩ := hm
    have near {n b : ℕ} (hb : len (θ (ray η 1 b)) (ray ξ 1 n) ≤ D)
        (h : ray ξ 1 n ∈ hull (m.1.map θ hθ) (m.2.map θ hθ)) :
        Near (D' + D) (m.1.map θ' hθ', m.2.map θ' hθ') (ray ξ 1 (i' b)) := by
      obtain ⟨w, hw, h2⟩ := hD' m _ ⟨_, h, hb⟩
      refine ⟨w, hw, (len_triangle _ (θ' (ray η 1 b)) _).trans ?_⟩
      have := hi' b
      rw [len_comm] at this
      omega
    obtain ⟨b, hb⟩ := hsurj N
    have hbN : N ≤ i b + 2 * D := by
      have h2 := len_triangle (ray ξ 1 N) (θ (ray η 1 b)) (ray ξ 1 (i b))
      rw [hξ.len_ray_ray, len_comm (ray ξ 1 N)] at h2
      have := hi b
      omega
    have hLb : L ≤ b := by
      by_contra! hc
      have : i b ≤ M := hM ⟨b, hc, rfl⟩
      omega
    have h2 := hL b hLb
    have mem {n : ℕ} (hn : s ≤ n) (hn' : n ≤ N + 1) :
        ray ξ 1 n ∈ hull (m.1.map θ' hθ') (m.2.map θ' hθ') := by
      refine mem_hull_of_near (near ha (hN₁ N (by omega) _ hmμ hs hmN)) (near hb hmN) ?_ ?_ ?_
      · rw [mem_hull_ofVertex, hξ.len_ray_ray, hξ.len_ray_ray, hξ.len_ray_ray]
        omega
      · rw [hξ.len_ray_ray]
        omega
      · rw [hξ.len_ray_ray]
        omega
    exact ⟨mem le_rfl (by omega), mem (by omega) le_rfl⟩
  have hle N (hN : N₀ ≤ N) : μ.toMeasure (U N) ≤ μ.toMeasure (U (N + 1)) := by
    let P := Prod.map (map θ hθ) (map θ hθ) ⁻¹' (U N ∩ supportLines μ)
    calc μ.toMeasure (U N) ≤ μ.toMeasure (Prod.map (map θ hθ) (map θ hθ) '' P) := by
          refine measure_mono_ae ?_
          filter_upwards [ae_mem_supportLines μ] with p hp hpU
          obtain ⟨h2, h3⟩ := hN₂ N (by omega) p hp hpU.1 hpU.2
          rw [limitSet_range hθ] at h2 h3
          obtain ⟨m₁, -, h2⟩ := h2
          obtain ⟨m₂, -, h3⟩ := h3
          have h4 : Prod.map (map θ hθ) (map θ hθ) (m₁, m₂) = p := Prod.ext h2 h3
          exact ⟨(m₁, m₂), by rw [Set.mem_preimage, h4]; exact ⟨hpU, hp⟩, h4⟩
      _ = μ.toMeasure (Prod.map (map θ' hθ') (map θ' hθ') '' P) := by
          rw [← Current.comap_apply, hcomap, Current.comap_apply]
      _ ≤ μ.toMeasure (U (N + 1)) := by
          refine measure_mono ?_
          rintro _ ⟨m, hm, rfl⟩
          exact hmaps N hN m hm
  have hanti : Antitone fun k ↦ U (N₀ + k) := antitone_nat_of_succ_le fun k p hp ↦
    ⟨hp.1, mem_hull_of_between hp.1 hp.2 (by
      rw [hξ.len_ray_ray, hξ.len_ray_ray, hξ.len_ray_ray]
      omega)⟩
  have hconst k : μ.toMeasure (U N₀) ≤ μ.toMeasure (U (N₀ + k)) := by
    induction k with
    | zero => exact le_rfl
    | succ k ih => exact ih.trans (hle _ (by omega))
  have hpos : 0 < μ.toMeasure (U N₀) := measure_pos_of_mem_supportLines hp₀ (hU _)
    ⟨ray_mem_hull_of_mem h1 _, ray_mem_hull_of_mem h1 _⟩
  -- The lines that contain the whole ray have positive measure.
  have hinter : 0 < μ.toMeasure (⋂ k, U (N₀ + k)) := by
    rw [hanti.measure_iInter (fun k ↦ (hU _).isOpen.measurableSet.nullMeasurableSet)
      ⟨0, ((measure_mono Set.inter_subset_left).trans_lt
        ((μ.measure_through _).trans_lt μ.mass_lt_top)).ne⟩]
    exact hpos.trans_le (le_iInf hconst)
  refine hinter.ne' ?_
  have h2 := measure_snd_eq_zero μ hξ hirr (ray ξ 1 s)
  have h3 : μ.toMeasure (Prod.swap ⁻¹' (through (ray ξ 1 s) ∩ {p | p.2 = ξ})) = 0 := by
    rw [← Measure.map_apply measurable_swap ((isClopen_through _).isOpen.measurableSet.inter
      (isClosed_eq continuous_snd continuous_const).measurableSet), μ.map_swap, h2]
  refine measure_mono_null_ae ?_ (measure_union_null h3 h2)
  filter_upwards [hμ.isLine] with p hp hpU
  have hpU k := Set.mem_iInter.mp hpU k
  rcases eq_of_forall_ray_mem (s := N₀) hξ hp.1 (fun n hn ↦ by
    have := (hpU (n - N₀)).2
    rwa [Nat.add_sub_cancel' hn] at this) with h | h
  · exact .inl ⟨by
      have := (hpU 0).1
      rw [through, Set.mem_ofPred_eq, hull_comm] at this
      exact this, h⟩
  · exact .inr ⟨(hpU 0).1, h⟩

end Gersten
