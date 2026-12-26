module

public import PaperLib.GroupTheory.HyperbolicProjectionHierarchy.TightGeodesic.RipsHyperbolic
import Mathlib.Tactic.Linarith

/-!
# A cochain criterion for slim triangles

For functions `f` and `ρ` on the vertices of a graph, we integrate `ρ df` along walks. If `f` and
`ρ` are 1-Lipschitz and the integral over every closed walk is at most a constant times its length,
then the graph is hyperbolic. This replaces the usual count of the cells of a van Kampen diagram:
each side of a fat triangle has its own cochain, supported near that side.
-/

public section

open SimpleGraph

namespace Gersten

variable {V : Type*} {Γ : SimpleGraph V}

/-- The integral of `2ρ df` along a walk. -/
@[expose] def walkIntegral (f ρ : V → ℤ) {u v : V} (p : Γ.Walk u v) : ℤ :=
  (p.darts.map fun d ↦ (ρ d.fst + ρ d.snd) * (f d.snd - f d.fst)).sum

private lemma walkIntegral_append (f ρ : V → ℤ) {u v w : V} (p : Γ.Walk u v) (q : Γ.Walk v w) :
    walkIntegral f ρ (p.append q) = walkIntegral f ρ p + walkIntegral f ρ q := by
  simp [walkIntegral]

private lemma exists_cutoff (hΓ : Γ.Connected) {S : Set V} (hS : S.Nonempty) (w : ℕ) :
    ∃ ρ : V → ℤ, (∀ u v, Γ.Adj u v → |ρ u - ρ v| ≤ 1) ∧ (∀ u, 0 ≤ ρ u ∧ ρ u ≤ w) ∧
      (∀ u ∈ S, ρ u = w) ∧ ∀ u, (∀ v ∈ S, w ≤ Γ.dist u v) → ρ u = 0 := by
  have hne (u) : {n | ∃ v ∈ S, Γ.dist u v = n}.Nonempty := ⟨_, hS.some, hS.some_mem, rfl⟩
  let D (u : V) : ℕ := sInf {n | ∃ v ∈ S, Γ.dist u v = n}
  have hD (u v) (h : Γ.Adj u v) : D u ≤ D v + 1 := by
    obtain ⟨x, hx, hd⟩ := Nat.sInf_mem (hne v)
    have h1 : D u ≤ Γ.dist u x := Nat.sInf_le ⟨x, hx, rfl⟩
    have h2 := hΓ.dist_triangle (u := u) (v := v) (w := x)
    rw [dist_eq_one_iff_adj.mpr h] at h2
    have h3 : Γ.dist v x = D v := hd
    omega
  refine ⟨fun u ↦ max 0 (w - D u), fun u v h ↦ ?_, fun u ↦ by dsimp only; omega, fun u hu ↦ ?_,
    fun u hu ↦ ?_⟩ <;> dsimp only
  · have := hD u v h
    have := hD v u h.symm
    rw [abs_le]
    omega
  · have : D u ≤ 0 := Nat.sInf_le ⟨u, hu, dist_self⟩
    omega
  · obtain ⟨x, hx, hd⟩ := Nat.sInf_mem (hne u)
    have : Γ.dist u x = D u := hd
    have := hu x hx
    omega

/-- The cochain of a geodesic `g`: it is `2w` on each edge of `g` and vanishes far from `g`. -/
private lemma exists_cochain (hΓ : Γ.Connected) {a b : V} {g : Γ.Walk a b} (hg : g.IsGeodesic)
    (w : ℕ) : ∃ f ρ : V → ℤ, (∀ u v, Γ.Adj u v → |f u - f v| ≤ 1) ∧
      (∀ u v, Γ.Adj u v → |ρ u - ρ v| ≤ 1) ∧ walkIntegral f ρ g = 2 * w * g.length ∧
      (∀ {u v} (q : Γ.Walk u v), -(2 * w * q.length) ≤ walkIntegral f ρ q) ∧
      ∀ {u v} (q : Γ.Walk u v), (∀ x ∈ g.support, ∀ y ∈ q.support, w ≤ Γ.dist x y) →
        walkIntegral f ρ q = 0 := by
  obtain ⟨ρ, h1, h2, h3, h4⟩ := exists_cutoff hΓ (S := {x | x ∈ g.support}) ⟨a, by simp⟩ w
  have hf (u v) (h : Γ.Adj u v) : |(Γ.dist a u : ℤ) - Γ.dist a v| ≤ 1 := by
    have e1 := hΓ.dist_triangle (u := a) (v := u) (w := v)
    have e2 := hΓ.dist_triangle (u := a) (v := v) (w := u)
    rw [dist_eq_one_iff_adj.mpr h] at e1
    rw [dist_eq_one_iff_adj.mpr h.symm] at e2
    rw [abs_le]
    omega
  refine ⟨fun u ↦ Γ.dist a u, ρ, hf, h1, ?_, fun q ↦ ?_, fun q hq ↦ ?_⟩
  · have key {u v} (q : Γ.Walk u v) (hq : ∀ x ∈ q.support, ρ x = w) :
        walkIntegral (fun u ↦ (Γ.dist a u : ℤ)) ρ q = 2 * w * (Γ.dist a v - Γ.dist a u) := by
      induction q with
      | nil => simp [walkIntegral]
      | cons h q ih =>
        have := ih fun x hx ↦ hq x (by simp [hx])
        have e1 := hq _ (Walk.start_mem_support _)
        have e2 := hq _ (List.mem_cons_of_mem _ q.start_mem_support)
        simp only [walkIntegral, Walk.darts_cons, List.map_cons, List.sum_cons] at this ⊢
        rw [this, e1, e2]
        ring
    rw [key g fun x hx ↦ h3 x hx, dist_self, ← Walk.isGeodesic_iff.mp hg]
    simp
  · induction q with
    | nil => simp [walkIntegral]
    | @cons u v _ h q ih =>
      simp only [walkIntegral, Walk.darts_cons, List.map_cons, List.sum_cons, Walk.length_cons,
        Nat.cast_add, Nat.cast_one] at ih ⊢
      have e := abs_le.mp (hf v u h.symm)
      nlinarith [h2 u, h2 v]
  · induction q with
    | nil => simp [walkIntegral]
    | @cons u v _ h q ih =>
      have := ih fun x hx y hy ↦ hq x hx y (by simp [hy])
      simp only [walkIntegral, Walk.darts_cons, List.map_cons, List.sum_cons] at this ⊢
      have e1 := h4 u fun x hx ↦ dist_comm (G := Γ) ▸ hq x hx u (by simp)
      have e2 := h4 v fun x hx ↦ dist_comm (G := Γ) ▸ hq x hx v (by simp)
      rw [this, e1, e2]
      simp

/-- A closed walk satisfies the isoperimetric bound with constant `C`. -/
private def IsBounded (Γ : SimpleGraph V) (C : ℕ) : Prop :=
  ∀ f ρ : V → ℤ, (∀ u v, Γ.Adj u v → |f u - f v| ≤ 1) → (∀ u v, Γ.Adj u v → |ρ u - ρ v| ≤ 1) →
    ∀ {a : V} (c : Γ.Walk a a), walkIntegral f ρ c ≤ C * c.length

private abbrev Far (w : ℕ) {a b c d : V} (p : Γ.Walk a b) (q : Γ.Walk c d) : Prop :=
  ∀ x ∈ p.support, ∀ y ∈ q.support, w ≤ Γ.dist x y

private lemma Far.symm {w : ℕ} {a b c d : V} {p : Γ.Walk a b} {q : Γ.Walk c d} (h : Far w p q) :
    Far w q p := fun x hx y hy ↦ dist_comm (G := Γ) ▸ h y hy x hx

/-- One side of a hexagon with three short sides. -/
private lemma side_le (hΓ : Γ.Connected) {C : ℕ} (hC : IsBounded Γ C) (w : ℕ) {m : ℕ}
    {a₁ b₁ a₂ b₂ a₃ b₃ : V} {p : Γ.Walk a₁ b₁} {q : Γ.Walk a₂ b₂} {r : Γ.Walk a₃ b₃}
    (hp : p.IsGeodesic) (hpq : Far w p q) (hpr : Far w p r) (h₁ : Γ.dist b₁ a₂ ≤ m)
    (h₂ : Γ.dist b₂ a₃ ≤ m) (h₃ : Γ.dist b₃ a₁ ≤ m) :
    2 * w * p.length ≤ 2 * w * (3 * m) + C * (p.length + q.length + r.length + 3 * m) := by
  obtain ⟨s₁, e₁⟩ := hΓ.exists_walk_length_eq_dist b₁ a₂
  obtain ⟨s₂, e₂⟩ := hΓ.exists_walk_length_eq_dist b₂ a₃
  obtain ⟨s₃, e₃⟩ := hΓ.exists_walk_length_eq_dist b₃ a₁
  obtain ⟨f, ρ, hf, hρ, i₁, i₂, i₃⟩ := exists_cochain hΓ hp w
  have := hC f ρ hf hρ (p.append (s₁.append (q.append (s₂.append (r.append s₃)))))
  simp only [walkIntegral_append, i₁, i₃ q hpq, i₃ r hpr, Walk.length_append, Nat.cast_add] at this
  have j₁ := i₂ s₁
  have j₂ := i₂ s₂
  have j₃ := i₂ s₃
  rw [← e₁] at h₁
  rw [← e₂] at h₂
  rw [← e₃] at h₃
  zify at h₁ h₂ h₃ ⊢
  have k : (s₁.length + s₂.length + s₃.length : ℤ) ≤ 3 * m := by linarith
  have k₁ := mul_le_mul_of_nonneg_left k (by positivity : (0 : ℤ) ≤ 2 * w)
  have k₂ := mul_le_mul_of_nonneg_left k (by positivity : (0 : ℤ) ≤ C)
  linarith

/-- A geodesic hexagon with three short sides whose long sides are far apart is small. -/
private lemma hexagon_le (hΓ : Γ.Connected) {C : ℕ} (hC : IsBounded Γ C) {w : ℕ} (hw : 0 < w)
    (hCw : 3 * C ≤ w) {m : ℕ} {a₁ b₁ a₂ b₂ a₃ b₃ : V} {p : Γ.Walk a₁ b₁} {q : Γ.Walk a₂ b₂}
    {r : Γ.Walk a₃ b₃} (hp : p.IsGeodesic) (hq : q.IsGeodesic) (hr : r.IsGeodesic)
    (hpq : Far w p q) (hpr : Far w p r) (hqr : Far w q r) (h₁ : Γ.dist b₁ a₂ ≤ m)
    (h₂ : Γ.dist b₂ a₃ ≤ m) (h₃ : Γ.dist b₃ a₁ ≤ m) : p.length ≤ 21 * m := by
  have e₁ := side_le hΓ hC w hp hpq hpr h₁ h₂ h₃
  have e₂ := side_le hΓ hC w hq hqr hpq.symm h₂ h₃ h₁
  have e₃ := side_le hΓ hC w hr hpr.symm hqr.symm h₃ h₁ h₂
  refine le_of_mul_le_mul_left ?_ hw
  have := Nat.mul_le_mul_right (p.length + q.length + r.length + 3 * m) hCw
  nlinarith [Nat.zero_le (w * q.length), Nat.zero_le (w * r.length)]

/-- A geodesic quadrilateral with two short sides whose long sides are far apart is small. -/
private lemma quadrilateral_le (hΓ : Γ.Connected) {C : ℕ} (hC : IsBounded Γ C) {w : ℕ} (hw : 0 < w)
    (hCw : 3 * C ≤ w) {m : ℕ} {a₁ b₁ a₂ b₂ : V} {p : Γ.Walk a₁ b₁} {q : Γ.Walk a₂ b₂}
    (hp : p.IsGeodesic) (hq : q.IsGeodesic) (hpq : Far w p q) (h₁ : Γ.dist b₁ a₂ ≤ m)
    (h₂ : Γ.dist b₂ a₁ ≤ m) : p.length ≤ 21 * m := by
  have e₁ := side_le hΓ hC w (r := .nil' b₂) hp hpq (fun x hx y hy ↦ hpq x hx y (by
    rw [Walk.support_nil, List.mem_singleton] at hy; simp [hy])) h₁ (by simp) h₂
  have e₂ := side_le hΓ hC w (r := .nil' b₁) hq hpq.symm (fun x hx y hy ↦ hpq.symm x hx y (by
    rw [Walk.support_nil, List.mem_singleton] at hy; simp [hy])) h₂ (by simp) h₁
  refine le_of_mul_le_mul_left ?_ hw
  have := Nat.mul_le_mul_right (p.length + q.length + 3 * m) hCw
  simp only [Walk.length_nil, add_zero] at e₁ e₂
  nlinarith [Nat.zero_le (w * q.length)]

private lemma exists_segment {x y : V} {p : Γ.Walk x y} (hp : p.IsGeodesic) {i j : ℕ} (hij : i ≤ j)
    (hj : j ≤ p.length) : ∃ q : Γ.Walk (p.getVert i) (p.getVert j), q.IsGeodesic ∧
      q.length = j - i ∧ ∀ v ∈ q.support, ∃ k, i ≤ k ∧ k ≤ j ∧ v = p.getVert k := by
  suffices ∃ q : Γ.Walk (p.getVert i) (p.getVert j), q.length = j - i ∧
      ∀ v ∈ q.support, ∃ k, i ≤ k ∧ k ≤ j ∧ v = p.getVert k by
    obtain ⟨q, h, h'⟩ := this
    exact ⟨q, by rw [Walk.isGeodesic_iff, h, hp.dist_getVert hij hj], h, h'⟩
  induction j, hij using Nat.le_induction with
  | base => exact ⟨.nil, by simp, fun v hv ↦ ⟨i, le_rfl, le_rfl, by simpa using hv⟩⟩
  | succ j hij ih =>
    obtain ⟨q, h, h'⟩ := ih (by omega)
    refine ⟨q.concat (p.adj_getVert_succ (by omega)), by simp [h]; omega, fun v hv ↦ ?_⟩
    rw [Walk.support_concat, List.mem_append, List.mem_singleton] at hv
    rcases hv with hv | rfl
    · obtain ⟨k, h₁, h₂, h₃⟩ := h' v hv
      exact ⟨k, h₁, by omega, h₃⟩
    · exact ⟨j + 1, by omega, le_rfl, rfl⟩

private lemma far_of_segment {w : ℕ} {a b c d : V} {q : Γ.Walk a b} {r : Γ.Walk c d} {A : ℕ → V}
    {i j : ℕ} (hr : ∀ v ∈ r.support, ∃ k, i ≤ k ∧ k ≤ j ∧ v = A k)
    (h : ∀ x ∈ q.support, ∀ k, i ≤ k → k ≤ j → w ≤ Γ.dist x (A k)) : Far w q r := by
  intro x hx y hy
  obtain ⟨k, h₁, h₂, rfl⟩ := hr y hy
  exact h x hx k h₁ h₂

/-- A geodesic with endpoints near two geodesics `A` and `B` that start at the same vertex, but
otherwise far from both, is short. -/
private lemma length_le (hΓ : Γ.Connected) {C : ℕ} (hC : IsBounded Γ C) {w : ℕ} (hw : 0 < w)
    (hCw : 3 * C ≤ w) {z x y a b : V} {A : Γ.Walk z x} {B : Γ.Walk z y} {q : Γ.Walk a b}
    (hA : A.IsGeodesic) (hB : B.IsGeodesic) (hq : q.IsGeodesic) (hqA : Far w q A) (hqB : Far w q B)
    {s r : ℕ} (hs : s ≤ A.length) (hr : r ≤ B.length) (hsa : Γ.dist (A.getVert s) a ≤ w + 1)
    (hrb : Γ.dist b (B.getVert r) ≤ w + 1) : q.length ≤ 21 * (2 * w + 1) := by
  classical
  let P (k : ℕ) : Prop := ∃ l ≤ r, Γ.dist (A.getVert k) (B.getVert l) ≤ w
  have hP : P 0 := ⟨0, by simp⟩
  obtain ⟨l, hl, hkl⟩ : P (Nat.findGreatest P s) := Nat.findGreatest_spec (Nat.zero_le s) hP
  have hks : Nat.findGreatest P s ≤ s := Nat.findGreatest_le s
  have hmax (k) (h : Nat.findGreatest P s < k) (h' : k ≤ s) : ¬P k :=
    Nat.findGreatest_is_greatest h h'
  generalize Nat.findGreatest P s = k at *
  obtain ⟨B', hB', -, hB''⟩ := exists_segment hB hl hr
  have hqB' : Far w q B'.reverse := far_of_segment (A := B.getVert) (i := l) (j := r)
    (by simpa using hB'') fun v hv k _ _ ↦ hqB v hv _ (B.getVert_mem_support k)
  rcases hks.eq_or_lt with rfl | hks
  · refine quadrilateral_le hΓ hC hw hCw hq hB'.reverse hqB' (by omega) ?_
    have := hΓ.dist_triangle (u := B.getVert l) (v := A.getVert k) (w := a)
    rw [dist_comm] at hkl
    omega
  · obtain ⟨A', hA', -, hA''⟩ := exists_segment (i := k + 1) hA hks hs
    refine hexagon_le hΓ hC hw hCw hq hB'.reverse hA' hqB'
      (far_of_segment hA'' fun v hv k _ _ ↦ hqA v hv _ (A.getVert_mem_support k))
      (Far.symm (far_of_segment (A := B.getVert) (i := l) (j := r) (by simpa using hB'') ?_))
      (by omega) ?_ (by omega)
    · intro v hv l' _ hl'
      obtain ⟨k', h₁, h₂, rfl⟩ := hA'' v hv
      by_contra h
      exact hmax k' h₁ h₂ ⟨l', hl', by omega⟩
    · have := hΓ.dist_triangle (u := B.getVert l) (v := A.getVert k) (w := A.getVert (k + 1))
      rw [hA.dist_getVert (Nat.le_add_right k 1) (by omega)] at this
      rw [dist_comm] at hkl
      omega

/-- If the integral of `2ρ df` over closed walks is at most linear in the length, uniformly over
1-Lipschitz `f` and `ρ`, then triangles are slim. -/
theorem isRipsHyperbolic_of_walkIntegral_le (hΓ : Γ.Connected) {C : ℕ}
    (hC : ∀ f ρ : V → ℤ, (∀ u v, Γ.Adj u v → |f u - f v| ≤ 1) →
      (∀ u v, Γ.Adj u v → |ρ u - ρ v| ≤ 1) → ∀ {a : V} (c : Γ.Walk a a),
        walkIntegral f ρ c ≤ C * c.length) : Γ.IsRipsHyperbolic := by
  classical
  obtain ⟨w, hw, hCw⟩ : ∃ w, 0 < w ∧ 3 * C ≤ w := ⟨3 * C + 1, by omega, by omega⟩
  refine ⟨21 * (2 * w + 1) + w + 1, hΓ, fun x y z p₁ p₂ p₃ h₁ h₂ h₃ v hv ↦ ?_⟩
  obtain ⟨t, rfl, ht⟩ := Walk.mem_support_iff_exists_getVert.mp hv
  let S (u : V) : Prop := u ∈ p₂.support ∨ u ∈ p₃.support
  -- the vertices of the two other sides lie on geodesics that start at `z`
  have hS {u} (hu : S u) : ∃ (y' : V) (A : Γ.Walk z y') (s : ℕ), A.IsGeodesic ∧ s ≤ A.length ∧
      u = A.getVert s ∧ ∀ v ∈ A.support, S v := by
    rcases hu with hu | hu
    · obtain ⟨s, hs, hs'⟩ := Walk.mem_support_iff_exists_getVert.mp
        (show u ∈ p₂.reverse.support by simpa using hu)
      exact ⟨x, p₂.reverse, s, h₂.reverse, hs', hs.symm, fun v hv ↦ .inl (by simpa using hv)⟩
    · obtain ⟨s, hs, hs'⟩ := Walk.mem_support_iff_exists_getVert.mp hu
      exact ⟨y, p₃, s, h₃, hs', hs.symm, fun v hv ↦ .inr hv⟩
  let P (k : ℕ) : Prop := ∃ u, S u ∧ Γ.dist (p₁.getVert k) u ≤ w
  by_cases hPt : P t
  · obtain ⟨u, hu, hd⟩ := hPt
    exact ⟨u, hu, by omega⟩
  obtain ⟨u, hu, hiu⟩ : P (Nat.findGreatest P t) :=
    Nat.findGreatest_spec (Nat.zero_le t) ⟨x, .inl (by simp), by simp⟩
  have hit : Nat.findGreatest P t < t := (Nat.findGreatest_le t).lt_of_ne fun h ↦
    hPt (h ▸ ⟨u, hu, hiu⟩)
  have hi (k) (h : Nat.findGreatest P t < k) (h' : k ≤ t) : ¬P k :=
    Nat.findGreatest_is_greatest h h'
  generalize Nat.findGreatest P t = i at *
  have hex : ∃ j, t ≤ j ∧ P j := ⟨p₁.length, ht, y, .inr (by simp), by simp⟩
  obtain ⟨htj, u', hu', hju⟩ := Nat.find_spec hex
  have hjL : Nat.find hex ≤ p₁.length := Nat.find_min' hex ⟨ht, y, .inr (by simp), by simp⟩
  have hj (k) (h : t ≤ k) (h' : k < Nat.find hex) : ¬P k := fun h'' ↦ Nat.find_min hex h' ⟨h, h''⟩
  generalize Nat.find hex = j at *
  have htj : t < j := htj.lt_of_ne fun h ↦ hPt (h ▸ ⟨u', hu', hju⟩)
  obtain ⟨q, hq, hql, hq'⟩ := exists_segment h₁ (i := i + 1) (j := j - 1) (by omega) (by omega)
  have hqS {y'} {A : Γ.Walk z y'} (hA : ∀ v ∈ A.support, S v) : Far w q A := by
    intro v hv v' hv'
    obtain ⟨k, k₁, k₂, rfl⟩ := hq' v hv
    by_contra h
    have : P k := ⟨v', hA v' hv', by omega⟩
    rcases le_total k t with hkt | hkt
    · exact hi k k₁ hkt this
    · exact hj k hkt (by omega) this
  obtain ⟨_, A, s, hA, hs, rfl, hAS⟩ := hS hu
  obtain ⟨_, B, r, hB, hr, rfl, hBS⟩ := hS hu'
  have e₁ := h₁.dist_getVert (i := i) (j := i + 1) (by omega) (by omega)
  have e₂ := h₁.dist_getVert (i := j - 1) (j := j) (by omega) (by omega)
  have key := length_le hΓ hC hw hCw hA hB hq (hqS hAS) (hqS hBS) hs hr
    (by
      have := hΓ.dist_triangle (u := A.getVert s) (v := p₁.getVert i) (w := p₁.getVert (i + 1))
      rw [dist_comm] at hiu
      omega)
    (by
      have := hΓ.dist_triangle (u := p₁.getVert (j - 1)) (v := p₁.getVert j) (w := B.getVert r)
      omega)
  refine ⟨A.getVert s, hu, ?_⟩
  have e₃ := h₁.dist_getVert (i := i) (j := t) (by omega) (by omega)
  have := hΓ.dist_triangle (u := p₁.getVert t) (v := p₁.getVert i) (w := A.getVert s)
  rw [dist_comm] at e₃
  omega

end Gersten
