module

public import Gersten.System.Core
import TauCeti.GroupTheory.FreeGroup.Howson

/-!
# Finite windows

This file proves `ann:window-bound` for aligned windows, `ann:distinct-paths` and
`stat:window-finiteness`, and the bound on natural vertices from `car:window-cores`.
-/

public section

open scoped Pointwise

namespace Gersten

section Cyclic

variable {P : Type*} [Group P]

private lemma isCyclic_of_reducedRank_eq_zero [Group.FG P] (h : reducedRank P = 0) :
    IsCyclic P := by
  classical
  obtain ⟨S, hS, hS'⟩ := Group.rank_spec P
  rw [reducedRank, dite_eq_left ‹_›] at h
  obtain ⟨a, ha⟩ := Finset.card_le_one_iff_subset_singleton.mp (by omega : S.card ≤ 1)
  refine isCyclic_iff_exists_zpowers_eq_top.mpr ⟨a, top_le_iff.mp ?_⟩
  rw [← hS', Subgroup.zpowers_eq_closure]
  exact Subgroup.closure_mono (by exact_mod_cast ha)

/-- `pre:cyclic-off-diagonal` -/
private lemma IsStronglyInert.isCyclic_inf [IsFreeGroup P] {E : Subgroup P}
    (hE : IsStronglyInert E) {g : P} (hg : g ∉ E) : IsCyclic ↥(E ⊓ MulAut.conj g • E) := by
  classical
  have hne : (1 : P) ≠ g⁻¹ := fun h ↦ hg (inv_eq_one.mp h.symm ▸ E.one_mem)
  have h := hE.2 E hE.1 {1, g⁻¹} ?_
  · have hfg : (E ⊓ MulAut.conj g • E).FG :=
      hE.1.inf_of_isFreeGroup ((isMulFG_congr (Subgroup.equivSMul (MulAut.conj g) E)).mp hE.1)
    have : Group.FG ↥(E ⊓ MulAut.conj g • E) := (Group.fg_iff_subgroup_fg _).mpr hfg
    rw [Finset.sum_pair hne] at h
    rw [inv_one, map_one, one_smul, inf_idem, inv_inv] at h
    exact isCyclic_of_reducedRank_eq_zero (by omega)
  · have key {k} (hk : k ∈ E) {i} (hi : i ∈ E) (h : g⁻¹ = k * 1 * i) : False :=
      hg (E.inv_mem_iff.mp (by simpa [h] using E.mul_mem hk hi))
    rw [Finset.coe_pair, Set.injOn_pair]
    intro h
    obtain ⟨k, hk, i, hi, h⟩ := DoubleCoset.eq.mp h
    exact (key hk hi h).elim

end Cyclic

variable {ι G : Type*} [Group G] {f : FreeGroup ι →* G} {u : G}

/-- The stabilizer in `F` of an edge. -/
private def edgeStab (c : G ⧸ f.range) : Subgroup (FreeGroup ι) :=
  (MulAction.stabilizer G c).comap f

private lemma mem_edgeStab {h : G} {x : FreeGroup ι} :
    x ∈ edgeStab (h : G ⧸ f.range) ↔ ∃ y, h * f y * h⁻¹ = f x := by
  change (f x * h : G ⧸ f.range) = h ↔ _
  rw [eq_comm, QuotientGroup.eq]
  exact exists_congr fun y ↦ ⟨fun h ↦ by simp [h, mul_assoc], fun h ↦ by simp [← h, mul_assoc]⟩

/-- The subgroup `S` of the stabilizer of `h * F`, in the frame `h`. -/
private def inFrame (f : FreeGroup ι →* G) (h : G) (S : Subgroup (FreeGroup ι)) :
    Subgroup (FreeGroup ι) := (MulAut.conj h⁻¹ • S.map f).comap f

private lemma mem_inFrame {h : G} {S : Subgroup (FreeGroup ι)} {y : FreeGroup ι} :
    y ∈ inFrame f h S ↔ ∃ x ∈ S, f x = h * f y * h⁻¹ := by
  simp [inFrame, Subgroup.mem_pointwise_smul_iff_inv_smul_mem]

/-- Subgroups that are conjugate in `G` are isomorphic. -/
private lemma nonempty_mulEquiv (hf : Function.Injective f) {A B : Subgroup (FreeGroup ι)} (g : G)
    (h : ∀ x ∈ A, ∃ y ∈ B, g * f y * g⁻¹ = f x) (h' : ∀ y ∈ B, ∃ x ∈ A, g * f y * g⁻¹ = f x) :
    Nonempty (A ≃* B) := by
  have : A.map f = MulAut.conj g • B.map f := by
    ext z
    simp only [Subgroup.mem_map, Subgroup.mem_smul_pointwise_iff_exists, MulAut.smul_def,
      MulAut.conj_apply]
    constructor
    · rintro ⟨x, hx, rfl⟩
      obtain ⟨y, hy, h⟩ := h x hx
      exact ⟨_, ⟨y, hy, rfl⟩, h⟩
    · rintro ⟨_, ⟨y, hy, rfl⟩, rfl⟩
      obtain ⟨x, hx, h⟩ := h' y hy
      exact ⟨x, hx, h.symm⟩
  exact ⟨((A.equivMapOfInjective f hf).trans (MulEquiv.subgroupCongr this)).trans
    ((Subgroup.equivSMul _ _).symm.trans (B.equivMapOfInjective f hf).symm)⟩

private lemma nonempty_equiv_inFrame (hf : Function.Injective f) {h : G}
    {S : Subgroup (FreeGroup ι)} (hS : S ≤ edgeStab (h : G ⧸ f.range)) :
    Nonempty (S ≃* inFrame f h S) := by
  refine nonempty_mulEquiv hf h (fun x hx ↦ ?_) fun y hy ↦ ?_
  · obtain ⟨y, hy⟩ := mem_edgeStab.mp (hS hx)
    exact ⟨y, mem_inFrame.mpr ⟨x, hx, hy.symm⟩, hy⟩
  · obtain ⟨x, hx, h⟩ := mem_inFrame.mp hy
    exact ⟨x, hx, h.symm⟩

/-- Part of `ann:frames`. The stabilizer in `S` of a neighbour of the edge `h * F` is the
intersection of a conjugate of `S` with the overlap of the edge group and its neighbour. -/
private lemma nonempty_equiv_inf (hf : Function.Injective f) {h : G} {S : Subgroup (FreeGroup ι)}
    (hS : S ≤ edgeStab (h : G ⧸ f.range)) (p : FreeGroup ι) :
    Nonempty (↥(S ⊓ edgeStab ((h * f p * u : G) : G ⧸ f.range)) ≃*
      ↥((MulAut.conj u • f.range).comap f ⊓ MulAut.conj p⁻¹ • inFrame f h S)) := by
  have key {y : FreeGroup ι} : y ∈ (MulAut.conj u • f.range).comap f ⊓
      MulAut.conj p⁻¹ • inFrame f h S ↔
        (∃ z, f z = u⁻¹ * f y * u) ∧ ∃ x ∈ S, f x = h * f (p * y * p⁻¹) * h⁻¹ := by
    simp [Subgroup.mem_pointwise_smul_iff_inv_smul_mem, mem_inFrame]
  refine nonempty_mulEquiv hf (h * f p) (fun x hx ↦ ?_) fun y hy ↦ ?_
  · obtain ⟨y, hy⟩ := mem_edgeStab.mp (hS hx.1)
    obtain ⟨z, hz⟩ := mem_edgeStab.mp hx.2
    refine ⟨p⁻¹ * y * p, key.mpr ⟨⟨z, ?_⟩, x, hx.1, ?_⟩, ?_⟩
    · rw [← hy] at hz
      simp only [map_mul, map_inv]
      have : f y = h⁻¹ * (h * f p * u * f z * (h * f p * u)⁻¹) * h := by rw [hz]; group
      rw [this]
      group
    · rw [← hy]
      simp [mul_assoc]
    · rw [← hy]
      simp [mul_assoc]
  · obtain ⟨⟨z, hz⟩, x, hx, h⟩ := key.mp hy
    refine ⟨x, ⟨hx, mem_edgeStab.mpr ⟨z, ?_⟩⟩, ?_⟩
    · rw [hz, h]
      simp [mul_assoc]
    · rw [h]
      simp [mul_assoc]

variable (hf : Function.Injective f) (hu : IsStronglyInert ((MulAut.conj u • f.range).comap f))
  {S : Subgroup (FreeGroup ι)} {h : G}

include hf hu

private lemma fg_inf (hS : S.FG) (hSh : S ≤ edgeStab (h : G ⧸ f.range)) (p : FreeGroup ι) :
    (S ⊓ edgeStab ((h * f p * u : G) : G ⧸ f.range)).FG := by
  obtain ⟨e⟩ := nonempty_equiv_inf (u := u) hf hSh p
  obtain ⟨e'⟩ := nonempty_equiv_inFrame hf hSh
  exact (isMulFG_congr e).mpr (hu.1.inf_of_isFreeGroup
    ((isMulFG_congr (e'.trans (Subgroup.equivSMul _ _))).mp hS))

/-- The bound of `ann:window-bound` for one more edge at an end of one window with stabilizer
`S`. -/
private lemma sum_edgeStab_le (hS : S.FG) (hSh : S ≤ edgeStab (h : G ⧸ f.range))
    (Q : Finset (G ⧸ f.range)) (hQ : ∀ c ∈ Q, ∃ p, c = (h * f p * u : G))
    (horb : ∀ c ∈ Q, ∀ c' ∈ Q, ∀ x ∈ S, f x • c = c' → c = c') :
    ∑ c ∈ Q, reducedRank ↥(S ⊓ edgeStab c) ≤ reducedRank S := by
  classical
  choose! p hp using hQ
  obtain ⟨e'⟩ := nonempty_equiv_inFrame hf hSh
  have hinj {c} (hc : c ∈ Q) {c'} (hc' : c' ∈ Q) (heq : DoubleCoset.mk (inFrame f h S)
      ((MulAut.conj u • f.range).comap f) (p c) = DoubleCoset.mk _ _ (p c')) : c = c' := by
    obtain ⟨k, hk, i, ⟨_, ⟨z, rfl⟩, hz⟩, hpc⟩ := DoubleCoset.eq.mp heq
    obtain ⟨x, hx, hxk⟩ := mem_inFrame.mp hk
    refine horb c hc c' hc' x hx ?_
    have hz : u * f z * u⁻¹ = f i := hz
    rw [hp c hc, hp c' hc', hpc, hxk]
    refine QuotientGroup.eq.mpr ⟨z, ?_⟩
    change _ = (h * f k * h⁻¹ * (h * f (p c) * u))⁻¹ * _
    rw [map_mul, map_mul, ← hz]
    group
  calc
    _ = ∑ q ∈ Q.image p, reducedRank ↥((MulAut.conj u • f.range).comap f ⊓
          MulAut.conj q⁻¹ • inFrame f h S) := by
      rw [Finset.sum_image fun c hc c' hc' h ↦ hinj hc hc' (congrArg _ h)]
      refine Finset.sum_congr rfl fun c hc ↦ ?_
      obtain ⟨e⟩ := nonempty_equiv_inf (u := u) hf hSh (p c)
      rw [← reducedRank_congr e, ← hp c hc]
    _ ≤ _ := by
      rw [reducedRank_congr e']
      refine hu.2 _ ((isMulFG_congr e').mp hS) _ ?_
      rw [Finset.coe_image]
      rintro _ ⟨c, hc, rfl⟩ _ ⟨c', hc', rfl⟩ h
      exact congrArg p (hinj hc hc' h)

/-- Two different neighbours of an edge have a cyclic common stabilizer. -/
private lemma isCyclic_edgeStab {p q : FreeGroup ι}
    (hpq : ((h * f p * u : G) : G ⧸ f.range) ≠ (h * f q * u : G)) :
    IsCyclic ↥(edgeStab (h : G ⧸ f.range) ⊓ edgeStab ((h * f q * u : G) : G ⧸ f.range) ⊓
      edgeStab ((h * f p * u : G) : G ⧸ f.range)) := by
  obtain ⟨e⟩ := nonempty_equiv_inf (u := u) hf (h := h) (S := edgeStab (h : G ⧸ f.range) ⊓
    edgeStab ((h * f q * u : G) : G ⧸ f.range)) inf_le_left p
  refine e.isCyclic.mpr ?_
  have hg : p⁻¹ * q ∉ (MulAut.conj u • f.range).comap f := by
    rintro ⟨_, ⟨z, rfl⟩, hz⟩
    have hz : u * f z * u⁻¹ = f (p⁻¹ * q) := hz
    refine hpq (QuotientGroup.eq.mpr ⟨z, ?_⟩)
    rw [map_mul, map_inv] at hz
    calc f z = u⁻¹ * (u * f z * u⁻¹) * u := by group
      _ = _ := by rw [hz]; group
  have := hu.isCyclic_inf hg
  refine Subgroup.isCyclic_of_le (inf_le_inf_left _ ?_)
    (H' := (MulAut.conj u • f.range).comap f ⊓ MulAut.conj (p⁻¹ * q) •
      (MulAut.conj u • f.range).comap f)
  rw [map_mul, mul_smul]
  refine Subgroup.pointwise_smul_le_pointwise_smul_iff.mpr fun y hy ↦ ?_
  obtain ⟨x, hx, hxy⟩ := mem_inFrame.mp hy
  obtain ⟨z, hz⟩ := mem_edgeStab.mp hx.2
  rw [Subgroup.mem_pointwise_smul_iff_inv_smul_mem]
  refine ⟨_, ⟨z, rfl⟩, ?_⟩
  change u * f z * u⁻¹ = f (_ * y * _)
  have : f y = h⁻¹ * (h * f q * u * f z * (h * f q * u)⁻¹) * h := by rw [hz, hxy]; group
  simp only [map_mul, map_inv, this]
  group

omit hf hu

section Shape

variable {t : G} {height : G →* Multiplicative ℤ} {l r : ℕ} {E E' : ℤ → G ⧸ f.range}
  {x : FreeGroup ι}

private lemma IsWindow.of_smul (hE : IsWindow f t l r E)
    (h : ∀ s ∈ Set.Icc (-l : ℤ) r, f x • E s = E' s) : IsWindow f t l r E' := by
  refine ⟨?_, fun s hs ↦ ?_⟩
  · rw [← h 0 (by simp), hE.zero]
    exact QuotientGroup.eq.mpr ⟨x⁻¹, by simp⟩
  · obtain ⟨a, p, h1, h2⟩ := hE.step s hs
    simp only [Set.mem_Ico, Set.mem_Icc] at h hs
    exact ⟨f x * a, p, by rw [← h s (by omega), h1]; rfl,
      by rw [← h (s + 1) (by omega), h2, mul_assoc (f x), mul_assoc (f x)]; rfl⟩

private lemma windowStab_smul (h : ∀ s ∈ Set.Icc (-l : ℤ) r, f x • E s = E' s) :
    windowStab l r E' = MulAut.conj x • windowStab l r E := by
  ext y
  rw [Subgroup.mem_pointwise_smul_iff_inv_smul_mem]
  refine forall₂_congr fun s hs ↦ ?_
  simp [← h s hs, mul_smul, inv_smul_eq_iff]

private lemma windowStab_eq_inf {l' r' : ℕ} {j : ℤ}
    (h : Set.Icc (-l' : ℤ) r' = insert j (Set.Icc (-l : ℤ) r)) (E : ℤ → G ⧸ f.range) :
    windowStab l' r' E = windowStab l r E ⊓ edgeStab (E j) := by
  ext y
  change (∀ s ∈ _, _) ↔ (∀ s ∈ _, _) ∧ f y • E j = E j
  rw [h, Set.forall_mem_insert, and_comm]

private lemma windowStab_zero (hE : E 0 = (1 : G)) : windowStab 0 0 E = ⊤ := by
  refine top_le_iff.mp fun y _ s hs ↦ ?_
  obtain rfl : s = 0 := by simpa using hs
  rw [hE]
  exact QuotientGroup.eq.mpr ⟨y⁻¹, by simp⟩

/-- Windows are built from the edge `F` by adding one edge at an end at a time. The new edge `j` is
a neighbour of the old edge `k`. -/
private lemma IsSystem.induction [Finite ι] [DecidableEq ι] (hS : IsSystem f t height)
    {motive : ℕ → ℕ → Prop} (zero : motive 0 0)
    (step : ∀ (l r l' r' : ℕ) (j k : ℤ) (u : G),
      IsStronglyInert ((MulAut.conj u • f.range).comap f) →
      Set.Icc (-l' : ℤ) r' = insert j (Set.Icc (-l : ℤ) r) → k ∈ Set.Icc (-l : ℤ) r →
      (∀ E, IsWindow f t l' r' E → IsWindow f t l r E ∧
        ∀ h : G, E k = h → ∃ p, E j = (h * f p * u : G)) →
      motive l r → motive l' r') (l r : ℕ) : motive l r := by
  induction l with
  | zero =>
    induction r with
    | zero => exact zero
    | succ r ih =>
      refine step 0 r 0 (r + 1) (r + 1) r t hS.inert_left (by ext; simp; omega) (by simp)
        (fun E hE ↦ ⟨⟨hE.zero, fun s hs ↦ hE.step s ?_⟩, fun h hh ↦ ?_⟩) ih
      · simp at hs ⊢; omega
      · obtain ⟨h', p, h1, h2⟩ := hE.step r (by simp)
        obtain ⟨q, hq⟩ := QuotientGroup.eq.mp (hh.symm.trans h1)
        exact ⟨q * p, by rw [h2, map_mul, hq]; congr 1; group⟩
  | succ l ih =>
    refine step l r (l + 1) r (-(l + 1)) (-l) t⁻¹ hS.inert_right (by ext; simp; omega) (by simp)
      (fun E hE ↦ ⟨⟨hE.zero, fun s hs ↦ hE.step s ?_⟩, fun h hh ↦ ?_⟩) ih
    · simp at hs ⊢; omega
    · obtain ⟨h', p, h1, h2⟩ := hE.step (-(l + 1)) (by simp; omega)
      rw [show (-(l + 1) + 1 : ℤ) = -l by ring, hh] at h2
      obtain ⟨q, hq⟩ := QuotientGroup.eq.mp h2
      refine ⟨q, h1.trans (QuotientGroup.eq.mpr ⟨p, ?_⟩)⟩
      rw [hq]
      group

variable [Finite ι] [DecidableEq ι]

lemma IsSystem.fg_windowStab (hS : IsSystem f t height) (hE : IsWindow f t l r E) :
    (windowStab l r E).FG := by
  induction l, r using hS.induction with
  | zero =>
    rw [windowStab_zero hE.zero]
    exact (Group.fg_iff_subgroup_fg _).mp inferInstance
  | step l r l' r' j k u hu hj hk hstep ih =>
    obtain ⟨hE, h⟩ := hstep E hE
    obtain ⟨h', hh'⟩ := QuotientGroup.mk_surjective (E k)
    obtain ⟨p, hp⟩ := h h' hh'.symm
    rw [windowStab_eq_inf hj, hp]
    exact fg_inf hS.injective hu (ih hE) (fun y hy ↦ by rw [hh']; exact hy k hk) p

/-- Two different windows of the same shape have a cyclic common stabilizer. -/
theorem IsSystem.isCyclic_inf (hS : IsSystem f t height)
    (hE : IsWindow f t l r E) (hE' : IsWindow f t l r E')
    (hne : ∃ s ∈ Set.Icc (-l : ℤ) r, E s ≠ E' s) :
    IsCyclic ↥(windowStab l r E ⊓ windowStab l r E') := by
  induction l, r using hS.induction with
  | zero =>
    obtain ⟨s, hs, h⟩ := hne
    obtain rfl : s = 0 := by simpa using hs
    exact absurd (hE.zero.trans hE'.zero.symm) h
  | step l r l' r' j k u hu hj hk hstep ih =>
    obtain ⟨hE, h⟩ := hstep E hE
    obtain ⟨hE', h'⟩ := hstep E' hE'
    rw [windowStab_eq_inf hj, windowStab_eq_inf hj]
    by_cases hs : ∃ s ∈ Set.Icc (-l : ℤ) r, E s ≠ E' s
    · have := ih hE hE' hs
      exact Subgroup.isCyclic_of_le (inf_le_inf inf_le_left inf_le_left)
    · push Not at hs
      rw [hj, Set.exists_mem_insert] at hne
      have hne := hne.resolve_right (by push Not; exact hs)
      obtain ⟨a, ha⟩ := QuotientGroup.mk_surjective (E k)
      obtain ⟨p, hp⟩ := h a ha.symm
      obtain ⟨q, hq⟩ := h' a (by rw [← hs k hk, ha])
      rw [hp, hq] at hne ⊢
      have := isCyclic_edgeStab hS.injective hu hne
      refine Subgroup.isCyclic_of_le (le_inf (le_inf ?_ ?_) ?_) (H' := edgeStab (a : G ⧸ f.range) ⊓
        edgeStab ((a * f q * u : G) : G ⧸ f.range) ⊓ edgeStab ((a * f p * u : G) : G ⧸ f.range))
      · exact fun y hy ↦ by rw [ha]; exact hy.1.1 k hk
      · exact inf_le_right.trans inf_le_right
      · exact inf_le_left.trans inf_le_right

/-- `ann:distinct-paths`, in the form used for boundary points: an irrational end lies in the limit
set of at most one window stabilizer of a given shape. -/
theorem IsSystem.eq_of_mem_limitSet (hS : IsSystem f t height)
    (hE : IsWindow f t l r E) (hE' : IsWindow f t l r E') {ξ : Flow ι} (hξ : ¬ξ.IsRational)
    (h : ξ ∈ Flow.limitSet (windowStab l r E)) (h' : ξ ∈ Flow.limitSet (windowStab l r E')) :
    ∀ s ∈ Set.Icc (-l : ℤ) r, E s = E' s := by
  by_contra! hne
  have := hS.isCyclic_inf hE hE' hne
  refine hξ (Flow.isRational_of_mem_limitSet
    (E := windowStab l r E ⊓ windowStab l r E') ?_)
  rw [Flow.limitSet_inf (hS.fg_windowStab hE) (hS.fg_windowStab hE')]
  exact ⟨h, h'⟩

/-- Two windows are equivalent if they lie in one `F`-orbit. -/
private def orbitSetoid (f : FreeGroup ι →* G) (l r : ℕ) : Setoid (ℤ → G ⧸ f.range) where
  r E E' := ∃ x, ∀ s ∈ Set.Icc (-l : ℤ) r, f x • E s = E' s
  iseqv := {
    refl _ := ⟨1, by simp⟩
    symm := fun ⟨x, hx⟩ ↦ ⟨x⁻¹, fun s hs ↦ by rw [map_inv, inv_smul_eq_iff, hx s hs]⟩
    trans := fun ⟨x, hx⟩ ⟨y, hy⟩ ↦
      ⟨y * x, fun s hs ↦ by rw [map_mul, mul_smul, hx s hs, hy s hs]⟩ }

omit [Finite ι] [DecidableEq ι] in
private lemma exists_smul_out (E : ℤ → G ⧸ f.range) : ∃ x, ∀ s ∈ Set.Icc (-l : ℤ) r,
    f x • (Quotient.mk (orbitSetoid f l r) E).out s = E s :=
  Quotient.mk_out (s := orbitSetoid f l r) E

omit [Finite ι] [DecidableEq ι] in
private lemma exists_smul_eq_out (E : ℤ → G ⧸ f.range) : ∃ x, ∀ s ∈ Set.Icc (-l : ℤ) r,
    f x • E s = (Quotient.mk (orbitSetoid f l r) E).out s :=
  (orbitSetoid f l r).symm (exists_smul_out E)

omit [Finite ι] [DecidableEq ι] in
private lemma reducedRank_windowStab (h : ∀ s ∈ Set.Icc (-l : ℤ) r, f x • E s = E' s) :
    reducedRank (windowStab l r E) = reducedRank (windowStab l r E') := by
  rw [windowStab_smul h]
  exact reducedRank_congr (Subgroup.equivSMul _ _)

/-- The rank bound for one representative of each orbit. -/
private lemma IsSystem.sum_out_le (hS : IsSystem f t height) (l r : ℕ) :
    ∀ Q : Finset (Quotient (orbitSetoid f l r)), (∀ q ∈ Q, IsWindow f t l r q.out) →
      ∑ q ∈ Q, reducedRank (windowStab l r q.out) ≤ reducedRank (FreeGroup ι) := by
  classical
  induction l, r using hS.induction with
  | zero =>
    intro Q hQ
    obtain rfl | ⟨q, hq⟩ := Q.eq_empty_or_nonempty
    · simp
    have : Q = {q} := by
      refine Finset.eq_singleton_iff_unique_mem.mpr ⟨hq, fun q' hq' ↦ ?_⟩
      refine Quotient.out_equiv_out.mp ⟨1, fun s hs ↦ ?_⟩
      obtain rfl : s = 0 := by simpa using hs
      rw [(hQ q hq).zero, (hQ q' hq').zero, map_one, one_smul]
    rw [this, Finset.sum_singleton, windowStab_zero (hQ q hq).zero]
    exact (reducedRank_congr Subgroup.topEquiv).le
  | step l r l' r' j k u hu hj hk hstep ih =>
    intro Q hQ
    let m (q : Quotient (orbitSetoid f l' r')) := Quotient.mk (orbitSetoid f l r) q.out
    have hsub {s : ℤ} (hs : s ∈ Set.Icc (-l : ℤ) r) : s ∈ Set.Icc (-l' : ℤ) r' := hj ▸ .inr hs
    have hm {q} (hq : q ∈ Q) : IsWindow f t l r (m q).out := by
      obtain ⟨x, hx⟩ := exists_smul_eq_out (l := l) (r := r) q.out
      exact (hstep _ (hQ q hq)).1.of_smul hx
    rw [← Finset.sum_fiberwise_of_maps_to fun q hq ↦ Finset.mem_image_of_mem m hq]
    refine (Finset.sum_le_sum fun q₀ hq₀ ↦ ?_).trans
      (ih (Q.image m) (by simpa only [Finset.forall_mem_image] using fun q hq ↦ hm hq))
    -- Move the windows over one orbit so that they extend the same shorter window.
    have hE₀ : IsWindow f t l r q₀.out := by
      obtain ⟨q, hq, rfl⟩ := Finset.mem_image.mp hq₀
      exact hm hq
    obtain ⟨h, hh⟩ := QuotientGroup.mk_surjective (q₀.out k)
    have hx (q) (hq : q ∈ Q.filter (m · = q₀)) :
        ∃ x, ∀ s ∈ Set.Icc (-l : ℤ) r, f x • q.out s = q₀.out s := by
      obtain ⟨-, rfl⟩ := Finset.mem_filter.mp hq
      exact exists_smul_eq_out (l := l) (r := r) q.out
    choose! x hx using hx
    have hinj {q} (hq : q ∈ Q.filter (m · = q₀)) {q'} (hq' : q' ∈ Q.filter (m · = q₀)) {y}
        (hy : y ∈ windowStab l r q₀.out)
        (h : f y • f (x q) • q.out j = f (x q') • q'.out j) : q = q' := by
      refine Quotient.out_equiv_out.mp ⟨(x q')⁻¹ * y * x q, fun s hs ↦ ?_⟩
      rw [map_mul, map_mul, map_inv, mul_smul, mul_smul, inv_smul_eq_iff]
      rw [hj] at hs
      obtain rfl | hs := hs
      · exact h
      · rw [hx q hq s hs, hx q' hq' s hs, hy s hs]
    calc
      _ = ∑ c ∈ (Q.filter (m · = q₀)).image fun q ↦ f (x q) • q.out j,
            reducedRank ↥(windowStab l r q₀.out ⊓ edgeStab c) := by
        rw [Finset.sum_image fun q hq q' hq' h ↦ hinj hq hq' (one_mem _) (by simpa using h)]
        refine Finset.sum_congr rfl fun q hq ↦ ?_
        rw [reducedRank_windowStab (x := x q) (E' := fun s ↦ f (x q) • q.out s) fun _ _ ↦ rfl,
          windowStab_eq_inf hj, windowStab_smul (x := 1) (E := q₀.out)
            (E' := fun s ↦ f (x q) • q.out s) fun s hs ↦ by simp [hx q hq s hs],
          map_one, one_smul]
      _ ≤ _ := by
        refine sum_edgeStab_le hS.injective hu (hS.fg_windowStab hE₀)
          (fun y hy ↦ by rw [hh]; exact hy k hk) _ ?_ ?_
        · simp only [Finset.forall_mem_image]
          intro q hq
          have hw := (hQ q (Finset.mem_filter.mp hq).1).of_smul (x := x q) fun _ _ ↦ rfl
          exact (hstep _ hw).2 h ((hx q hq k hk).trans hh.symm)
        · simp only [Finset.forall_mem_image]
          intro q hq q' hq' y hy h
          rw [hinj hq hq' hy h]

/-- Part of `ann:window-bound`, for aligned windows. The reduced ranks of the stabilizers of windows
of one shape in different `F`-orbits add up to at most the reduced rank of `F`. -/
theorem IsSystem.sum_reducedRank_le (hS : IsSystem f t height) (T : Finset (ℤ → G ⧸ f.range))
    (hT : ∀ E ∈ T, IsWindow f t l r E)
    (horb : ∀ E ∈ T, ∀ E' ∈ T, ∀ x, (∀ s ∈ Set.Icc (-l : ℤ) r, f x • E s = E' s) → E = E') :
    ∑ E ∈ T, reducedRank (windowStab l r E) ≤ reducedRank (FreeGroup ι) := by
  classical
  refine le_trans (le_of_eq ?_) (hS.sum_out_le l r (T.image (Quotient.mk _)) ?_)
  · rw [Finset.sum_image fun E hE E' hE' h ↦
      have ⟨x, hx⟩ : ∃ x, _ := (Quotient.eq (r := orbitSetoid f l r)).mp h
      horb E hE E' hE' x hx]
    refine Finset.sum_congr rfl fun E _ ↦ ?_
    obtain ⟨x, hx⟩ := exists_smul_out (l := l) (r := r) E
    exact (reducedRank_windowStab hx).symm
  · simp only [Finset.forall_mem_image]
    intro E hE
    obtain ⟨x, hx⟩ := exists_smul_eq_out (l := l) (r := r) E
    exact (hT E hE).of_smul hx

/-- `car:window-cores`, the bound on natural vertices. At most `2 * reducedRank F` windows of a
given shape have a stabilizer whose hull branches at `1`. -/
theorem IsSystem.card_le_of_branches (hS : IsSystem f t height) (T : Finset (ℤ → G ⧸ f.range))
    (hT : ∀ E ∈ T, IsWindow f t l r E ∧ 3 ≤ (branches (windowStab l r E)).ncard)
    (hinj : ∀ E ∈ T, ∀ E' ∈ T, (∀ s ∈ Set.Icc (-l : ℤ) r, E s = E' s) → E = E') :
    T.card ≤ 2 * reducedRank (FreeGroup ι) := by
  classical
  have hw {E} (hE : E ∈ T) : IsWindow f t l r (Quotient.mk (orbitSetoid f l r) E).out := by
    obtain ⟨x, hx⟩ := exists_smul_eq_out (l := l) (r := r) E
    exact (hT E hE).1.of_smul hx
  have h := hS.sum_out_le l r (T.image (Quotient.mk _))
    (by simpa only [Finset.forall_mem_image] using fun E hE ↦ hw hE)
  refine le_trans ?_ (Nat.mul_le_mul_left 2 h)
  rw [Finset.card_eq_sum_card_image (Quotient.mk (orbitSetoid f l r)) T, Finset.mul_sum]
  refine Finset.sum_le_sum fun q hq ↦ ?_
  -- The windows in the orbit of a window with stabilizer `K` correspond to cosets of `K`.
  have hx (E) (hE : E ∈ T.filter (Quotient.mk (orbitSetoid f l r) · = q)) :
      ∃ x, ∀ s ∈ Set.Icc (-l : ℤ) r, f x⁻¹ • q.out s = E s := by
    obtain ⟨-, rfl⟩ := Finset.mem_filter.mp hE
    obtain ⟨x, hx⟩ := exists_smul_out (l := l) (r := r) E
    exact ⟨x⁻¹, by simpa using hx⟩
  choose! x hx using hx
  have hinj' {E} (hE : E ∈ T.filter (Quotient.mk (orbitSetoid f l r) · = q)) {E'}
      (hE' : E' ∈ T.filter (Quotient.mk (orbitSetoid f l r) · = q))
      (h : x E * (x E')⁻¹ ∈ windowStab l r q.out) : E = E' := by
    refine hinj E (Finset.mem_filter.mp hE).1 E' (Finset.mem_filter.mp hE').1 fun s hs ↦ ?_
    rw [← hx E hE s hs, ← hx E' hE' s hs, map_inv, inv_smul_eq_iff, ← mul_smul, ← map_mul,
      h s hs]
  have hq : IsWindow f t l r q.out := by
    obtain ⟨E, hE, rfl⟩ := Finset.mem_image.mp hq
    exact hw hE
  rw [← Finset.card_image_of_injOn (f := x) fun E hE E' hE' h ↦ hinj' hE hE' (by simp [h])]
  refine card_le_two_mul_reducedRank (hS.fg_windowStab hq) _ ?_ ?_
  · simp only [Finset.forall_mem_image]
    intro E hE
    rw [← windowStab_smul (hx E hE)]
    exact (hT E (Finset.mem_filter.mp hE).1).2
  · simp only [Finset.forall_mem_image]
    exact fun E hE E' hE' h ↦ congrArg x (hinj' hE hE' h)

/-- `stat:window-finiteness`. Only finitely many windows of a given shape have a noncyclic
stabilizer whose hull contains a given vertex `v`. -/
theorem IsSystem.exists_finset_window (hS : IsSystem f t height) (l r : ℕ) (v : FreeGroup ι) :
    ∃ T : Finset (ℤ → G ⧸ f.range), ∀ E, IsWindow f t l r E → ¬IsCyclic (windowStab l r E) →
      (∃ ξ ∈ Flow.limitSet (windowStab l r E), ∃ ζ ∈ Flow.limitSet (windowStab l r E),
        v ∈ Flow.hull ξ ζ) → ∃ E' ∈ T, ∀ s ∈ Set.Icc (-l : ℤ) r, E s = E' s := by
  classical
  let A : Set (Quotient (orbitSetoid f l r)) :=
    {q | IsWindow f t l r q.out ∧ reducedRank (windowStab l r q.out) ≠ 0}
  have hA : A.Finite := by
    by_contra hA
    obtain ⟨Q, hQ, hcard⟩ := Set.Infinite.exists_subset_card_eq hA (reducedRank (FreeGroup ι) + 1)
    have h1 := hS.sum_out_le l r Q fun q hq ↦ (hQ hq).1
    have h2 := Finset.card_nsmul_le_sum Q (fun q ↦ reducedRank (windowStab l r q.out)) 1
      fun q hq ↦ Nat.one_le_iff_ne_zero.mpr (hQ hq).2
    simp only [smul_eq_mul, mul_one] at h2
    omega
  have hB := hA.biUnion fun q hq ↦ (Flow.finite_setOf_coset_mem_hull
    (hS.fg_windowStab hq.1) v).image fun c s ↦ f c.out • q.out s
  refine ⟨hB.toFinset, fun E hE hcyc ⟨ξ, hξ, ζ, hζ, hv⟩ ↦ ?_⟩
  obtain ⟨x, hx⟩ := exists_smul_out (l := l) (r := r) E
  set q := Quotient.mk (orbitSetoid f l r) E
  have hstab := windowStab_smul hx
  have hlim : Flow.limitSet (windowStab l r E) = x • Flow.limitSet (windowStab l r q.out) := by
    rw [hstab]
    exact Flow.limitSet_conj x _
  have hq : q ∈ A := by
    refine ⟨hE.of_smul (exists_smul_eq_out E).choose_spec, fun h ↦ ?_⟩
    rw [reducedRank_windowStab hx] at h
    have := (Group.fg_iff_subgroup_fg _).mpr (hS.fg_windowStab hE)
    exact hcyc (isCyclic_of_reducedRank_eq_zero h)
  refine ⟨fun s ↦ f (x : FreeGroup ι ⧸ windowStab l r q.out).out • q.out s, ?_, fun s hs ↦ ?_⟩
  · rw [Set.Finite.mem_toFinset]
    exact Set.mem_biUnion hq ⟨x, ⟨x, rfl, ξ, hlim ▸ hξ, ζ, hlim ▸ hζ, hv⟩, rfl⟩
  · obtain ⟨y, hy⟩ := QuotientGroup.mk_out_eq_mul (windowStab l r q.out) x
    change E s = f _ • q.out s
    rw [hy, map_mul, mul_smul, y.2 s hs, hx s hs]

end Shape

end Gersten
