module

public import Gersten.External.Collins.Conjugate
import Mathlib.Data.Set.Finite.Basic
import Mathlib.Order.Interval.Finset.Nat
import Mathlib.Algebra.Group.Pointwise.Set.Finite
import Mathlib.Tactic.Ring

/-!
# Crossing translates of `ρ`

Let `h ∈ ⟨S⟩ ∩ κ⟨T⟩κ⁻¹`. The words of `h` in `S` and of `κ⁻¹hκ` in `T` and two copies of `κ` form a
closed path. A highest translate of `ρ` passes from `⟨S⟩` to `κ⟨T⟩`.
-/

public section

open scoped Pointwise

namespace Gersten.Collins

variable {ι : Type} {r : FreeGroup ι} {S T : Set ι}

/-- A closed path passes for some `k` the edge with letter `c` at `kx` and the edge with letter `a`
at `ky`. This also holds modulo a subgroup `Z` without conjugates of elements of `P`. -/
@[expose] def HasPeaks (P : Set (PresentedGroup {r})) (c a : ι) (x y : PresentedGroup {r}) : Prop :=
  ∀ Z : Subgroup (PresentedGroup {r}), (∀ p ∈ P, ∀ k, k * p * k⁻¹ ∉ Z) →
    ∀ w, PresentedGroup.mk {r} w = 1 → chain Z 1 w ≠ 0 →
      ∃ k, chain Z 1 w (edge Z (k * x) c) ≠ 0 ∧ chain Z 1 w (edge Z (k * y) a) ≠ 0

variable {P : Set (PresentedGroup {r})} {c a : ι} {x y h : PresentedGroup {r}} {κ : FreeGroup ι}

lemma notMem_zpowers (h1 : 1 ∉ P) (hh : ∀ n : ℤ, n ≠ 0 → ∀ k, k⁻¹ * h ^ n * k ∉ P) {p}
    (hp : p ∈ P) (k : PresentedGroup {r}) : k * p * k⁻¹ ∉ Subgroup.zpowers h := by
  rintro ⟨n, hn⟩
  have hpn : p = k⁻¹ * h ^ n * k := by
    simp only at hn
    simp [hn, mul_assoc]
  obtain rfl | hn0 := eq_or_ne n 0
  · exact h1 (by simpa [hpn] using hp)
  · exact hh n hn0 k (hpn ▸ hp)

lemma notMem_bot (h1 : 1 ∉ P) {p} (hp : p ∈ P) (k : PresentedGroup {r}) :
    k * p * k⁻¹ ∉ (⊥ : Subgroup (PresentedGroup {r})) := by
  rw [Subgroup.mem_bot, conj_eq_one_iff]
  rintro rfl
  exact h1 hp

lemma mem_zpowers_conj {A : Subgroup (PresentedGroup {r})} {g z : PresentedGroup {r}}
    (hh : g⁻¹ * h * g ∈ A) (hz : z ∈ Subgroup.zpowers h) : g⁻¹ * z * g ∈ A := by
  obtain ⟨n, rfl⟩ := hz
  have := zpow_mem hh n
  rwa [show g⁻¹ * h * g = g⁻¹ * h * g⁻¹⁻¹ by simp, conj_zpow, inv_inv] at this

lemma mem_of_chain_ne_zero {Z : Subgroup (PresentedGroup {r})} {s : FreeGroup ι}
    {v u : PresentedGroup {r}} {b : ι} (hs : s ∈ Subgroup.closure (FreeGroup.of '' S))
    (hZ : ∀ z ∈ Z, v⁻¹ * z * v ∈ letterSubgroup r S) (hu : chain Z v s (edge Z u b) ≠ 0) :
    b ∈ S ∧ v⁻¹ * u ∈ letterSubgroup r S := by
  obtain ⟨hb, u', hu', h⟩ := exists_of_chain_ne_zero hs hu
  refine ⟨hb, ?_⟩
  simpa [mul_assoc] using mul_mem (inv_mem (hZ _ (mk_eq_mk_iff.mp h))) hu'

/-- Two vertices of `κ` differ by a word that is not longer than the path between them. -/
lemma exists_vertex_inv_mul [DecidableEq ι] (κ : FreeGroup ι) (i j : ℕ) : ∃ w : FreeGroup ι,
    w.norm ≤ (i - j) + (j - i) ∧ (vertex r κ i)⁻¹ * vertex r κ j = PresentedGroup.mk {r} w := by
  obtain h | h := le_total i j
  · obtain ⟨w, hw, hw'⟩ := exists_norm_le (r := r) κ i (j - i)
    rw [Nat.add_sub_cancel' h] at hw'
    exact ⟨w, by lia, by simp [hw']⟩
  · obtain ⟨w, hw, hw'⟩ := exists_norm_le (r := r) κ j (i - j)
    rw [Nat.add_sub_cancel' h] at hw'
    exact ⟨w⁻¹, by rw [FreeGroup.norm_inv_eq]; lia, by simp [hw']⟩

lemma exists_ends {k u v : PresentedGroup {r}} (hu : u ∈ ends (k * x) c) (hv : v ∈ ends (k * y) a) :
    ∃ u₀ ∈ ends x c, ∃ v₀ ∈ ends y a, u⁻¹ * v = u₀⁻¹ * v₀ := by
  refine ⟨k⁻¹ * u, ?_, k⁻¹ * v, ?_, by simp [mul_assoc]⟩
  · obtain rfl | rfl := hu <;> simp [mul_assoc]
  · obtain rfl | rfl := hv <;> simp [mul_assoc]

variable (hP : HasPeaks P c a x y) (h1 : 1 ∉ P) (ha : a ∉ S) (hc : c ∉ T)
  (hdisj : ∀ u ∈ letterSubgroup r S, ∀ v ∈ letterSubgroup r T, u ≠ PresentedGroup.mk {r} κ * v)
include hP h1 ha hc hdisj

/-- Modulo `h`, a highest translate of `ρ` passes from `⟨S⟩` to `κ⟨T⟩`. -/
lemma exists_crossing (hhS : h ∈ letterSubgroup r S)
    (hhT : (PresentedGroup.mk {r} κ)⁻¹ * h * PresentedGroup.mk {r} κ ∈ letterSubgroup r T)
    (hne : h ≠ 1) (hh : ∀ n : ℤ, n ≠ 0 → ∀ k, k⁻¹ * h ^ n * k ∉ P) :
    c ∈ S ∧ a ∈ T ∧ ∃ k, k * x ∈ letterSubgroup r S ∧
      (PresentedGroup.mk {r} κ)⁻¹ * (k * y) ∈ letterSubgroup r T ∧
      ∃ s ∈ Subgroup.closure (FreeGroup.of '' S), PresentedGroup.mk {r} s = h ∧
        chain (.zpowers h) 1 s (edge _ (k * x) c) ≠ 0 := by
  obtain ⟨s, hs, rfl⟩ := exists_mk hhS
  obtain ⟨t, ht, hst⟩ := exists_mk hhT
  set h := PresentedGroup.mk {r} s
  set g := PresentedGroup.mk {r} κ
  have hZS : ∀ z ∈ Subgroup.zpowers h, z ∈ letterSubgroup r S :=
    fun z hz ↦ (Subgroup.zpowers_le.mpr hhS) hz
  have hZS' : ∀ z ∈ Subgroup.zpowers h, 1⁻¹ * z * 1 ∈ letterSubgroup r S := by simpa using hZS
  have hZT : ∀ z ∈ Subgroup.zpowers h, g⁻¹ * z * g ∈ letterSubgroup r T :=
    fun z ↦ mem_zpowers_conj hhT
  obtain ⟨hclosed, hchain⟩ := chain_closed (Z := .zpowers h) (s := s) (t := t) (κ := κ)
    (by rw [hst]; simp [h, g, mul_assoc])
  have hκ : chain (.zpowers h) h κ = chain (.zpowers h) 1 κ := by
    simpa using chain_smul (v := 1) (Subgroup.mem_zpowers h) κ
  rw [hκ, add_sub_right_comm, add_sub_cancel_right] at hchain
  have hdis {u b} (hs0 : chain (.zpowers h) 1 s (edge _ u b) ≠ 0) :
      chain (.zpowers h) g t (edge _ u b) = 0 := by
    by_contra ht0
    have h2 := (mem_of_chain_ne_zero hs hZS' hs0).2
    have h3 := (mem_of_chain_ne_zero ht hZT ht0).2
    exact hdisj u (by simpa using h2) _ h3 (by simp [g])
  obtain ⟨k, hkx, hky⟩ := hP _ (fun p hp k ↦ notMem_zpowers h1 hh hp k) _ hclosed fun h0 ↦ by
    obtain ⟨⟨u, b⟩, hu⟩ := Finsupp.ne_iff.mp (chain_zpowers_ne_zero rfl hne)
    obtain ⟨u, rfl⟩ := Quotient.exists_rep u
    have := congr($h0 (edge _ u b))
    rw [hchain, sub_apply, hdis hu, sub_zero] at this
    exact hu this
  rw [hchain, sub_apply] at hkx hky
  have hx0 : chain (.zpowers h) g t (edge _ (k * x) c) = 0 := by
    by_contra h0
    exact hc (mem_of_chain_ne_zero ht hZT h0).1
  have hy0 : chain (.zpowers h) 1 s (edge _ (k * y) a) = 0 := by
    by_contra h0
    exact ha (mem_of_chain_ne_zero hs hZS' h0).1
  rw [hx0, sub_zero] at hkx
  rw [hy0, zero_sub, neg_ne_zero] at hky
  exact ⟨(mem_of_chain_ne_zero hs hZS' hkx).1, (mem_of_chain_ne_zero ht hZT hky).1, k,
    by simpa using (mem_of_chain_ne_zero hs hZS' hkx).2, (mem_of_chain_ne_zero ht hZT hky).2,
    s, hs, rfl, hkx⟩

/-- Suppose that `κ` has minimal length in `⟨S⟩κ⟨T⟩` and that `x` and `y` are in `⟨S⟩` and `κ⟨T⟩`.
If `n` avoids finitely many values, a highest translate of `ρ` passes from the path of `hⁿ` in
`⟨S⟩` to `κ⟨T⟩`. -/
lemma exists_zpow [DecidableEq ι]
    (hmin : ∀ w : FreeGroup ι, (∃ u ∈ letterSubgroup r S, ∃ v ∈ letterSubgroup r T,
      PresentedGroup.mk {r} w = u * PresentedGroup.mk {r} κ * v) → κ.norm ≤ w.norm)
    (hcS : c ∈ S) (haT : a ∈ T) (hx : x ∈ letterSubgroup r S)
    (hy : (PresentedGroup.mk {r} κ)⁻¹ * y ∈ letterSubgroup r T)
    (hhS : h ∈ letterSubgroup r S)
    (hhT : (PresentedGroup.mk {r} κ)⁻¹ * h * PresentedGroup.mk {r} κ ∈ letterSubgroup r T)
    (hinj : Function.Injective fun n : ℤ ↦ h ^ n) :
    ∃ n : ℤ, ∀ s ∈ Subgroup.closure (FreeGroup.of '' S), PresentedGroup.mk {r} s = h ^ n →
      ∃ k, k * x ∈ letterSubgroup r S ∧
        (PresentedGroup.mk {r} κ)⁻¹ * (k * y) ∈ letterSubgroup r T ∧
        chain ⊥ 1 s (edge _ (k * x) c) ≠ 0 := by
  set g := PresentedGroup.mk {r} κ with hg
  let p := vertex r κ
  have hp0 : p 0 = 1 := vertex_zero κ
  have hpg : p κ.norm = g := vertex_norm κ
  have hseg {i j} (hij : (i - j) + (j - i) < κ.norm) {u v} (hu : u ∈ letterSubgroup r S)
      (hv : v ∈ letterSubgroup r T) : (p i)⁻¹ * p j ≠ u * g * v := fun h' ↦ by
    obtain ⟨w, hw, hw'⟩ := exists_vertex_inv_mul (r := r) κ i j
    exact absurd (hmin w ⟨u, hu, v, hv, hw'.symm.trans h'⟩) (by lia)
  have hxS {u} (hu : u ∈ ends x c) : u ∈ letterSubgroup r S := by
    obtain rfl | rfl := hu
    exacts [hx, mul_mem hx (Subgroup.subset_closure ⟨c, hcS, rfl⟩)]
  have hyT {v} (hv : v ∈ ends y a) : g⁻¹ * v ∈ letterSubgroup r T := by
    obtain rfl | rfl := hv
    exacts [hy, by simpa [mul_assoc] using mul_mem hy (Subgroup.subset_closure ⟨a, haT, rfl⟩)]
  let F : Set (PresentedGroup {r}) := (fun q : (ℕ × ℕ) × _ × _ ↦
    p q.1.1 * (q.2.1⁻¹ * q.2.2) * (p q.1.2)⁻¹) ''
      ((Set.Iic κ.norm ×ˢ Set.Iic κ.norm) ×ˢ ends x c ×ˢ ends y a)
  have hF : F.Finite := (((Set.finite_Iic _).prod (Set.finite_Iic _)).prod
    ((Set.toFinite _).prod (Set.toFinite _))).image _
  obtain ⟨n, hn⟩ := ((hF.union (hF.inv.union (Set.finite_singleton 1))).preimage
    hinj.injOn).exists_notMem
  simp only [Set.mem_preimage, Set.mem_union, Set.mem_inv, Set.mem_singleton_iff, not_or] at hn
  obtain ⟨hn, hn', hn1⟩ := hn
  refine ⟨n, fun s hs hsz ↦ ?_⟩
  set z := h ^ n
  have hzS : z ∈ letterSubgroup r S := zpow_mem hhS n
  have hzT : g⁻¹ * z * g ∈ letterSubgroup r T := mem_zpowers_conj hhT ⟨n, rfl⟩
  obtain ⟨t, ht, hzt⟩ := exists_mk hzT
  obtain ⟨hclosed, hchain⟩ := chain_closed (Z := ⊥) (s := s) (t := t) (κ := κ)
    (by rw [hzt, hsz]; simp [g, mul_assoc])
  rw [hsz] at hchain
  have hs' {u b} := mem_of_chain_ne_zero (r := r) (Z := ⊥) (v := 1) (u := u) (b := b) hs (by simp)
  have ht' {u b} := mem_of_chain_ne_zero (Z := ⊥) (v := g) (u := u) (b := b) ht (by simp)
  simp only [inv_one, one_mul] at hs'
  have hline {u b} (h0 : chain ⊥ z κ (edge _ u b) - chain ⊥ 1 κ (edge _ u b) ≠ 0) :
      ∃ z', (z' = 1 ∨ z' = z) ∧ ∃ i < κ.norm, z' * p i ∈ ends u b ∧ z' * p (i + 1) ∈ ends u b := by
    by_cases h1 : chain ⊥ 1 κ (edge _ u b) = 0
    · rw [h1, sub_zero] at h0
      exact ⟨z, .inr rfl, exists_vertex h0⟩
    · exact ⟨1, .inl rfl, exists_vertex h1⟩
  have hzS' {z'} (hz' : z' = 1 ∨ z' = z) : z' ∈ letterSubgroup r S := by
    obtain rfl | rfl := hz'
    exacts [one_mem _, hzS]
  have hzT' {z'} (hz' : z' = 1 ∨ z' = z) : g⁻¹ * z' * g ∈ letterSubgroup r T := by
    obtain rfl | rfl := hz'
    exacts [by simp, hzT]
  have happ (e) : chain ⊥ 1 (s * κ * t⁻¹ * κ⁻¹) e =
      chain ⊥ 1 s e - chain ⊥ g t e + (chain ⊥ z κ e - chain ⊥ 1 κ e) := by
    rw [hchain]
    simp only [add_apply, sub_apply]
    ring
  obtain ⟨k, hkx, hky⟩ := hP _ (fun p hp k ↦ notMem_bot h1 hp k) _ hclosed fun h0 ↦ by
    obtain ⟨⟨u, b⟩, hu⟩ := Finsupp.ne_iff.mp (chain_bot_ne_zero (v := 1) (hsz ▸ hn1))
    obtain ⟨u, rfl⟩ := Quotient.exists_rep u
    obtain ⟨hb, huS⟩ := hs' hu
    have h2 : chain ⊥ g t (edge _ u b) = 0 := by
      by_contra h0
      exact hdisj u huS _ (ht' h0).2 (by simp)
    have h3 := happ (edge _ u b)
    rw [h0, h2, sub_zero] at h3
    obtain ⟨z', hz', i, hi, -, hi'⟩ := hline (u := u) (b := b) fun h4 ↦
      hu (by rw [h4, add_zero] at h3; exact h3.symm)
    have h4 : z' * p (i + 1) ∈ letterSubgroup r S := by
      obtain h | h := hi' <;> rw [h]
      exacts [huS, mul_mem huS (Subgroup.subset_closure ⟨b, hb, rfl⟩)]
    exact hseg (i := i + 1) (j := κ.norm) (by lia)
      (inv_mem ((Subgroup.mul_mem_cancel_left _ (hzS' hz')).mp h4)) (one_mem _) (by simp [hpg])
  rw [happ] at hkx hky
  have hx0 : chain ⊥ g t (edge _ (k * x) c) = 0 := by
    by_contra h0
    exact hc (ht' h0).1
  have hy0 : chain ⊥ 1 s (edge _ (k * y) a) = 0 := by
    by_contra h0
    exact ha (hs' h0).1
  rw [hx0, sub_zero] at hkx
  rw [hy0, zero_sub] at hky
  by_cases hkx' : chain ⊥ 1 s (edge _ (k * x) c) = 0
  · rw [hkx', zero_add] at hkx
    obtain ⟨z', hz', i, hi, hiu, hiu'⟩ := hline hkx
    by_cases hky' : chain ⊥ g t (edge _ (k * y) a) = 0
    · rw [hky', neg_zero, zero_add] at hky
      obtain ⟨z'', hz'', j, hj, hjv, hjv'⟩ := hline hky
      obtain ⟨u₀, hu₀, v₀, hv₀, huv⟩ := exists_ends hiu' hjv'
      by_cases hzz : z' = z''
      · subst hzz
        refine (hseg (i := i + 1) (j := j + 1) (by lia) (inv_mem (hxS hu₀)) (hyT hv₀) ?_).elim
        simpa [mul_assoc] using huv
      · have hmem : z'⁻¹ * z'' ∈ F := ⟨((i + 1, j + 1), u₀, v₀), ⟨⟨hi, hj⟩, hu₀, hv₀⟩, by
          simp only [← huv]
          simp [mul_assoc]⟩
        obtain rfl | rfl := hz' <;> obtain rfl | rfl := hz''
        · exact (hzz rfl).elim
        · exact (hn (by simpa using hmem)).elim
        · exact (hn' (by simpa using hmem)).elim
        · exact (hzz rfl).elim
    · obtain ⟨u₀, hu₀, v₀, hv₀, huv⟩ := exists_ends hiu' (.inl rfl)
      refine (hseg (i := i + 1) (j := κ.norm) (by lia) (inv_mem (hxS hu₀)) (mul_mem (hyT hv₀)
        (mul_mem (inv_mem (ht' hky').2) (hzT' hz'))) ?_).elim
      have h5 : (p (i + 1))⁻¹ = u₀⁻¹ * v₀ * (k * y)⁻¹ * z' := by
        rw [← huv]
        simp [mul_assoc]
      rw [h5, hpg]
      simp [mul_assoc]
  · by_cases hky' : chain ⊥ g t (edge _ (k * y) a) = 0
    · rw [hky', neg_zero, zero_add] at hky
      obtain ⟨z', hz', j, hj, hjv, -⟩ := hline hky
      obtain ⟨u₀, hu₀, v₀, hv₀, huv⟩ := exists_ends (.inl rfl) hjv
      refine (hseg (i := 0) (j := j) (by lia) (mul_mem (mul_mem (inv_mem (hzS' hz')) (hs' hkx').2)
        (inv_mem (hxS hu₀))) (hyT hv₀) ?_).elim
      have h5 : p j = z'⁻¹ * (k * x) * (u₀⁻¹ * v₀) := by
        rw [← huv]
        simp [mul_assoc]
      rw [h5, hp0]
      simp [mul_assoc]
    · exact ⟨k, (hs' hkx').2, (ht' hky').2, hkx'⟩

end Gersten.Collins
