module

public import Gersten.External.Collins.Line

/-!
# The intersection of `⟨S⟩` with a conjugate of `⟨T⟩`

Let `g ∉ ⟨S⟩⟨T⟩`. We show that `⟨S⟩ ∩ g⟨T⟩g⁻¹` is cyclic. After a change of `g` it is represented by
a word `κ` of minimal length in the double coset.
-/

public section

open scoped Pointwise

namespace Gersten.Collins

variable {ι : Type} {r : FreeGroup ι} {S T : Set ι}

lemma mem_inf_conj {g h : PresentedGroup {r}} :
    h ∈ letterSubgroup r S ⊓ MulAut.conj g • letterSubgroup r T ↔
      h ∈ letterSubgroup r S ∧ g⁻¹ * h * g ∈ letterSubgroup r T := by
  rw [Subgroup.mem_inf, Subgroup.mem_pointwise_smul_iff_inv_smul_mem]
  simp [mul_assoc]

section Component

variable {H : Subgroup (PresentedGroup {r})} {w x y h₀ : PresentedGroup {r}} {c : ι}

/-- If the path to `h₀` passes a cut edge and does not cancel there modulo `h₀`, then a translate of
the second end of this edge is in the component of the first. -/
lemma exists_rel_smul (h₀H : h₀ ∈ H) (hxy : x = w ∧ y = w * .of c ∨ x = w * .of c ∧ y = w)
    (hstab : ∀ h ∈ H, Rel S H w c x (h * x) → h = 1) {s : FreeGroup ι}
    (hs : s ∈ Subgroup.closure (FreeGroup.of '' S)) (hs' : PresentedGroup.mk {r} s = h₀)
    (hne : chain (.zpowers h₀) 1 s (edge _ w c) ≠ 0) : ∃ e ∈ H, Rel S H w c x (e * y) := by
  classical
  by_contra! hn
  have hz {z} (hz : z ∈ Subgroup.zpowers h₀) : z ∈ H :=
    (Subgroup.zpowers_le.mpr h₀H) hz
  let V : Set (PresentedGroup {r}) := {u | ∃ z ∈ Subgroup.zpowers h₀, Rel S H w c x (z * u)}
  have hVz {z} (hz : z ∈ Subgroup.zpowers h₀) (u) : z * u ∈ V ↔ u ∈ V := by
    constructor
    · rintro ⟨z', hz', h⟩
      exact ⟨z' * z, mul_mem hz' hz, by rwa [mul_assoc]⟩
    · rintro ⟨z', hz', h⟩
      exact ⟨z' * z⁻¹, mul_mem hz' (inv_mem hz), by simpa [mul_assoc] using h⟩
  let b (u : PresentedGroup {r}) : ℤ := if u ∈ V then 1 else 0
  obtain ⟨δ, hδ⟩ := exists_lift (Z := .zpowers h₀) b fun z hz u a ↦ by
    simp only [b, mul_assoc, hVz hz]
  have hsum := sum_chain (v := 1) (s := s) b δ hs fun u _ a _ ↦ hδ _ _
  have hb : b (1 * PresentedGroup.mk {r} s) = b 1 := by
    have := hVz (Subgroup.mem_zpowers h₀) 1
    rw [mul_one] at this
    simp only [b, hs', one_mul, this]
  have hx {h} (hh : h ∈ H) : h * x ∈ V ↔ h ∈ Subgroup.zpowers h₀ := by
    constructor
    · rintro ⟨z, hz', h'⟩
      have := hstab _ (mul_mem (hz hz') hh) (by rwa [mul_assoc])
      rw [eq_inv_of_mul_eq_one_right this]
      exact inv_mem hz'
    · exact fun h' ↦ ⟨h⁻¹, inv_mem h', by simpa using Rel.refl x⟩
  have hy {h} (hh : h ∈ H) : h * y ∉ V := fun ⟨z, hz', h'⟩ ↦
    hn _ (mul_mem (hz hz') hh) (by rwa [mul_assoc])
  rw [hb, sub_self, Finsupp.sum, Finset.sum_eq_single (edge _ w c)] at hsum
  · refine (mul_ne_zero hne ?_) (by simpa using hsum)
    have h1 : x ∈ V := by simpa using (hx (one_mem H)).mpr (one_mem _)
    have h2 : y ∉ V := by simpa using hy (one_mem H)
    rw [hδ]
    obtain ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ := hxy <;> simp [b, h1, h2]
  · intro e he hew
    obtain ⟨ha, u, hu, heu⟩ := exists_of_chain_ne_zero hs (Finsupp.mem_support_iff.mp he)
    obtain ⟨e, a⟩ := e
    dsimp only at ha heu
    subst heu
    rw [one_mul] at hew ⊢
    refine smul_eq_zero_of_right _ ((hδ u a).trans ?_)
    by_cases hcut : IsCut H w c u a
    · obtain ⟨rfl, hcut⟩ := hcut
      have hnz : u * w⁻¹ ∉ Subgroup.zpowers h₀ := fun h ↦
        hew (Prod.ext (mk_eq_mk_iff.mpr (by simpa using inv_mem h)) rfl)
      have h1 := mt (hx hcut).mp hnz
      have h2 := hy hcut
      obtain ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ := hxy <;> simp_all [b, mul_assoc]
    · have hrel : Rel S H w c u (u * .of a) := .rel _ _ ⟨a, ha, hcut, rfl⟩
      have : u * .of a ∈ V ↔ u ∈ V :=
        ⟨fun ⟨z, hz', h⟩ ↦ ⟨z, hz', h.trans (hrel.smul (hz hz')).symm⟩,
          fun ⟨z, hz', h⟩ ↦ ⟨z, hz', h.trans (hrel.smul (hz hz'))⟩⟩
      simp [b, this]
  · intro h
    simp [Finsupp.notMem_support_iff.mp h]

/-- The orbit of edges cuts `⟨S⟩` into a line of components, so `H` is cyclic. -/
lemma isCyclic_of_cut (hH : H ≤ letterSubgroup r S) (h₀H : h₀ ∈ H)
    (hstab : ∀ h ∈ H, Rel S H w c 1 h → h = 1) {s : FreeGroup ι}
    (hs : s ∈ Subgroup.closure (FreeGroup.of '' S)) (hs' : PresentedGroup.mk {r} s = h₀)
    (hne : chain (.zpowers h₀) 1 s (edge _ w c) ≠ 0) : IsCyclic H := by
  obtain h | ⟨x, y, hxy, hx⟩ := exists_isEnds (Q := ⊥) hH hstab
  · exact Subgroup.isCyclic_of_le (H' := .zpowers 1) (h.trans bot_le)
  · obtain ⟨k, hk, hk'⟩ := id hxy
    obtain ⟨x₀, y₀, hxy₀, rfl, rfl⟩ : ∃ x₀ y₀, (x₀ = w ∧ y₀ = w * .of c ∨ x₀ = w * .of c ∧ y₀ = w) ∧
        x = k * x₀ ∧ y = k * y₀ := by
      obtain ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ := hk'
      exacts [⟨_, _, .inl ⟨rfl, rfl⟩, rfl, rfl⟩, ⟨_, _, .inr ⟨rfl, rfl⟩, rfl, rfl⟩]
    obtain ⟨e, he, hrel⟩ := exists_rel_smul h₀H hxy₀ (fun h hh hrel ↦ by
      have h1 : k * h * k⁻¹ ∈ H := mul_mem (mul_mem hk hh) (inv_mem hk)
      have h2 := hx.trans (hrel.smul hk)
      have h3 := hstab _ h1 (h2.trans (by simpa [mul_assoc] using (hx.smul h1).symm))
      simpa using h3) hs hs' hne
    refine Subgroup.isCyclic_of_le (H' := .zpowers (k * e * k⁻¹)) ?_
    simpa using le_sup_zpowers hH hstab bot_le hxy hx
      (mul_mem (mul_mem hk he) (inv_mem hk)) (by simpa [mul_assoc] using hrel.smul hk)

end Component

end Gersten.Collins
