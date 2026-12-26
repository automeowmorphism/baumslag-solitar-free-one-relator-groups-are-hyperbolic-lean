module

public import Gersten.External
public import Gersten.External.Brinkmann.Cayley
public import Gersten.External.Brinkmann.Fiber
import TauCeti.GroupTheory.FreeGroup.ResiduallyP
import Mathlib.Tactic.Ring

/-!
# Brinkmann's theorem

An automorphism of a free group of finite rank without periodic conjugacy classes expands words in
one of the two directions. The proof is by induction on the rank. It uses one stratum with a train
track map, whose existence is `TopStratumExists`. The train track comes from the minimality argument
of Bestvina and Handel, *Train tracks and automorphisms of free groups* (1992).
-/

@[expose] public section

namespace Gersten.Brinkmann

/-- Every automorphism without periodic classes has a top stratum. -/
def TopStratumExists : Prop :=
  ∀ k, 1 ≤ k → ∀ α : MulAut (FreeGroup (Fin k)), IsAtoroidal α →
    ∃ (V : Type) (_ : MulAction (FreeGroup (Fin k)) V) (d e : V → V → ℕ) (h : V → V),
      Nonempty V ∧ IsTopStratum α d e h

section

variable {F V W : Type*} [Group F] [MulAction F V] [MulAction F W] {d : V → V → ℕ}
  {d' : W → W → ℕ} {α : MulAut F}

lemma exists_map_smul (hF : IsTreeAction F d) (β : MulAut F) (o : W) :
    ∃ φ : V → W, ∀ (γ : F) x, φ (γ • x) = β γ • φ x := by
  obtain ⟨f, hf⟩ := exists_equivariant hF.free
  exact ⟨fun x ↦ β (f x) • o, fun γ x ↦ by simp only [hf, map_mul, mul_smul]⟩

/-- The displacement functions of two actions are comparable. -/
lemma exists_displacement_le (hd : IsTreeDist d) (hF : IsTreeAction F d) (hd' : IsTreeDist d')
    (hF' : IsTreeAction F d') (o : V) (o' : W) :
    ∃ B, ∀ w : F, d' o' (w • o') ≤ B * d o (w • o) + B := by
  obtain ⟨φ, hφ⟩ := exists_map_smul hF 1 o'
  obtain ⟨K, hK⟩ := exists_lipschitz_map hd hF hd'.self hd'.triangle hF'.dist_smul hφ
  refine ⟨K + 2 * d' o' (φ o), fun w ↦ ?_⟩
  have h1 := hK o (w • o)
  have h2 := dist_smul_le_add hd' hF' w o' (φ o)
  rw [hφ, MulAut.one_apply] at h1
  have := Nat.mul_le_mul_right (d o (w • o)) (Nat.le_add_right K (2 * d' o' (φ o)))
  omega

/-- Expansion does not depend on the tree. -/
lemma Expands.of_displacement (hd : IsTreeDist d) (hF : IsTreeAction F d) (hd' : IsTreeDist d')
    (hF' : IsTreeAction F d') (o : V) (o' : W) (h : Expands α fun w ↦ d o (w • o)) :
    Expands α fun w ↦ d' o' (w • o') := by
  obtain ⟨B₁, hB₁⟩ := exists_displacement_le hd hF hd' hF' o o'
  obtain ⟨B₂, hB₂⟩ := exists_displacement_le hd' hF' hd hF o' o
  obtain ⟨M, hM, D, hD⟩ := h
  set B := B₁ + B₂ + 1 with hB
  have hle₁ (w : F) : d' o' (w • o') ≤ B * d o (w • o) + B := by
    have := Nat.mul_le_mul_right (d o (w • o)) (by omega : B₁ ≤ B)
    have := hB₁ w; omega
  have hle₂ (w : F) : d o (w • o) ≤ B * d' o' (w • o') + B := by
    have := Nat.mul_le_mul_right (d' o' (w • o')) (by omega : B₂ ≤ B)
    have := hB₂ w; omega
  obtain ⟨q, hq1, hq⟩ : ∃ q, 1 ≤ q ∧ 4 * (B * B) ≤ 2 ^ q :=
    ⟨4 * (B * B) + 1, by omega, (Nat.lt_two_pow_self.trans (Nat.pow_lt_pow_right (by omega)
      (Nat.lt_succ_self _))).le⟩
  refine expands_of_two_mul_le (M := M * q) (D := B * D + 2 * B + 1) (Nat.mul_pos hM hq1)
    fun w hw ↦ ?_
  have h1 : D ≤ d o (w • o) := by
    by_contra! h1
    have := hle₁ w
    have := Nat.mul_le_mul_left B h1.le
    omega
  -- The estimate for one of the two directions.
  have key (u : F) (hu : 2 ^ q * d o (w • o) ≤ d o (u • o)) :
      2 * d' o' (w • o') ≤ d' o' (u • o') := by
    have h2 := hle₂ u
    have h3 := Nat.mul_le_mul_left (4 * B) (hle₁ w)
    have h4 := Nat.mul_le_mul_right (d o (w • o)) hq
    refine Nat.le_of_mul_le_mul_left (c := B) ?_ (by omega)
    have h5 : 4 * B * (B * d o (w • o) + B) = 4 * (B * B) * d o (w • o) + 4 * (B * B) := by ring
    have h6 : 4 * B * d' o' (w • o') = 2 * (B * (2 * d' o' (w • o'))) := by ring
    have h7 : B * (4 * B + 1) ≤ B * (2 * d' o' (w • o')) := Nat.mul_le_mul_left B (by omega)
    have h8 : B * (4 * B + 1) = 4 * (B * B) + B := by ring
    omega
  exact (le_max_iff.mp (hD q w h1)).elim (fun h ↦ le_max_of_le_left (key _ h))
    fun h ↦ le_max_of_le_right (key _ h)

end

/-- Every automorphism of `G` without periodic classes expands. -/
def IsExpanding (G : Type) [Group G] : Prop :=
  ∀ α : MulAut G, IsAtoroidal α → ∀ (V : Type) [MulAction G V] (d : V → V → ℕ), IsTreeDist d →
    IsTreeAction G d → ∀ o : V, Expands α fun w ↦ d o (w • o)

lemma IsExpanding.of_mulEquiv {G G' : Type} [Group G] [Group G'] (f : G ≃* G')
    (h : IsExpanding G') : IsExpanding G := by
  intro α hα V _ d hd hF o
  let β : MulAut G' := (f.symm.trans α).trans f
  have hβ (n : ℕ) (w : G') : (β ^ n) w = f ((α ^ n) (f.symm w)) := by
    induction n with
    | zero => simp
    | succ n ih => rw [pow_succ', MulAut.mul_apply, ih, pow_succ', MulAut.mul_apply]; simp [β]
  have hβ' (n : ℕ) (w : G') : (β ^ n)⁻¹ w = f ((α ^ n)⁻¹ (f.symm w)) := by
    rw [← (β ^ n).injective.eq_iff, MulAut.apply_inv_self, hβ, f.symm_apply_apply,
      MulAut.apply_inv_self, f.apply_symm_apply]
  have hβα : IsAtoroidal β := fun n hn w hw u h1 ↦ by
    refine hα n hn (f.symm w) (by simpa using hw) (f.symm u) (f.injective ?_)
    rw [← hβ, h1]; simp
  let act : MulAction G' V := MulAction.compHom V f.symm.toMonoidHom
  have hsmul (γ : G') (x : V) : γ • x = f.symm γ • x := rfl
  have hF' : IsTreeAction G' d := by
    refine ⟨fun γ x y ↦ hF.dist_smul _ x y, fun γ x hx ↦ ?_, hF.finite_ball, ?_⟩
    · simpa using hF.free _ x hx
    · obtain ⟨S, hS, hS'⟩ := hF.exists_finite
      refine ⟨S, hS, fun x ↦ ?_⟩
      obtain ⟨γ, hγ⟩ := hS' x
      exact ⟨f γ, by rwa [hsmul, f.symm_apply_apply]⟩
  obtain ⟨M, hM, D, hD⟩ := h β hβα V d hd hF' o
  refine ⟨M, hM, D, fun q w hw ↦ ?_⟩
  have h1 := hD q (f w) (by simpa only [hsmul, f.symm_apply_apply] using hw)
  simpa only [hsmul, hβ, hβ', f.symm_apply_apply] using h1

theorem isExpanding_freeGroup (hTop : TopStratumExists) (k : ℕ) :
    IsExpanding (FreeGroup (Fin k)) := by
  induction k using Nat.strong_induction_on with
  | _ k ih =>
  intro α hα V _ d hd hF o
  rcases Nat.eq_zero_or_pos k with rfl | hk
  · exact ⟨1, le_rfl, 1, fun q w hw ↦ by
      have : w = 1 := Subsingleton.elim _ _
      simp only [this, one_smul, hd.self] at hw
      omega⟩
  obtain ⟨V', _, d', e, h, ⟨o'⟩, hT⟩ := hTop k hk α hα
  obtain ⟨h', hh'⟩ := exists_map_smul (W := V') hT.action α⁻¹ o'
  have hfib := hT.exists_fiberGrows hα hh' fun v β hβ ↦ by
    -- The stabilizer of a fiber has smaller rank.
    obtain ⟨r, hr⟩ := exists_retraction hT.count hT.dist hT.action v
    obtain ⟨j, hj, ⟨f⟩⟩ := exists_mulEquiv_of_retraction r hr fun htop ↦ by
      obtain ⟨γ, hγ⟩ := hT.moves v
      exact hγ (mem_fiberStab.mp (htop ▸ Subgroup.mem_top γ))
    exact (ih j hj).of_mulEquiv f β hβ _ _ (isTreeDist_fiber hT.count hT.dist v)
      (isTreeAction_fiber hT.count hT.dist hT.action v) ⟨v, hT.count.self hT.dist v⟩
  obtain ⟨M, hM, D, hD⟩ := hT.exists_growth hα hh' hfib o' 2
  exact (expands_of_two_mul_le (ℓ := fun w ↦ d' o' (w • o')) hM hD).of_displacement hT.dist
    hT.action hd hF o' o

/-- Brinkmann's theorem, given a top stratum. -/
theorem brinkmannExpansion_of_topStratum (hTop : TopStratumExists) : BrinkmannExpansion := by
  intro k α hα
  have h1 := isExpanding_freeGroup hTop k α hα _ _ isTreeDist_wordDist isTreeAction_wordDist 1
  have h2 (w : FreeGroup (Fin k)) : wordDist 1 (w • (1 : FreeGroup (Fin k))) = w.norm := by
    simp [wordDist]
  simp only [h2] at h1
  obtain ⟨m, hm, h3⟩ := h1.exists_two_mul_le hα (fun n ↦ by
    simpa [wordDist] using isTreeAction_wordDist.finite_ball (1 : FreeGroup (Fin k)) n) (by simp)
  exact ⟨m, hm, 2, by norm_num, fun w ↦ by exact_mod_cast h3 w⟩

end Gersten.Brinkmann
