module

public import Gersten.External
import Gersten.External.Slim
import Gersten.Hyperbolic
import PaperLib.GroupTheory.Equations.GeodesicLanguage

/-!
# Dehn presentations define hyperbolic groups

Dehn's algorithm bounds the integral of a cochain over a closed path in the Cayley graph by a
constant times the length of the path. By `isRipsHyperbolic_of_walkIntegral_le` this is enough.
-/

public section

open FreeGroup (Red invRev mk_toWord inv_mk mul_mk one_eq_mk norm_mk_le norm_inv_eq invRev_length)

namespace Gersten

variable {ι : Type*} {G : Type*} [Group G]

/-- The integral of `2ρ df` along the path in `G` that starts at `g` and reads the word `l`. -/
private def wordIntegral (φ : FreeGroup ι →* G) (f ρ : G → ℤ) (g : G) : List (ι × Bool) → ℤ
  | [] => 0
  | a :: l => (ρ g + ρ (g * φ (.mk [a]))) * (f (g * φ (.mk [a])) - f g) +
      wordIntegral φ f ρ (g * φ (.mk [a])) l

variable {φ : FreeGroup ι →* G} {f ρ : G → ℤ}

private lemma wordIntegral_append (g : G) (l₁ l₂ : List (ι × Bool)) :
    wordIntegral φ f ρ g (l₁ ++ l₂) =
      wordIntegral φ f ρ g l₁ + wordIntegral φ f ρ (g * φ (.mk l₁)) l₂ := by
  induction l₁ generalizing g with
  | nil => simp [wordIntegral, ← one_eq_mk]
  | cons a l ih =>
    have : (FreeGroup.mk (a :: l) : FreeGroup ι) = .mk [a] * .mk l := by simp
    rw [List.cons_append, wordIntegral, ih, wordIntegral, this, map_mul]
    simp only [mul_assoc, add_assoc]

private lemma wordIntegral_step {l₁ l₂ : List (ι × Bool)} (h : Red.Step l₁ l₂) (g : G) :
    wordIntegral φ f ρ g l₁ = wordIntegral φ f ρ g l₂ := by
  obtain @⟨u, v, x, b⟩ := h
  have : (FreeGroup.mk [(x, !b)] : FreeGroup ι) = (.mk [(x, b)])⁻¹ := by simp [inv_mk, invRev]
  simp only [wordIntegral_append, wordIntegral, this, map_inv, mul_inv_cancel_right]
  ring

private lemma wordIntegral_congr {l₁ l₂ : List (ι × Bool)}
    (h : (FreeGroup.mk l₁ : FreeGroup ι) = .mk l₂) (g : G) :
    wordIntegral φ f ρ g l₁ = wordIntegral φ f ρ g l₂ := by
  have key {l l'} (h : Red l l') : wordIntegral φ f ρ g l = wordIntegral φ f ρ g l' := by
    induction h with
    | refl => rfl
    | tail _ h ih => rw [ih, wordIntegral_step h]
  obtain ⟨l, h₁, h₂⟩ := Red.exact.mp h
  rw [key h₁, key h₂]

/-- The integral over a short closed path is bounded. -/
private lemma abs_wordIntegral_le (hf : ∀ g a, |f (g * φ (.mk [a])) - f g| ≤ 1)
    (hρ : ∀ g a, |ρ (g * φ (.mk [a])) - ρ g| ≤ 1) (l : List (ι × Bool)) (g : G) :
    |f (g * φ (.mk l)) - f g| ≤ l.length ∧
      |wordIntegral φ f ρ g l - 2 * ρ g * (f (g * φ (.mk l)) - f g)| ≤ l.length ^ 2 := by
  induction l generalizing g with
  | nil => simp [wordIntegral, ← one_eq_mk]
  | cons a l ih =>
    have e : (FreeGroup.mk (a :: l) : FreeGroup ι) = .mk [a] * .mk l := by simp
    obtain ⟨ih₁, ih₂⟩ := ih (g * φ (.mk [a]))
    have h₁ := hf g a
    have h₂ := hρ g a
    rw [e, map_mul, ← mul_assoc, wordIntegral, List.length_cons]
    push_cast
    generalize f (g * φ (.mk [a]) * φ (.mk l)) = z at *
    generalize f (g * φ (.mk [a])) = y at *
    generalize ρ (g * φ (.mk [a])) = s at *
    generalize wordIntegral φ f ρ (g * φ (.mk [a])) l = I at *
    constructor
    · calc |z - f g| = |(z - y) + (y - f g)| := by ring_nf
        _ ≤ _ := (abs_add_le _ _).trans (add_le_add ih₁ h₁)
    · have h₃ : |(s - ρ g) * (y - f g)| ≤ 1 := by
        rw [abs_mul, ← one_mul (1 : ℤ)]
        exact mul_le_mul h₂ h₁ (abs_nonneg _) zero_le_one
      have h₄ : |2 * (s - ρ g) * (z - y)| ≤ 2 * l.length := by
        rw [abs_mul, abs_mul]
        have := mul_le_mul h₂ ih₁ (abs_nonneg _) zero_le_one
        norm_num
        linarith
      calc _ = |(I - 2 * s * (z - y)) + ((s - ρ g) * (y - f g) + 2 * (s - ρ g) * (z - y))| := by
            ring_nf
        _ ≤ l.length ^ 2 + (1 + 2 * l.length) :=
          (abs_add_le _ _).trans (add_le_add ih₂ ((abs_add_le _ _).trans (add_le_add h₃ h₄)))
        _ = _ := by ring

/-- Dehn's algorithm: each step shortens the word and changes the integral by a bounded amount. -/
private lemma abs_wordIntegral_toWord_le [DecidableEq ι] {R : Set (FreeGroup ι)} {M : ℕ}
    (hM : ∀ r ∈ R, r.norm ≤ M) (hR : ∀ v ∈ Subgroup.normalClosure R, v ≠ 1 →
      ∃ r ∈ R, ∃ s, s <:+: v.toWord ∧ IsPieceOf s r ∧ r.norm < 2 * s.length)
    {f ρ : PresentedGroup R → ℤ}
    (hf : ∀ g a, |f (g * PresentedGroup.mk R (.mk [a])) - f g| ≤ 1)
    (hρ : ∀ g a, |ρ (g * PresentedGroup.mk R (.mk [a])) - ρ g| ≤ 1) (g : PresentedGroup R)
    (v : FreeGroup ι) (hv : v ∈ Subgroup.normalClosure R) :
    |wordIntegral (PresentedGroup.mk R) f ρ g v.toWord| ≤ (M ^ 2 : ℕ) * v.norm := by
  induction h : v.norm using Nat.strong_induction_on generalizing v with | _ n ih => ?_
  obtain rfl | hv1 := eq_or_ne v 1
  · simp only [FreeGroup.toWord_one, wordIntegral, abs_zero]
    positivity
  obtain ⟨r, hr, s, ⟨x, y, hxy⟩, ⟨_, hc, t, rfl⟩, hs⟩ := hR v hv hv1
  -- the cyclic conjugate `s ++ t` of the relator is trivial in the group
  have hlen : (s ++ t).length = r.norm := by
    rcases hc with hc | hc
    · exact hc.perm.length_eq
    · rw [hc.perm.length_eq]; exact norm_inv_eq
  have hone : PresentedGroup.mk R (.mk (s ++ t)) = 1 := by
    have key {l l' : List (ι × Bool)} (h : l ~r l') (h' : PresentedGroup.mk R (.mk l') = 1) :
        PresentedGroup.mk R (.mk l) = 1 := by
      obtain ⟨k, rfl⟩ := h.symm
      rw [List.rotate_eq_drop_append_take_mod, ← mul_mk, map_mul, mul_eq_one_comm,
        ← map_mul, mul_mk, List.take_append_drop, h']
    have hr1 := PresentedGroup.one_of_mem hr
    rcases hc with hc | hc
    · exact key hc (by rwa [mk_toWord])
    · exact key hc (by rw [mk_toWord, map_inv, hr1, inv_one])
  set v' : FreeGroup ι := .mk (x ++ (invRev t ++ y))
  have e₁ : (FreeGroup.mk (x ++ (s ++ t) ++ (invRev t ++ y)) : FreeGroup ι) = v := by
    rw [← v.mk_toWord, ← hxy]
    simp only [← mul_mk, ← inv_mk]
    group
  have e₂ : v' = .mk x * (.mk (s ++ t))⁻¹ * (.mk x)⁻¹ * v := by
    rw [← e₁]
    simp only [v', ← mul_mk, ← inv_mk]
    group
  have hv' : v' ∈ Subgroup.normalClosure R := by
    rw [← PresentedGroup.mk_eq_one_iff] at hv ⊢
    simp only [e₂, map_mul, map_inv, hv, hone, inv_one, mul_one, mul_inv_cancel]
  have hn : v'.norm < v.norm := by
    refine norm_mk_le.trans_lt ?_
    have : v.norm = v.toWord.length := rfl
    rw [this, ← hxy]
    simp only [List.length_append, invRev_length] at hlen ⊢
    omega
  have hw : wordIntegral (PresentedGroup.mk R) f ρ g v.toWord =
      wordIntegral (PresentedGroup.mk R) f ρ (g * PresentedGroup.mk R (.mk x)) (s ++ t) +
        wordIntegral (PresentedGroup.mk R) f ρ g v'.toWord := by
    have hx : PresentedGroup.mk R (.mk (x ++ (s ++ t))) = PresentedGroup.mk R (.mk x) := by
      rw [← mul_mk, map_mul, hone, mul_one]
    rw [wordIntegral_congr (l₁ := v.toWord) (mk_toWord.trans e₁.symm) g,
      wordIntegral_congr (l₁ := v'.toWord) mk_toWord g]
    simp only [wordIntegral_append g, hx]
    ring
  have b₁ := (abs_wordIntegral_le hf hρ (s ++ t) (g * PresentedGroup.mk R (.mk x))).2
  rw [hone, mul_one, sub_self, mul_zero, sub_zero, hlen] at b₁
  have b₂ := ih _ (h ▸ hn) v' hv' rfl
  have b₃ : (r.norm : ℤ) ^ 2 ≤ (M ^ 2 : ℕ) := by exact_mod_cast Nat.pow_le_pow_left (hM r hr) 2
  have b₄ : ((M ^ 2 : ℕ) : ℤ) * (v'.norm + 1) ≤ (M ^ 2 : ℕ) * v.norm :=
    mul_le_mul_of_nonneg_left (by exact_mod_cast hn) (by positivity)
  rw [hw, ← h]
  refine (abs_add_le _ _).trans ?_
  linarith

/-- A finite Dehn presentation defines a hyperbolic group. -/
theorem dehnPresentationHyperbolic : DehnPresentationHyperbolic := by
  intro ι _ _ R hRfin hR
  obtain ⟨M, hM⟩ : ∃ M, ∀ r ∈ R, r.norm ≤ M := by
    obtain ⟨M, hM⟩ := (hRfin.image FreeGroup.norm).bddAbove
    exact ⟨M, fun r hr ↦ hM ⟨r, hr, rfl⟩⟩
  let S : Set (PresentedGroup R) := Group.symmUnit (Set.range PresentedGroup.of)
  have hS : Group.IsFiniteSymmGenSet S :=
    Group.isFiniteSymmGenSet_symmUnit (Set.finite_range _) (PresentedGroup.closure_range_of R)
  have hS' (g : PresentedGroup R) : g ∈ S ↔ g = 1 ∨ ∃ a, g = PresentedGroup.mk R (.mk [a]) := by
    have h (i : ι) : (PresentedGroup.of i : PresentedGroup R)⁻¹ =
        PresentedGroup.mk R (.mk [(i, false)]) := rfl
    simp only [S, Group.symmUnit_def, Set.mem_singleton_iff, Set.mem_union, Set.mem_range,
      Set.mem_inv]
    rw [or_comm]
    refine or_congr_right ⟨?_, ?_⟩
    · rintro (⟨i, rfl⟩ | ⟨i, hi⟩)
      · exact ⟨(i, true), rfl⟩
      · exact ⟨(i, false), by rw [← h, hi, inv_inv]⟩
    · rintro ⟨⟨i, _ | _⟩, rfl⟩
      · exact .inr ⟨i, by rw [← h, inv_inv]⟩
      · exact .inl ⟨i, rfl⟩
  have hadj {g h : PresentedGroup R} (e : (SimpleGraph.mulCayley S).Adj g h) :
      ∃ a, h = g * PresentedGroup.mk R (.mk [a]) := by
    obtain ⟨hne, h'⟩ := (SimpleGraph.mulCayley_adj S g h).mp e
    have h' : g⁻¹ * h ∈ S := h'.elim id fun h' ↦ by
      rwa [← hS.2.2.1, Set.mem_inv, mul_inv_rev, inv_inv]
    rcases (hS' _).mp h' with h' | ⟨a, h'⟩
    · exact absurd (inv_mul_eq_one.mp h') hne
    · exact ⟨a, by rw [← h', mul_inv_cancel_left]⟩
  have hwalk {f ρ : PresentedGroup R → ℤ} {g h} (c : (SimpleGraph.mulCayley S).Walk g h) :
      ∃ l : List (ι × Bool), l.length = c.length ∧ h = g * PresentedGroup.mk R (.mk l) ∧
        walkIntegral f ρ c = wordIntegral (PresentedGroup.mk R) f ρ g l := by
    induction c with
    | nil => exact ⟨[], by simp [walkIntegral, wordIntegral, ← one_eq_mk]⟩
    | cons e c ih =>
      obtain ⟨l, h₁, h₂, h₃⟩ := ih
      obtain ⟨a, rfl⟩ := hadj e
      refine ⟨a :: l, by simp [h₁], ?_, ?_⟩
      · rw [h₂, mul_assoc, ← map_mul, mul_mk, List.singleton_append]
      · rw [wordIntegral, ← h₃]
        simp [walkIntegral]
  have hslim : (SimpleGraph.mulCayley S).IsRipsHyperbolic := by
    refine isRipsHyperbolic_of_walkIntegral_le hS.connected_mulCayley (C := M ^ 2)
      fun f ρ hf hρ g c ↦ ?_
    have hlip {f : PresentedGroup R → ℤ}
        (hf : ∀ u v, (SimpleGraph.mulCayley S).Adj u v → |f u - f v| ≤ 1) (g a) :
        |f (g * PresentedGroup.mk R (.mk [a])) - f g| ≤ 1 := by
      obtain h | h := eq_or_ne (g * PresentedGroup.mk R (.mk [a])) g
      · simp [h]
      · refine hf _ _ ((SimpleGraph.mulCayley_adj S _ _).mpr ⟨h, .inr ?_⟩)
        exact (hS' _).mpr (.inr ⟨a, by group⟩)
    obtain ⟨l, h₁, h₂, h₃⟩ := hwalk (f := f) (ρ := ρ) c
    have hl : (FreeGroup.mk l : FreeGroup ι) ∈ Subgroup.normalClosure R :=
      PresentedGroup.mk_eq_one_iff.mp (left_eq_mul.mp h₂)
    have := (le_abs_self _).trans (abs_wordIntegral_toWord_le hM hR (hlip hf) (hlip hρ) g _ hl)
    rw [h₃, wordIntegral_congr (l₂ := (FreeGroup.mk l).toWord) mk_toWord.symm, ← h₁]
    exact this.trans (mul_le_mul_of_nonneg_left (by exact_mod_cast norm_mk_le) (by positivity))
  rw [isHyperbolic_iff]
  refine ⟨Group.fg_iff.mpr ⟨S, hS.2.2.2, hS.1⟩, S, hS, ?_⟩
  have := hS.connected_mulCayley.isRipsHyperbolic_iff_isGromovHyperbolic.mp hslim
  convert this using 2
  exact MetricSpace.ext (Dist.ext (funext₂ fun g h ↦
    congrArg Nat.cast (hS.dist_mulCayley_eq_cayleyWordDist g h).symm))

end Gersten
