module

public import Gersten.External.Quasiconvex.Color
public import Gersten.System.Window
import Mathlib.Algebra.Group.Pointwise.Set.Finite
import Mathlib.Data.Fintype.Pi
import Mathlib.Tactic.Group

/-!
# Two windows of a ladder that agree

The stabilizer of a window of a ladder is not cyclic, and its hull branches near the row of the last
edge. There are boundedly many windows with this property, up to translation, for all lengths of
windows. So an element of the group takes one window of the ladder to another one, together with a
segment of the last row of any prescribed length.
-/

public section

open scoped Pointwise

namespace Gersten

variable {ι G : Type*} [Finite ι] [DecidableEq ι] [Group G]

/-- The edges `e i * F, …, e (i + J) * F`, seen from the vertex `u` of the last one. -/
noncomputable def ladderWindow (f : FreeGroup ι →* G) (e : ℕ → G) (i J : ℕ) (u : FreeGroup ι) :
    ℤ → G ⧸ f.range := by
  classical
  exact fun s ↦ if s ∈ Set.Icc (-J : ℤ) 0 then
    ((e (i + J) * f u)⁻¹ * e (i + J + s).toNat : G) else (1 : G)

variable {f : FreeGroup ι →* G} {t : G} {S : Set G} {C₁ C₂ : ℕ} {n : ℕ → ℕ} {e : ℕ → G}
  {x : ℕ → ℤ → FreeGroup ι} {i J : ℕ} {u : FreeGroup ι}

omit [Finite ι] [DecidableEq ι] in
lemma ladderWindow_apply {s s' : ℕ} (h : s + s' = J) :
    ladderWindow f e i J u (-s') = ((e (i + J) * f u)⁻¹ * e (i + s) : G) := by
  rw [ladderWindow, ite_eq_left (by simp; omega),
    show ((i + J : ℤ) + -(s' : ℤ)).toNat = i + s by omega]

omit [Finite ι] [DecidableEq ι] in
lemma isWindow_ladderWindow (he : ∀ j, ∃ p, ((e (j + 1) : G) : G ⧸ f.range) = (e j * f p * t : G)) :
    IsWindow f t J 0 (ladderWindow f e i J u) := by
  refine ⟨?_, fun s hs ↦ ?_⟩
  · have := ladderWindow_apply (f := f) (e := e) (i := i) (u := u) (s := J) (s' := 0)
      (add_zero J)
    rw [Nat.cast_zero, neg_zero] at this
    rw [this]
    exact QuotientGroup.eq.mpr ⟨u, by simp⟩
  · simp only [Set.mem_Ico] at hs
    obtain ⟨s', rfl⟩ : ∃ s' : ℕ, s = -(s' + 1 : ℕ) := ⟨(-s - 1).toNat, by push_cast; omega⟩
    obtain ⟨r, hr⟩ : ∃ r, r + (s' + 1) = J := ⟨J - (s' + 1), by push_cast at hs; omega⟩
    obtain ⟨p, hp⟩ := he (i + r)
    refine ⟨_, p, ladderWindow_apply hr, ?_⟩
    rw [show (-(s' + 1 : ℕ) + 1 : ℤ) = -(s' : ℤ) by push_cast; ring,
      ladderWindow_apply (s := r + 1) (by omega)]
    rw [QuotientGroup.eq] at hp ⊢
    simpa [mul_assoc, add_assoc] using hp

omit [Finite ι] [DecidableEq ι] in
lemma mem_windowStab_ladderWindow {y : FreeGroup ι} : y ∈ windowStab J 0 (ladderWindow f e i J u) ↔
    ∀ s ≤ J, ((e (i + J) * f (u * y * u⁻¹) * (e (i + J))⁻¹ * e (i + s) : G) : G ⧸ f.range) =
      e (i + s) := by
  have key {s s' : ℕ} (h : s + s' = J) :
      f y • ladderWindow f e i J u (-s') = ladderWindow f e i J u (-s') ↔
        ((e (i + J) * f (u * y * u⁻¹) * (e (i + J))⁻¹ * e (i + s) : G) : G ⧸ f.range) =
          e (i + s) := by
    rw [ladderWindow_apply h, ← smul_left_cancel_iff (e (i + J) * f u)]
    refine Eq.congr ?_ ?_ <;> refine congrArg ((↑) : G → G ⧸ f.range) ?_ <;>
      simp [mul_assoc]
  constructor
  · intro h s hs
    refine (key (s' := J - s) (by omega)).mp (h _ ?_)
    simp
  · rintro h s hs
    simp only [Set.mem_Icc] at hs
    obtain ⟨s', rfl⟩ : ∃ s' : ℕ, s = -(s' : ℤ) := ⟨(-s).toNat, by omega⟩
    exact (key (s := J - s') (by omega)).mpr (h _ (by omega))

omit [Finite ι] [DecidableEq ι] in
private lemma windowStab_ladderWindow :
    windowStab J 0 (ladderWindow f e i J u) =
      MulAut.conj u⁻¹ • windowStab J 0 (ladderWindow f e i J 1) := by
  ext y
  rw [Subgroup.mem_pointwise_smul_iff_inv_smul_mem, mem_windowStab_ladderWindow,
    mem_windowStab_ladderWindow]
  simp [mul_assoc]

omit [Finite ι] in
/-- Points of a row with the same pattern of points below them differ by an element that fixes the
window. -/
private lemma IsLadder.exists_isColored (hL : IsLadder f S C₁ C₂ n e x) (hS : S.Finite) (i J : ℕ) :
    ∃ τ : ℤ → Fin (J + 1) → G,
      IsColored C₂ (x (i + J)) τ (windowStab J 0 (ladderWindow f e i J 1)) := by
  obtain ⟨P, hP, hP'⟩ := hL.exists_finite hS J
  refine ⟨fun k s ↦ (pt f e x (i + s) k)⁻¹ * pt f e x (i + J) k, hL.row _, hL.top _, hL.bot _, ?_,
    fun a b hab ↦ ?_⟩
  · refine (Set.Finite.pi' fun _ ↦ hP).subset ?_
    rintro _ ⟨k, rfl⟩ s
    have := hP' (J - s) (by omega) (i + s) k
    rwa [show i + (s : ℕ) + (J - s) = i + J by omega] at this
  · refine mem_windowStab_ladderWindow.mpr fun s hs ↦ ?_
    have := congrFun hab ⟨s, by omega⟩
    simp only [pt] at this
    rw [QuotientGroup.eq]
    refine ⟨x (i + s) b * (x (i + s) a)⁻¹, ?_⟩
    rw [inv_mul_eq_iff_eq_mul] at this
    have h : e (i + J) * f (x (i + J) a) * (f (x (i + J) b))⁻¹ * (e (i + J))⁻¹ =
        e (i + s) * f (x (i + s) a) * (f (x (i + s) b))⁻¹ * (e (i + s))⁻¹ := by
      rw [this]
      group
    simp only [one_mul, inv_one, mul_one, map_mul, map_inv, ← mul_assoc]
    rw [h]
    group

/-- The windows of a ladder have large stabilizers. -/
lemma IsLadder.not_isCyclic_windowStab (hL : IsLadder f S C₁ C₂ n e x) (hS : S.Finite)
    (hf : Function.Injective f) {d : G → G → ℕ} {δ : ℕ} (hd : IsHypDist d δ)
    (hd' : ∀ g x y, d (g * x) (g * y) = d x y) (hcyc : ∀ c, ∃ κ, IsUndistorted d κ c) (i J : ℕ) :
    ¬IsCyclic (windowStab J 0 (ladderWindow f e i J 1)) := by
  obtain ⟨τ, hτ⟩ := hL.exists_isColored hS i J
  exact hτ.not_isCyclic hf (e (i + J)) hd'
    (fun s ↦ (hL.exists_sublinear hS hd hd' s).imp fun K hK ↦ hK (i + J)) hcyc

omit [Finite ι] in
private lemma IsLadder.exists_far (hL : IsLadder f S C₁ C₂ n e x) (j : ℕ) (a : ℤ) (N : ℕ) :
    ∃ b, N ≤ len (x j a) (x j b) ∧ len (x j a) (x j b) ≤ N + C₂ := by
  obtain ⟨k, hk, h⟩ := hL.top j (N + len (x j 0) (x j a) + 1)
  have hak : a ≤ k := by
    by_contra! hc
    have := (hL.row j).add hk hc.le
    omega
  have := len_triangle (x j 0) (x j a) (x j k)
  obtain ⟨b, -, -, hb⟩ := (hL.row j).exists_le_len hak (r := N) (by omega)
  exact ⟨b, hb⟩

/-- The pigeonhole principle for windows of any length `J`: the bound `N` does not depend on `J`. -/
theorem IsLadder.exists_match {height : G →* Multiplicative ℤ} (hsys : IsSystem f t height)
    (hL : IsLadder f S C₁ C₂ n e x) (hS : S.Finite)
    (he : ∀ j, ∃ p, ((e (j + 1) : G) : G ⧸ f.range) = (e j * f p * t : G))
    {d : G → G → ℕ} {δ : ℕ} (hd : IsHypDist d δ) (hd' : ∀ g x y, d (g * x) (g * y) = d x y)
    (hcyc : ∀ c, ∃ κ, IsUndistorted d κ c) (r : ℕ) :
    ∃ N, ∀ J, ∃ i ≤ N, ∃ i' ≤ N, i ≠ i' ∧ ∃ g : G,
      (∀ s ≤ J, ((g * e (i + s) : G) : G ⧸ f.range) = e (i' + s)) ∧ ∃ a b a' b',
        g * pt f e x (i + J) a = pt f e x (i' + J) a' ∧
          g * pt f e x (i + J) b = pt f e x (i' + J) b' ∧
            r ≤ len (x (i + J) a) (x (i + J) b) := by
  classical
  let B : Finset (FreeGroup ι) := (finite_setOf_len_le 1 (r + 2 * C₂)).toFinset
  have hB {y} : y ∈ B ↔ len 1 y ≤ r + 2 * C₂ := by simp [B]
  refine ⟨2 * reducedRank (FreeGroup ι) * (B.card * B.card), fun J ↦ ?_⟩
  have hbr (i) : ∃ u a, len u (x (i + J) a) ≤ C₂ ∧
      3 ≤ (branches (windowStab J 0 (ladderWindow f e i J u))).ncard := by
    obtain ⟨τ, hτ⟩ := hL.exists_isColored hS i J
    obtain ⟨u, a, h₁, h₂⟩ := hτ.exists_branches
      (hL.not_isCyclic_windowStab hS hsys.injective hd hd' hcyc i J)
    exact ⟨u, a, h₁, by rwa [windowStab_ladderWindow]⟩
  choose u a ha hu using hbr
  choose b hb hb' using fun i ↦ hL.exists_far (i + J) (a i) r
  obtain ⟨T, hT⟩ : ∃ T,
      T = (Finset.range (2 * reducedRank (FreeGroup ι) * (B.card * B.card) + 1)).image
      fun i ↦ ladderWindow f e i J (u i) := ⟨_, rfl⟩
  have hTcard : T.card ≤ 2 * reducedRank (FreeGroup ι) := by
    refine hsys.card_le_of_branches (l := J) (r := 0) T ?_ ?_
    · rw [hT, Finset.forall_mem_image]
      exact fun i _ ↦ ⟨isWindow_ladderWindow he, hu i⟩
    · rw [hT]
      simp only [Finset.forall_mem_image]
      intro i _ i' _ h
      funext s
      by_cases hs : s ∈ Set.Icc (-J : ℤ) 0
      · exact h s (by simpa using hs)
      · simp only [ladderWindow, ite_eq_right hs]
  obtain ⟨i, hi, i', hi', hne, h⟩ := Finset.exists_ne_map_eq_of_card_lt_of_maps_to
    (t := T ×ˢ B ×ˢ B) (f := fun i ↦ (ladderWindow f e i J (u i), (u i)⁻¹ * x (i + J) (a i),
      (u i)⁻¹ * x (i + J) (b i))) (by
        rw [Finset.card_product, Finset.card_product, Finset.card_range]
        exact Nat.lt_succ_of_le (Nat.mul_le_mul_right _ hTcard)) (fun i hi ↦ by
      have h₁ := ha i
      have h₂ := hb' i
      have h₃ := len_triangle (u i) (x (i + J) (a i)) (x (i + J) (b i))
      simp only [Finset.coe_product, Set.mem_prod, Finset.mem_coe, hB]
      refine ⟨hT ▸ Finset.mem_image_of_mem _ hi, ?_, ?_⟩ <;>
        rw [← len_mul_left (u i), mul_one, mul_inv_cancel_left] <;> omega)
  simp only [Finset.mem_range, Prod.mk.injEq] at hi hi' h
  obtain ⟨h₁, h₂, h₃⟩ := h
  refine ⟨i, by omega, i', by omega, hne, e (i' + J) * f (u i') * (e (i + J) * f (u i))⁻¹,
    fun s hs ↦ ?_, a i, b i, a i', b i', ?_, ?_, hb i⟩
  · have := congrFun h₁ (-(J - s : ℕ))
    rw [ladderWindow_apply (s := s) (by omega), ladderWindow_apply (s := s) (by omega)] at this
    have := congrArg (fun c : G ⧸ f.range ↦ (e (i' + J) * f (u i')) • c) this
    refine Eq.trans ?_ (this.trans ?_) <;> refine congrArg ((↑) : G → G ⧸ f.range) ?_ <;>
      simp [mul_assoc]
  · have : f ((u i)⁻¹ * x (i + J) (a i)) = f ((u i')⁻¹ * x (i' + J) (a i')) := by rw [h₂]
    rw [map_mul, map_mul, map_inv, map_inv] at this
    simp [pt, mul_assoc, this]
  · have : f ((u i)⁻¹ * x (i + J) (b i)) = f ((u i')⁻¹ * x (i' + J) (b i')) := by rw [h₃]
    rw [map_mul, map_mul, map_inv, map_inv] at this
    simp [pt, mul_assoc, this]

end Gersten
