module

public import Gersten.External.Flaring.Polygon
public import Gersten.External.Flaring.Side
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.GroupTheory.Perm.Cycle.Concrete
import Mathlib.Tactic.Group
import Mathlib.Tactic.Linarith

/-!
# The faces of a loop

A matching of the crossings of a loop cuts it into closed paths in cosets of the vertex group, the
faces. Each face is a polygon with sides on corridors. So almost every step of a corridor follows a
step of another corridor in the same face.
-/

@[expose] public section

open HNNExtension Finset

namespace Gersten

/-- The cycle of `π` through `x`, as a list. -/
lemma exists_cycle {D : Type*} [Fintype D] [DecidableEq D] (π : Equiv.Perm D) (x : D) :
    ∃ L : List D, L.Nodup ∧ (∀ y, y ∈ L ↔ π.SameCycle x y) ∧ ∀ y ∈ L, L.formPerm y = π y := by
  by_cases hx : π x = x
  · refine ⟨[x], by simp, fun y ↦ ?_, by simp [hx]⟩
    rw [List.mem_singleton]
    refine ⟨fun h ↦ h ▸ .refl _ _, fun h ↦ ?_⟩
    exact ((Equiv.Perm.SameCycle.eq_of_left h hx)).symm
  · refine ⟨π.toList x, π.nodup_toList x, fun y ↦ ?_, fun y hy ↦ ?_⟩
    · rw [Equiv.Perm.mem_toList_iff]
      exact and_iff_left (by simpa using hx)
    · rw [Equiv.Perm.formPerm_toList]
      exact (Equiv.Perm.mem_toList_iff.mp hy).1.cycleOf_apply

variable {H : Type*} [Group H] {A B : Subgroup H} {φ : A ≃* B} {ι : Type*} [DecidableEq ι]
  {e : FreeGroup ι ≃* A} {D : Type} {S : Set H} {s : Equiv.Perm D}
  {γ : D → HNNExtension H A B φ} {σ : D → Option Bool} {μ : D → D} {c : D → FreeGroup ι}
  {d : H → H → ℕ} {δ M κ : ℕ}

variable (e) in
/-- `F` takes points on sides of corridors to nearby points on other sides, in the same coset of the
vertex group. Compare `IsFollow`. -/
structure IsLoopFollow (d : H → H → ℕ) (ρ : ℕ) (γ : D → HNNExtension H A B φ)
    (σ : D → Option Bool) (c : D → FreeGroup ι) (F : D → ℕ → D × ℕ) (Good : D → ℕ → Prop) :
    Prop where
  lt : ∀ x i, Good x i → i < (c x).norm
  fst : ∀ x i, Good x i → (F x (i + 1)).1 = (F x i).1
  le : ∀ x i, Good x i → (F x (i + 1)).2 ≤ (F x i).2 ∧ (F x i).2 ≤ (c (F x i).1).norm
  not_sameEdge : ∀ x i, Good x i → ¬SameEdge e γ σ x (F x i).1
  near : ∀ x i, Good x i → ∀ j, j = i ∨ j = i + 1 → ∃ a, d 1 a ≤ ρ ∧
    side e γ σ c (F x j).1 (F x j).2 = side e γ σ c x j * of a
  disjoint : ∀ x i x' i' q, Good x i → Good x' i' → (F x i).1 = (F x' i').1 →
    (F x (i + 1)).2 ≤ q → q < (F x i).2 → (F x' (i' + 1)).2 ≤ q → q < (F x' i').2 →
      x = x' ∧ i = i'

/-- A step along a face stays in the coset of the vertex group, and jumps by at most one. -/
lemma IsPairing.face_step (hμ : IsPairing e s γ σ μ c) (h : IsLoop S s γ σ)
    (hd : IsEdgeDist φ e d δ M κ) (hS : ∀ h ∈ S, d 1 h ≤ 1) (x : D) :
    ∃ a, d 1 a ≤ 1 ∧ side e γ σ c (s (μ x)) 0 = side e γ σ c x (c x).norm * of a := by
  have h₁ (x) : side e γ σ c x 0 = γ x := by simp [side]
  rw [h₁]
  match hx : σ x with
  | none =>
    obtain ⟨h₂, h₃⟩ := hμ.of_none x hx
    obtain ⟨a, ha, h₄⟩ := h.of_none x hx
    exact ⟨a, hS a ha, by rw [h₂, h₄, h₃, FreeGroup.norm_one, h₁]⟩
  | some ε =>
    refine ⟨1, by rw [(hd.hyp.eq_zero _ _).mpr rfl]; omega, ?_⟩
    rw [map_one, mul_one, (hμ.of_some x ε hx).2, side, pre_norm, sideMap_of_some hx]

/-- The follow map on one face. -/
private lemma exists_isFollow_face [Fintype D] [DecidableEq D] (hμ : IsPairing e s γ σ μ c)
    (h : IsLoop S s γ σ) (hd : IsEdgeDist φ e d δ M κ) (hS : ∀ h ∈ S, d 1 h ≤ 1)
    (hmin : ∀ μ' c', IsPairing e s γ σ μ' c' → ∑ x, (c x).norm ≤ ∑ x, (c' x).norm)
    {ρ C : ℕ} (hρ : 1 ≤ ρ) (hT : TightBound d M κ ρ C) (x₀ : D) {L : List D} (hL : L.Nodup)
    (hπ : ∀ x ∈ L, L.formPerm x = s (μ x))
    (hcos : ∀ x ∈ L, ∃ a, γ x = γ x₀ * of a) :
    ∃ F Good, badSteps L 0 (fun x ↦ (c x).norm) Good ≤
        (3 * (C + (1 + 2 * (2 * (κ * (ρ + M * (2 * C)))))) + 2 + κ * ρ) * L.length ∧
      (∀ x i, Good x i → (F x i).1 ∈ L) ∧
      IsLoopFollow e d (ρ + M * (2 * C)) γ σ c F (fun x i ↦ x ∈ L ∧ Good x i) := by
  have hk (x) : ∃ a : H, x ∈ L → γ x = γ x₀ * of a := by
    by_cases hx : x ∈ L
    · obtain ⟨a, ha⟩ := hcos x hx
      exact ⟨a, fun _ ↦ ha⟩
    · exact ⟨1, fun h ↦ absurd h hx⟩
  choose k hk using hk
  have hside (x) (hx : x ∈ L) (i) : side e γ σ c x i = γ x₀ * of (side' (φ := φ) e k σ c x i) := by
    rw [side, side', hk x hx, map_mul, mul_assoc]
  let N (x x' : D) : Prop := x ∈ L ∧ x' ∈ L ∧ SameEdge e γ σ x x'
  have hN : IsBoundedRel d (ρ + M * (2 * C)) (2 * (κ * (ρ + M * (2 * C)))) (fun x ↦ (c x).norm)
      (side' (φ := φ) e k σ c) N := by
    rintro x x' hne ⟨hx, hx', ε, h₁, h₂, w, hw⟩ i i' j j' hii hi' hjj hj h₃ h₄
    have key (i j) (h : d (side' (φ := φ) e k σ c x i) (side' (φ := φ) e k σ c x' j) ≤
        ρ + M * (2 * C)) : ((pre (c x) i)⁻¹ * w * pre (c x') j).norm ≤ κ * (ρ + M * (2 * C)) := by
      refine (hd.norm_le (!ε) _).trans (Nat.mul_le_mul_left _ ?_)
      rw [← hd.dist_mul (side' (φ := φ) e k σ c x i)]
      convert h using 2
      have h₅ : k x' = k x * edge φ e (!ε) w := by
        apply of_injective φ
        rw [hk x hx, hk x' hx', mul_assoc, mul_right_inj, ← map_mul] at hw
        exact hw
      rw [side', side', h₅, sideMap_of_some h₁, sideMap_of_some h₂, map_mul, map_mul, map_inv]
      group
    exact hμ.sub_le h hmin hne h₁ h₂ hw hii hi' hjj hj (key i j h₃) (key i' j' h₄)
  have hcyc : IsCyc (Corner d ρ (side' (φ := φ) e k σ c) 0 fun x ↦ (c x).norm) L := by
    rw [isCyc_iff hL]
    intro x hx
    have hx' := List.formPerm_apply_mem_of_mem hx
    obtain ⟨a, ha, h₁⟩ := hμ.face_step h hd hS x
    rw [← hπ x hx, hside x hx, hside _ hx', mul_assoc, mul_right_inj, ← map_mul] at h₁
    rw [Corner, Pi.zero_apply, of_injective φ h₁, hd.dist_mul]
    exact ha.trans hρ
  obtain ⟨F, Good, hF, hbad⟩ := hT.exists_isFollow hd.hyp (hd.isSides k) rfl hN hL hcyc
  refine ⟨F, Good, hbad, fun x i hx ↦ (hF.mem' x i hx).1, ⟨fun x i hx ↦ (hF.mem x i hx.2).2.2,
    fun x i hx ↦ (hF.mem' x i hx.2).2.1, fun x i hx ↦ (hF.le x i hx.2).2,
    fun x i hx h' ↦ (hF.mem' x i hx.2).2.2 ⟨hx.1, (hF.mem' x i hx.2).1, h'⟩,
    fun x i hx j hj ↦ ?_, fun x i x' i' q hx hx' ↦ hF.disjoint x i x' i' q hx.2 hx'.2⟩⟩
  have hm := hF.mem' x i hx.2
  have hn := hF.dist_le x i hx.2
  obtain ⟨h₁, h₂⟩ : (F x j).1 ∈ L ∧ d (side' (φ := φ) e k σ c x j)
      (side' (φ := φ) e k σ c (F x j).1 (F x j).2) ≤ ρ + M * (2 * C) := by
    obtain rfl | rfl := hj
    · exact ⟨hm.1, hn.1⟩
    · exact ⟨hm.2.1 ▸ hm.1, hn.2⟩
  refine ⟨(side' (φ := φ) e k σ c x j)⁻¹ * side' (φ := φ) e k σ c (F x j).1 (F x j).2, ?_, ?_⟩
  · rwa [← hd.dist_mul (side' (φ := φ) e k σ c x j), mul_inv_cancel_left]
  · rw [hside x hx.1, hside _ h₁, mul_assoc, ← map_mul, mul_inv_cancel_left]

variable (φ e) in
/-- Almost every step of a corridor follows a step of another corridor in the opposite direction.
The number of exceptions is at most linear in the length of the loop. -/
theorem IsEdgeDist.exists_isLoopFollow (hd : IsEdgeDist φ e d δ M κ) :
    ∃ ρ C : ℕ, ∀ (D : Type) [Fintype D] (S : Set H) (s : Equiv.Perm D)
      (γ : D → HNNExtension H A B φ) (σ : D → Option Bool) (μ : D → D) (c : D → FreeGroup ι),
      IsLoop S s γ σ → (∀ h ∈ S, d 1 h ≤ 1) → IsPairing e s γ σ μ c →
      (∀ μ' c', IsPairing e s γ σ μ' c' → ∑ x, (c x).norm ≤ ∑ x, (c' x).norm) →
      ∃ F Good, IsLoopFollow e d ρ γ σ c F Good ∧
        ∀ [DecidablePred fun p : Σ _ : D, ℕ ↦ ¬Good p.1 p.2],
          #{p ∈ univ.sigma fun x ↦ range (c x).norm | ¬Good p.1 p.2} ≤ C * Fintype.card D := by
  classical
  obtain ⟨ρ, C, hρ, hT⟩ := hd.hyp.exists_tightBound M hd.one_le
  refine ⟨ρ + M * (2 * C), 3 * (C + (1 + 2 * (2 * (κ * (ρ + M * (2 * C)))))) + 2 + κ * ρ,
    fun D _ S s γ σ μ c h hS hμ hmin ↦ ?_⟩
  generalize hE : 3 * (C + (1 + 2 * (2 * (κ * (ρ + M * (2 * C)))))) + 2 + κ * ρ = E
  let π : Equiv.Perm D := (Function.Involutive.toPerm μ hμ.invol).trans s
  have hπ (x) : π x = s (μ x) := rfl
  have hcos {x y} (hxy : π.SameCycle x y) : ∃ a, γ y = γ x * of a := by
    obtain ⟨n, rfl⟩ := hxy.exists_nat_pow_eq
    induction n with
    | zero => exact ⟨1, by simp⟩
    | succ n ih =>
      obtain ⟨a, ha⟩ := ih ⟨n, by simp⟩
      obtain ⟨b, -, hb⟩ := hμ.face_step h hd hS ((π ^ n) x)
      rw [pow_succ', Equiv.Perm.mul_apply, hπ]
      simp only [side, pre_zero, map_one, mul_one] at hb
      exact ⟨_, by rw [hb, ha, mul_assoc, mul_assoc, ← map_mul, ← map_mul]⟩
  let r (x : D) : D := (Quotient.mk (Equiv.Perm.SameCycle.setoid π) x).out
  have hr (x) : π.SameCycle (r x) x := Quotient.mk_out (s := Equiv.Perm.SameCycle.setoid π) x
  have hr' {x y} (hxy : π.SameCycle x y) : r x = r y :=
    congrArg Quotient.out (Quotient.sound (s := Equiv.Perm.SameCycle.setoid π) hxy)
  choose L hL₁ hL₂ hL₃ using exists_cycle π
  have hface (x₀) := exists_isFollow_face hμ h hd hS hmin hρ hT x₀ (hL₁ x₀)
    (hL₃ x₀) fun x hx ↦ hcos ((hL₂ x₀ x).mp hx)
  rw [hE] at hface
  choose F Good hbad hmem hF using hface
  have hrL (x) : x ∈ L (r x) := (hL₂ _ _).mpr (hr x)
  refine ⟨fun x ↦ F (r x) x, fun x ↦ Good (r x) x, ⟨fun x i hx ↦ (hF _).lt x i ⟨hrL x, hx⟩,
    fun x i hx ↦ (hF _).fst x i ⟨hrL x, hx⟩, fun x i hx ↦ (hF _).le x i ⟨hrL x, hx⟩,
    fun x i hx ↦ (hF _).not_sameEdge x i ⟨hrL x, hx⟩, fun x i hx ↦ (hF _).near x i ⟨hrL x, hx⟩,
    fun x i x' i' q hx hx' he ↦ ?_⟩, ?_⟩
  · have h₁ := (hL₂ _ _).mp (hmem _ x i hx)
    have h₂ := (hL₂ _ _).mp (hmem _ x' i' hx')
    have h₃ : r x = r x' := (hr' ((hr x).symm.trans h₁)).trans
      ((congrArg r he).trans (hr' ((hr x').symm.trans h₂)).symm)
    have h₄ := hrL x
    rw [h₃] at hx he h₄ ⊢
    exact (hF _).disjoint x i x' i' q ⟨h₄, hx⟩ ⟨hrL x', hx'⟩ he
  · intro _
    let f (x : D) : ℕ := #{i ∈ Ico 0 (c x).norm | ¬Good (r x) x i}
    calc _ = ∑ x, f x := by
          rw [card_filter, sum_sigma]
          refine sum_congr rfl fun x _ ↦ ?_
          simp only [f, card_filter, range_eq_Ico]
          exact sum_congr rfl fun i _ ↦ by congr
      _ = ∑ y ∈ univ.image r, ∑ x with r x = y, f x :=
          (sum_fiberwise_of_maps_to (fun x _ ↦ mem_image_of_mem r (mem_univ x)) f).symm
      _ ≤ ∑ y ∈ univ.image r, ∑ x with r x = y, E := by
          refine sum_le_sum fun y hy ↦ ?_
          obtain ⟨x', -, rfl⟩ := mem_image.mp hy
          have h₁ : ({x | r x = r x'} : Finset D) = (L (r x')).toFinset := by
            ext x
            rw [mem_filter, List.mem_toFinset, hL₂]
            refine ⟨fun hx ↦ hx.2 ▸ hr x, fun hx ↦ ⟨mem_univ _, ?_⟩⟩
            exact hr' (hx.symm.trans (hr x'))
          rw [h₁, sum_const, List.toFinset_card_of_nodup (hL₁ _), smul_eq_mul, mul_comm]
          refine le_trans (le_of_eq ?_) (hbad (r x'))
          rw [badSteps, List.sum_toFinset _ (hL₁ _)]
          refine congrArg List.sum (List.map_congr_left fun x hx ↦ ?_)
          have h₂ : r x = r x' := hr' (((hL₂ _ _).mp hx).symm.trans (hr x'))
          simp only [f, h₂, Pi.zero_apply]
      _ = ∑ _ : D, E := sum_fiberwise_of_maps_to (fun x _ ↦ mem_image_of_mem r (mem_univ x)) _
      _ = _ := by rw [sum_const, card_univ, smul_eq_mul, mul_comm]

end Gersten
