module

public import Gersten.External.Flaring.Leaf
public import Gersten.External.Flaring.Matching
import Mathlib.Tactic.Group
import Mathlib.Tactic.Linarith

/-!
# The sides of a corridor

Two matched crossings of a loop bound a corridor. Its sides are paths in cosets of the vertex group.
For a matching of minimal length, two corridors along the same edge of the tree are not parallel in
opposite directions for a long time.
-/

@[expose] public section

open HNNExtension Finset

namespace Gersten

section Prefix

variable {ι : Type*} [DecidableEq ι]

/-- The first `i` letters of `w`. -/
def pre (w : FreeGroup ι) (i : ℕ) : FreeGroup ι := .mk (w.toWord.take i)

@[simp] lemma pre_zero (w : FreeGroup ι) : pre w 0 = 1 := by simp [pre, FreeGroup.one_eq_mk]

@[simp] lemma pre_norm (w : FreeGroup ι) : pre w w.norm = w := by
  simp [pre, FreeGroup.norm, FreeGroup.mk_toWord]

lemma norm_pre_inv_mul_pre (w : FreeGroup ι) {i j : ℕ} (hij : i ≤ j) (hj : j ≤ w.norm) :
    ((pre w i)⁻¹ * pre w j).norm = j - i := by
  have h : pre w j = pre w i * .mk ((w.toWord.take j).drop i) := by
    rw [pre, pre, FreeGroup.mul_mk]
    congr 1
    conv_lhs => rw [← List.take_append_drop i (w.toWord.take j), List.take_take, min_eq_left hij]
  have h' : FreeGroup.IsReduced ((w.toWord.take j).drop i) :=
    (FreeGroup.isReduced_toWord (x := w)).infix
      ((List.drop_suffix _ _).isInfix.trans (List.take_prefix _ _).isInfix)
  rw [h, inv_mul_cancel_left, FreeGroup.norm, FreeGroup.toWord_mk, h'.reduce_eq, List.length_drop,
    List.length_take]
  have : w.toWord.length = w.norm := rfl
  omega

lemma pre_inv (w : FreeGroup ι) (i : ℕ) :
    pre w⁻¹ (w.norm - i) = w⁻¹ * pre w i := by
  have h : w = pre w i * .mk (w.toWord.drop i) := by
    rw [pre, FreeGroup.mul_mk, List.take_append_drop, FreeGroup.mk_toWord]
  have h' : w⁻¹ * pre w i = (.mk (w.toWord.drop i))⁻¹ := by
    nth_rw 1 [h]
    group
  have h₁ : w⁻¹.toWord =
      FreeGroup.invRev (w.toWord.drop i) ++ FreeGroup.invRev (w.toWord.take i) := by
    rw [FreeGroup.toWord_inv, ← FreeGroup.invRev_append, List.take_append_drop]
  rw [h', FreeGroup.inv_mk, pre, h₁, List.take_left']
  rw [FreeGroup.invRev_length, List.length_drop]
  rfl

end Prefix

variable {H : Type*} [Group H] {A B : Subgroup H} {φ : A ≃* B} {ι : Type*} [DecidableEq ι]
  {e : FreeGroup ι ≃* A} {D : Type} {S : Set H} {s : Equiv.Perm D}
  {γ : D → HNNExtension H A B φ} {σ : D → Option Bool} {μ : D → D} {c : D → FreeGroup ι}
  {d : H → H → ℕ} {δ M κ : ℕ}

variable (φ e) in
/-- `d` is a hyperbolic word distance on the vertex group in which the edge groups are undistorted,
with constant `κ`, and the images of letters have size at most `M`. -/
structure IsEdgeDist (d : H → H → ℕ) (δ M κ : ℕ) : Prop where
  hyp : IsHypDist d δ
  mul_left : ∀ g x y, d (g * x) (g * y) = d x y
  finite : ∀ r, {x | d 1 x ≤ r}.Finite
  one_le : 1 ≤ κ
  letter_le : ∀ ε a, d 1 (edge φ e ε (.mk [a])) ≤ M
  norm_le : ∀ ε w, w.norm ≤ κ * d 1 (edge φ e ε w)

variable (φ e) in
/-- The embedding of the edge group for the side of the corridor that starts at `d`. -/
def sideMap (σ : D → Option Bool) (x : D) : FreeGroup ι →* H := edge φ e (!(σ x).getD false)

omit [DecidableEq ι] in
lemma sideMap_of_some {x : D} {ε : Bool} (h : σ x = some ε) : sideMap φ e σ x = edge φ e (!ε) := by
  simp [sideMap, h]

variable (e) in
/-- The points of the side of the corridor that starts at `γ x`. -/
def side (γ : D → HNNExtension H A B φ) (σ : D → Option Bool) (c : D → FreeGroup ι) (x : D)
    (i : ℕ) : HNNExtension H A B φ := γ x * of (sideMap φ e σ x (pre (c x) i))

/-- The two sides of a corridor differ by the stable letter. -/
lemma IsPairing.side_mu (hμ : IsPairing e s γ σ μ c) (h : IsLoop S s γ σ) {x : D} {ε : Bool}
    (hx : σ x = some ε) (i : ℕ) :
    side e γ σ c (μ x) ((c x).norm - i) = side e γ σ c x i * stableLetter φ ε := by
  obtain ⟨h₁, h₂⟩ := hμ.of_some x ε hx
  have h₃ := h.of_some (μ x) _ h₁
  rw [stableLetter_not, eq_mul_inv_iff_mul_eq] at h₃
  rw [side, side, sideMap_of_some h₁, sideMap_of_some hx, hμ.apply_mu h, pre_inv, ← h₃, h₂,
    Bool.not_not, mul_assoc, mul_assoc, mul_assoc, ← mul_assoc (of _), edge_mul_stableLetter,
    edge_mul_stableLetter, mul_assoc, ← map_mul, ← map_mul, mul_inv_cancel_left]

variable (e) in
/-- The side in coordinates of the vertex group, if `γ x = g * of (k x)`. -/
def side' (k : D → H) (σ : D → Option Bool) (c : D → FreeGroup ι) (x : D) (i : ℕ) : H :=
  k x * sideMap φ e σ x (pre (c x) i)

lemma IsEdgeDist.dist_mul (hd : IsEdgeDist φ e d δ M κ) (g x : H) : d g (g * x) = d 1 x := by
  rw [← hd.mul_left g 1 x, mul_one]

lemma IsEdgeDist.isSides (hd : IsEdgeDist φ e d δ M κ) (k : D → H) :
    IsSides d M κ (fun x ↦ (c x).norm) (side' (φ := φ) e k σ c) := by
  have h (x i j) : d (side' (φ := φ) e k σ c x i) (side' (φ := φ) e k σ c x j) =
      d 1 (sideMap φ e σ x ((pre (c x) i)⁻¹ * pre (c x) j)) := by
    rw [← hd.dist_mul (side' (φ := φ) e k σ c x i), side', side', map_mul, map_inv]
    congr 1
    group
  refine ⟨fun x i hi ↦ ?_, fun x i j hij hj ↦ ?_⟩
  · rw [h]
    obtain ⟨a, ha⟩ : ∃ a, (pre (c x) i)⁻¹ * pre (c x) (i + 1) = .mk [a] := by
      have h₁ := norm_pre_inv_mul_pre (c x) (Nat.le_succ i) hi
      rw [Nat.succ_eq_add_one, Nat.add_sub_cancel_left] at h₁
      obtain ⟨a, ha⟩ := List.length_eq_one_iff.mp h₁
      exact ⟨a, by rw [← ha, FreeGroup.mk_toWord]⟩
    rw [ha]
    exact hd.letter_le _ a
  · rw [h]
    have h₁ := norm_pre_inv_mul_pre (c x) hij hj
    have h₂ := hd.norm_le (!(σ x).getD false) ((pre (c x) i)⁻¹ * pre (c x) j)
    rw [sideMap]
    omega

variable (e) in
/-- The crossings `x` and `x'` cross the same edge of the tree in the same direction. -/
def SameEdge (γ : D → HNNExtension H A B φ) (σ : D → Option Bool) (x x' : D) : Prop :=
  ∃ ε, σ x = some ε ∧ σ x' = some ε ∧ ∃ w, γ x' = γ x * of (edge φ e (!ε) w)

omit [DecidableEq ι] in
/-- Exchanging the partners of two crossings of the same edge. -/
private lemma IsPairing.exchange [DecidableEq D] (hμ : IsPairing e s γ σ μ c)
    (h : IsLoop S s γ σ) {x x' : D} (hne : x ≠ x') {ε : Bool} (hx : σ x = some ε)
    (hx' : σ x' = some ε) {w : FreeGroup ι} (hw : γ x' = γ x * of (edge φ e (!ε) w)) :
    IsPairing e s γ σ
      (fun z ↦ if z = x then μ x' else if z = x' then μ x else if z = μ x then x' else
        if z = μ x' then x else μ z)
      (fun z ↦ if z = x then w * c x' else if z = x' then w⁻¹ * c x else
        if z = μ x then (w⁻¹ * c x)⁻¹ else if z = μ x' then (w * c x')⁻¹ else c z) := by
  have h₁ := hμ.of_some x ε hx
  have h₂ := hμ.of_some x' ε hx'
  have hinj {y z} (h : μ y = μ z) : y = z := by rw [← hμ.invol y, h, hμ.invol]
  have hs {y z} (hy : σ y = some ε) (hz : σ z = some (!ε)) : y ≠ z := by
    rintro rfl
    rw [hy] at hz
    cases ε <;> simp at hz
  have f₁ : γ (s (μ x')) = γ x * of (edge φ e (!ε) (w * c x')) := by
    rw [h₂.2, hw, map_mul, map_mul, mul_assoc]
  have f₂ : γ (s (μ x)) = γ x' * of (edge φ e (!ε) (w⁻¹ * c x)) := by
    rw [h₁.2, hw, map_mul, map_mul, map_inv, map_inv, mul_assoc, mul_inv_cancel_left]
  have n₁ := hs hx h₁.1
  have n₂ := hs hx h₂.1
  have n₃ := hs hx' h₁.1
  have n₄ := hs hx' h₂.1
  have n₅ : μ x ≠ μ x' := fun h ↦ hne (hinj h)
  refine ⟨fun z ↦ ?_, fun z hz ↦ ?_, fun z η hz ↦ ?_⟩
  · obtain rfl | a₁ := eq_or_ne z x
    · simp [n₂.symm, n₄.symm, n₅.symm]
    obtain rfl | a₂ := eq_or_ne z x'
    · simp [a₁, n₁.symm, n₃.symm]
    obtain rfl | a₃ := eq_or_ne z (μ x)
    · simp [a₁, a₂, hne.symm]
    obtain rfl | a₄ := eq_or_ne z (μ x')
    · simp [a₁, a₂, a₃]
    have b₁ : μ z ≠ x := fun h ↦ a₃ (by rw [← h, hμ.invol])
    have b₂ : μ z ≠ x' := fun h ↦ a₄ (by rw [← h, hμ.invol])
    have b₃ : μ z ≠ μ x := fun h ↦ a₁ (hinj h)
    have b₄ : μ z ≠ μ x' := fun h ↦ a₂ (hinj h)
    simp [a₁, a₂, a₃, a₄, b₁, b₂, b₃, b₄, hμ.invol]
  · have a₁ : z ≠ x := by rintro rfl; simp [hx] at hz
    have a₂ : z ≠ x' := by rintro rfl; simp [hx'] at hz
    have a₃ : z ≠ μ x := by rintro rfl; simp [h₁.1] at hz
    have a₄ : z ≠ μ x' := by rintro rfl; simp [h₂.1] at hz
    simpa [a₁, a₂, a₃, a₄] using hμ.of_none z hz
  · split_ifs with a₁ a₂ a₃ a₄
    · subst a₁
      obtain rfl : ε = η := by simpa [hx] using hz
      exact ⟨h₂.1, f₁⟩
    · subst a₂
      obtain rfl : ε = η := by simpa [hx'] using hz
      exact ⟨h₁.1, f₂⟩
    · subst a₃
      obtain rfl : (!ε) = η := by simpa [h₁.1] using hz
      rw [Bool.not_not]
      exact ⟨hx', h.cross_symm hx' h₁.1 f₂⟩
    · subst a₄
      obtain rfl : (!ε) = η := by simpa [h₂.1] using hz
      rw [Bool.not_not]
      exact ⟨hx, h.cross_symm hx h₂.1 f₁⟩
    · exact hμ.of_some z η hz

/-- In a matching of minimal length, sides on the same edge are not parallel for a long time. -/
lemma IsPairing.sub_le [Fintype D] (hμ : IsPairing e s γ σ μ c) (h : IsLoop S s γ σ)
    (hmin : ∀ μ' c', IsPairing e s γ σ μ' c' → ∑ x, (c x).norm ≤ ∑ x, (c' x).norm)
    {x x' : D} (hne : x ≠ x') {ε : Bool} (hx : σ x = some ε) (hx' : σ x' = some ε)
    {w : FreeGroup ι} (hw : γ x' = γ x * of (edge φ e (!ε) w)) {i i' j j' r : ℕ}
    (hii : i ≤ i') (hi' : i' ≤ (c x).norm) (hjj : j' ≤ j) (hj : j ≤ (c x').norm)
    (h₁ : ((pre (c x) i)⁻¹ * w * pre (c x') j).norm ≤ r)
    (h₂ : ((pre (c x) i')⁻¹ * w * pre (c x') j').norm ≤ r) : i' - i ≤ 2 * r := by
  classical
  have key := hmin _ _ (hμ.exchange h hne hx hx' hw)
  have hpre (w : FreeGroup ι) {i} (hi : i ≤ w.norm) :
      (pre w i).norm = i ∧ ((pre w i)⁻¹ * w).norm = w.norm - i := by
    have h₁ := norm_pre_inv_mul_pre w (Nat.zero_le i) hi
    have h₂ := norm_pre_inv_mul_pre w hi le_rfl
    rw [pre_norm] at h₂
    exact ⟨by simpa using h₁, h₂⟩
  have n₁ : (w * c x').norm ≤ i + r + ((c x').norm - j) := by
    have e₁ : w * c x' = pre (c x) i * ((pre (c x) i)⁻¹ * w * pre (c x') j) *
        ((pre (c x') j)⁻¹ * c x') := by group
    rw [e₁]
    have := FreeGroup.norm_mul_le (pre (c x) i * ((pre (c x) i)⁻¹ * w * pre (c x') j))
      ((pre (c x') j)⁻¹ * c x')
    have := FreeGroup.norm_mul_le (pre (c x) i) ((pre (c x) i)⁻¹ * w * pre (c x') j)
    have := (hpre (c x) (hii.trans hi')).1
    have := (hpre (c x') hj).2
    omega
  have n₂ : (w⁻¹ * c x).norm ≤ j' + r + ((c x).norm - i') := by
    have e₁ : w⁻¹ * c x = pre (c x') j' * ((pre (c x) i')⁻¹ * w * pre (c x') j')⁻¹ *
        ((pre (c x) i')⁻¹ * c x) := by group
    rw [e₁]
    have := FreeGroup.norm_mul_le (pre (c x') j' * ((pre (c x) i')⁻¹ * w * pre (c x') j')⁻¹)
      ((pre (c x) i')⁻¹ * c x)
    have := FreeGroup.norm_mul_le (pre (c x') j') ((pre (c x) i')⁻¹ * w * pre (c x') j')⁻¹
    rw [FreeGroup.norm_inv_eq] at this
    have := (hpre (c x') (hjj.trans hj)).1
    have := (hpre (c x) hi').2
    omega
  have a₁ := hμ.of_some x ε hx
  have a₂ := hμ.of_some x' ε hx'
  have hs {y z} (hy : σ y = some ε) (hz : σ z = some (!ε)) : y ≠ z := by
    rintro rfl
    rw [hy] at hz
    cases ε <;> simp at hz
  have m₁ := hs hx a₁.1
  have m₂ := hs hx a₂.1
  have m₃ := hs hx' a₁.1
  have m₄ := hs hx' a₂.1
  have m₅ : μ x ≠ μ x' := fun h ↦ hne (by rw [← hμ.invol x, h, hμ.invol])
  have hn (z) : (c (μ z)).norm = (c z).norm := by rw [hμ.apply_mu h, FreeGroup.norm_inv_eq]
  have hsum : ∀ z, (((if z = x then w * c x' else if z = x' then w⁻¹ * c x else
        if z = μ x then (w⁻¹ * c x)⁻¹ else if z = μ x' then (w * c x')⁻¹ else c z).norm : ℕ) : ℤ) =
      (c z).norm + (if z = x then ((w * c x').norm - (c x).norm : ℤ) else 0) +
        (if z = x' then ((w⁻¹ * c x).norm - (c x').norm : ℤ) else 0) +
        (if z = μ x then ((w⁻¹ * c x).norm - (c x).norm : ℤ) else 0) +
        (if z = μ x' then ((w * c x').norm - (c x').norm : ℤ) else 0) := by
    intro z
    obtain rfl | b₁ := eq_or_ne z x
    · simp [hne, m₁, m₂]
    obtain rfl | b₂ := eq_or_ne z x'
    · simp [b₁, m₃, m₄]
    obtain rfl | b₃ := eq_or_ne z (μ x)
    · simp [b₁, b₂, m₅, hn, -mul_inv_rev, FreeGroup.norm_inv_eq]
    obtain rfl | b₄ := eq_or_ne z (μ x')
    · simp [b₁, b₂, b₃, hn, -mul_inv_rev, FreeGroup.norm_inv_eq]
    · simp [b₁, b₂, b₃, b₄]
  zify at key
  simp only [hsum, sum_add_distrib, sum_ite_eq', mem_univ, ite_true] at key
  omega

end Gersten
