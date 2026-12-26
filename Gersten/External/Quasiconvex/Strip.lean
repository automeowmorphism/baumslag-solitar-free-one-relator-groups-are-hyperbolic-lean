module

public import Gersten.External.Flaring.Side
public import Gersten.External.Quasiconvex.Level
public import Gersten.External.Quasiconvex.Word
public import Gersten.System.Stationary
import Mathlib.Algebra.Group.Pointwise.Set.Finite
import Mathlib.Tactic.Group

/-!
# Strips

A strip is a finite version of a ladder. Row `j` lies in an edge at distance `j` from the subtree of
`M`. If the last row is short, then the rows contract, since the columns are quasi-geodesics.
-/

@[expose] public section

open HNNExtension

namespace Gersten

variable {H : Type*} [Group H] {A B : Subgroup H} {φ : A ≃* B} {P : Subgroup H} {ι : Type*}
  {e : FreeGroup ι ≃* A}

variable (φ) in
/-- The first half of the stable letter `t ^ ε`: from a vertex to the edge. -/
def inLetter (ε : Bool) : HNNExtension H A B φ := if ε then t else 1

variable (φ) in
/-- The second half of the stable letter `t ^ ε`: from the edge to the next vertex. -/
def outLetter (ε : Bool) : HNNExtension H A B φ := if ε then 1 else t⁻¹

@[simp] lemma inLetter_mul_outLetter (ε : Bool) :
    inLetter φ ε * outLetter φ ε = stableLetter φ ε := by
  cases ε <;> simp [inLetter, outLetter, stableLetter]

lemma edge_mul_inLetter (ε : Bool) (w : FreeGroup ι) :
    of (edge φ e (!ε) w) * inLetter φ ε = inLetter φ ε * edgeHom φ e w := by
  cases ε
  · simp [inLetter, edgeHom]
  · simpa [inLetter, edgeHom, stableLetter] using edge_mul_stableLetter (φ := φ) (e := e) true w

lemma edgeHom_mul_outLetter (ε : Bool) (w : FreeGroup ι) :
    edgeHom φ e w * outLetter φ ε = outLetter φ ε * of (edge φ e ε w) := by
  cases ε
  · simpa [outLetter, edgeHom, stableLetter] using edge_mul_stableLetter (φ := φ) (e := e) false w
  · simp [outLetter, edgeHom]

lemma edgeHom_injective : Function.Injective (edgeHom φ e) :=
  (of_injective (φ := φ)).comp (edge_injective φ e true)

lemma range_edge (ε : Bool) : (edge φ e ε).range = edgeGroup A B ε := by
  cases ε
  · exact range_edge_false φ e
  · exact range_edge_true φ e

variable (φ P) in
/-- The distance from the edge of `g` to the subtree of `M`. -/
noncomputable def edgeLevel (g : HNNExtension H A B φ) : ℕ :=
  min (level φ P g) (level φ P (g * t⁻¹))

lemma edgeLevel_mul_edgeHom (g : HNNExtension H A B φ) (w : FreeGroup ι) :
    edgeLevel φ P (g * edgeHom φ e w) = edgeLevel φ P g := by
  have h := edgeHom_mul_outLetter (φ := φ) (e := e) false w
  simp only [outLetter, Bool.false_eq_true, ite_false] at h
  rw [edgeLevel, mul_assoc, h, ← mul_assoc, level_mul_of]
  exact congrArg (min · _) (level_mul_of g _)

lemma edgeLevel_mul {m : HNNExtension H A B φ} (hm : m ∈ withT φ P) (g : HNNExtension H A B φ) :
    edgeLevel φ P (m * g) = edgeLevel φ P g := by
  rw [edgeLevel, mul_assoc, level_mul hm, level_mul hm, edgeLevel]

/-- The distance to the subtree is a Lipschitz function on the group. -/
lemma exists_edgeLevel_le {dG : HNNExtension H A B φ → HNNExtension H A B φ → ℕ} {δ : ℕ}
    (hd : IsGroupDist dG δ) (P : Subgroup H) :
    ∃ κ, ∀ g g', edgeLevel φ P g ≤ edgeLevel φ P g' + κ * dG g g' := by
  have key (x : HNNExtension H A B φ) :
      ∃ b, ∀ g, level φ P g ≤ level φ P (g * x) + b ∧ level φ P (g * x) ≤ level φ P g + b := by
    induction x using HNNExtension.induction_on with
    | of h => exact ⟨0, fun g ↦ by simp [level_mul_of]⟩
    | t => exact ⟨1, fun g ↦ ⟨le_level_mul_stableLetter g true, level_mul_stableLetter_le g true⟩⟩
    | mul x y hx hy =>
      obtain ⟨a, ha⟩ := hx
      obtain ⟨b, hb⟩ := hy
      refine ⟨a + b, fun g ↦ ?_⟩
      have := ha g
      have := hb (g * x)
      rw [← mul_assoc]
      omega
    | inv x hx =>
      obtain ⟨a, ha⟩ := hx
      refine ⟨a, fun g ↦ ?_⟩
      have := ha (g * x⁻¹)
      rw [inv_mul_cancel_right] at this
      exact this.symm
  choose b hb using key
  obtain ⟨β, hβ⟩ := ((hd.finite 1).image b).bddAbove
  have h₁ (n : ℕ) (g g') (hn : dG g g' = n) : level φ P g ≤ level φ P g' + β * n := by
    obtain ⟨p, hp₀, hp₁, hp⟩ := hd.hyp.exists_geodesic g g'
    rw [hn] at hp₁ hp
    rw [← hp₀, ← hp₁]
    clear hn hp₀ hp₁
    induction n with
    | zero => simp
    | succ n ih =>
      have h₂ := ih fun i j hij hj ↦ hp i j hij (by omega)
      have h₃ := hp n (n + 1) (by omega) le_rfl
      rw [← hd.mul_left (p n)⁻¹, inv_mul_cancel, Nat.add_sub_cancel_left] at h₃
      have h₄ := hβ ⟨_, h₃.le, rfl⟩
      have h₅ := (hb ((p n)⁻¹ * p (n + 1)) (p n)).1
      rw [mul_inv_cancel_left] at h₅
      rw [mul_add, mul_one]
      omega
  refine ⟨β + 2, fun g g' ↦ ?_⟩
  obtain h | h := Nat.eq_zero_or_pos (dG g g')
  · rw [(hd.hyp.eq_zero g g').mp h]
    omega
  · have h₂ := h₁ _ g g' rfl
    have h₃ := le_level_mul_stableLetter (P := P) g' false
    have h₄ := level_mul_stableLetter_le (P := P) g' false
    simp only [stableLetter] at h₃ h₄
    rw [edgeLevel, edgeLevel, add_mul]
    omega

/-- Rows contract if the last row is short. We state this for two columns `y` and `z`. -/
theorem exists_contract [Finite ι] [DecidableEq ι]
    {dG : HNNExtension H A B φ → HNNExtension H A B φ → ℕ}
    {δ : ℕ} (hd : IsGroupDist dG δ) {S : Set (HNNExtension H A B φ)} (hS : S.Finite)
    (P : Subgroup H)
    (r₀ : ℕ) : ∃ (C : ℕ) (n : ℕ → ℕ), ∀ (N : ℕ) (v : ℕ → HNNExtension H A B φ)
      (y z : ℕ → FreeGroup ι), (∀ j ≤ N, edgeLevel φ P (v j) = j) →
        (∀ j < N, (v j * edgeHom φ e (y j))⁻¹ * (v (j + 1) * edgeHom φ e (y (j + 1))) ∈ S) →
        (∀ j < N, (v j * edgeHom φ e (z j))⁻¹ * (v (j + 1) * edgeHom φ e (z (j + 1))) ∈ S) →
        len (y N) (z N) ≤ r₀ → ∀ r j i, j + i ≤ N → len (y j) (z j) ≤ r → n r ≤ i →
          len (y (j + i)) (z (j + i)) ≤ C := by
  obtain ⟨κ, hκ⟩ := exists_edgeLevel_le hd P
  obtain ⟨M, hM⟩ := (hS.image fun x ↦ dG 1 x).bddAbove
  have hf := edgeHom_injective (φ := φ) (e := e)
  -- distances in the edge group and in `G`
  have h₁ (r) : ∃ c, ∀ (g : HNNExtension H A B φ) (y z : FreeGroup ι), len y z ≤ r →
      dG (g * edgeHom φ e y) (g * edgeHom φ e z) ≤ c := by
    obtain ⟨c, hc⟩ := ((finite_setOf_len_le (ι := ι) 1 r).image fun w ↦
      dG 1 (edgeHom φ e w)).bddAbove
    refine ⟨c, fun g y z h ↦ ?_⟩
    rw [hd.mul_left, ← hd.mul_left (edgeHom φ e y)⁻¹, inv_mul_cancel, ← map_inv, ← map_mul]
    exact hc ⟨_, by rwa [← len_mul_left y⁻¹, inv_mul_cancel] at h, rfl⟩
  have h₂ (r) : ∃ c, ∀ (g : HNNExtension H A B φ) (y z : FreeGroup ι),
      dG (g * edgeHom φ e y) (g * edgeHom φ e z) ≤ r → len y z ≤ c := by
    obtain ⟨c, hc⟩ := (((hd.finite r).preimage hf.injOn).image fun w ↦ len 1 w).bddAbove
    refine ⟨c, fun g y z h ↦ ?_⟩
    rw [hd.mul_left, ← hd.mul_left (edgeHom φ e y)⁻¹, inv_mul_cancel, ← map_inv, ← map_mul] at h
    rw [← len_mul_left y⁻¹, inv_mul_cancel]
    exact hc ⟨_, h, rfl⟩
  choose c hc using h₁
  choose c' hc' using h₂
  obtain ⟨K, hK⟩ := hd.hyp.exists_middle M κ (c r₀)
  choose n hn using hK
  refine ⟨c' (K + M * (κ * K)), fun r ↦ n (c r), fun N v y z hv hy hz hN r j i hi hr hni ↦ ?_⟩
  -- the columns are quasi-geodesics
  have key {y : ℕ → FreeGroup ι}
      (hy : ∀ j < N, (v j * edgeHom φ e (y j))⁻¹ * (v (j + 1) * edgeHom φ e (y (j + 1))) ∈ S) :
      IsQuasiPath dG M κ (N - j) fun i ↦ v (j + i) * edgeHom φ e (y (j + i)) := by
    refine ⟨fun i hi ↦ ?_, fun i i' hii' hi' ↦ ?_⟩
    · have := hM ⟨_, hy (j + i) (by omega), rfl⟩
      dsimp only at this ⊢
      rwa [← hd.mul_left (v (j + i) * edgeHom φ e (y (j + i))), mul_one, mul_inv_cancel_left,
        add_assoc] at this
    · have := hκ (v (j + i') * edgeHom φ e (y (j + i'))) (v (j + i) * edgeHom φ e (y (j + i)))
      rw [edgeLevel_mul_edgeHom, edgeLevel_mul_edgeHom, hv _ (by omega), hv _ (by omega),
        hd.hyp.comm] at this
      omega
  have h₃ := key hy
  have h₄ := key hz
  obtain ⟨i', hi', h₅⟩ := hn (c r) h₃ h₄ (hc r _ _ _ hr) (by
    simpa [Nat.add_sub_of_le (by omega : j ≤ N)] using hc r₀ (v N) _ _ hN) i hni (by omega)
  refine hc' _ (v (j + i)) _ _ ?_
  have h₆ := hκ (v (j + i') * edgeHom φ e (z (j + i'))) (v (j + i) * edgeHom φ e (y (j + i)))
  have h₇ := hκ (v (j + i) * edgeHom φ e (y (j + i))) (v (j + i') * edgeHom φ e (z (j + i')))
  rw [edgeLevel_mul_edgeHom, edgeLevel_mul_edgeHom, hv _ (by omega), hv _ (by omega)] at h₆ h₇
  rw [hd.hyp.comm] at h₆
  have h₈ : κ * dG (v (j + i) * edgeHom φ e (y (j + i))) (v (j + i') * edgeHom φ e (z (j + i'))) ≤
      κ * K := Nat.mul_le_mul_left _ h₅
  refine (hd.hyp.triangle _ (v (j + i') * edgeHom φ e (z (j + i'))) _).trans (Nat.add_le_add h₅ ?_)
  obtain h | h := le_total i i'
  · rw [hd.hyp.comm]
    exact (h₄.dist_le hd.hyp h hi').trans (Nat.mul_le_mul_left _ (by omega))
  · exact (h₄.dist_le hd.hyp h (by omega)).trans (Nat.mul_le_mul_left _ (by omega))

end Gersten
