module

public import Gersten.External.Flaring.Annuli
public import Gersten.External.Flaring.Faces
public import Gersten.External.Flaring.Follow
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Tactic.Group
import Mathlib.Tactic.Linarith

/-!
# Hallways

We follow a corridor through several faces of a loop. Two points of the corridor that see the same
bridges on the way bound an annulus. So long corridors grow in at least one direction, and
this bounds the total length of the corridors by the length of the loop.
-/

@[expose] public section

open HNNExtension Finset

namespace Gersten

variable {H : Type*} [Group H] {A B : Subgroup H} {φ : A ≃* B} {ι : Type*} [DecidableEq ι]
  {e : FreeGroup ι ≃* A} {D : Type} {S : Set H} {s : Equiv.Perm D}
  {γ : D → HNNExtension H A B φ} {σ : D → Option Bool} {μ : D → D} {c : D → FreeGroup ι}
  {d : H → H → ℕ} {δ M κ ρ : ℕ} {F : D → ℕ → D × ℕ} {Good : D → ℕ → Prop}

/-- Cross the face to the side of another corridor, and then this corridor to its other side. -/
def next (μ : D → D) (c : D → FreeGroup ι) (F : D → ℕ → D × ℕ) (p : D × ℕ) : D × ℕ :=
  (μ (F p.1 p.2).1, (c (F p.1 p.2).1).norm - (F p.1 p.2).2)

lemma IsPairing.norm_mu (hμ : IsPairing e s γ σ μ c) (h : IsLoop S s γ σ) (x : D) :
    (c (μ x)).norm = (c x).norm := by rw [hμ.apply_mu h, FreeGroup.norm_inv_eq]

lemma IsLoopFollow.isMonoFollow (hF : IsLoopFollow e d ρ γ σ c F Good)
    (hμ : IsPairing e s γ σ μ c) (h : IsLoop S s γ σ) :
    IsMonoFollow (fun x ↦ (c x).norm) (next μ c F) Good := by
  have hinj {x y} (h : μ x = μ y) : x = y := by rw [← hμ.invol x, h, hμ.invol]
  refine ⟨hF.lt, fun x i hx ↦ ?_, fun x i hx ↦ ?_, fun x i x' i' q hx hx' he h₁ h₂ h₃ h₄ ↦ ?_⟩
  · simp only [next, hF.fst x i hx]
  · have := hF.le x i hx
    simp only [next, hF.fst x i hx, hμ.norm_mu h]
    omega
  · have he : (F x i).1 = (F x' i').1 := hinj he
    have a₁ := hF.le x i hx
    have a₂ := hF.le x' i' hx'
    simp only [next, hF.fst x i hx, hF.fst x' i' hx'] at h₁ h₂ h₃ h₄
    rw [← he] at h₃ h₄ a₂
    exact hF.disjoint x i x' i' ((c (F x i).1).norm - 1 - q) hx hx' he (by omega) (by omega)
      (by omega) (by omega)

/-- The bridge from a point to its image, if the image is close. -/
def IsBridge (e : FreeGroup ι ≃* A) (d : H → H → ℕ) (ρ : ℕ) (γ : D → HNNExtension H A B φ)
    (σ : D → Option Bool) (c : D → FreeGroup ι) (F : D → ℕ → D × ℕ) (β : D × ℕ → H) : Prop :=
  ∀ p, d 1 (β p) ≤ ρ ∧ ((∃ a, d 1 a ≤ ρ ∧ side e γ σ c (F p.1 p.2).1 (F p.1 p.2).2 =
    side e γ σ c p.1 p.2 * of a) →
      side e γ σ c (F p.1 p.2).1 (F p.1 p.2).2 = side e γ σ c p.1 p.2 * of (β p))

/-- The point is an end of a good step. -/
def IsStepEnd (Good : D → ℕ → Prop) (p : D × ℕ) : Prop :=
  ∃ q, Good p.1 q ∧ (p.2 = q ∨ p.2 = q + 1)

lemma IsLoopFollow.of_isStepEnd (hF : IsLoopFollow e d ρ γ σ c F Good) {p : D × ℕ}
    (hp : IsStepEnd Good p) : (F p.1 p.2).2 ≤ (c (F p.1 p.2).1).norm ∧
      ¬SameEdge e γ σ p.1 (F p.1 p.2).1 ∧ (∃ a, d 1 a ≤ ρ ∧
        side e γ σ c (F p.1 p.2).1 (F p.1 p.2).2 = side e γ σ c p.1 p.2 * of a) := by
  obtain ⟨x, i⟩ := p
  obtain ⟨q, hq, h⟩ := hp
  dsimp only at hq h ⊢
  refine ⟨?_, ?_, hF.near x q hq i h⟩
  · have := hF.le x q hq
    obtain rfl | rfl := h
    · exact this.2
    · rw [hF.fst x q hq]; omega
  · obtain rfl | rfl := h
    · exact hF.not_sameEdge x i hq
    · rw [hF.fst x q hq]; exact hF.not_sameEdge x q hq

/-- The subword between two points of a corridor. -/
def between (c : D → FreeGroup ι) (x : D) (i j : ℕ) : FreeGroup ι := (pre (c x) i)⁻¹ * pre (c x) j

lemma sideMap_mu (hμ : IsPairing e s γ σ μ c) (h : IsLoop S s γ σ) (x : D) (i j : ℕ) :
    sideMap φ e σ x (between c x i j) = edge φ e ((σ (μ x)).getD false)
      (between c (μ x) ((c x).norm - i) ((c x).norm - j)) := by
  have h₁ : between c (μ x) ((c x).norm - i) ((c x).norm - j) = between c x i j := by
    simp only [between, hμ.apply_mu h, pre_inv]
    group
  rw [h₁]
  match hx : σ x with
  | none => simp [between, (hμ.of_none x hx).2, pre, ← FreeGroup.one_eq_mk]
  | some ε => rw [sideMap_of_some hx, (hμ.of_some x ε hx).1]; rfl

/-- The relation between subwords of two corridors on the sides of a face. -/
lemma bridge_mul {x x' : D} {i j i' j' : ℕ} {a b : H}
    (h₁ : side e γ σ c x' i' = side e γ σ c x i * of a)
    (h₂ : side e γ σ c x' j' = side e γ σ c x j * of b) :
    sideMap φ e σ x (between c x i j) = a * sideMap φ e σ x' (between c x' i' j') * b⁻¹ := by
  apply of_injective φ
  have key (x i j) : (of (sideMap φ e σ x (between c x i j)) : HNNExtension H A B φ) =
      (side e γ σ c x i)⁻¹ * side e γ σ c x j := by
    simp only [side, between, map_mul, map_inv]
    group
  rw [map_mul, map_mul, map_inv, key, key, h₁, h₂]
  group

lemma IsLoopFollow.row (hF : IsLoopFollow e d ρ γ σ c F Good) (hμ : IsPairing e s γ σ μ c)
    (h : IsLoop S s γ σ) {β : D × ℕ → H} (hβ : IsBridge e d ρ γ σ c F β) {x : D} {i j : ℕ}
    (hi : IsStepEnd Good (x, i)) (hj : IsStepEnd Good (x, j))
    (hij : (next μ c F (x, j)).1 = (next μ c F (x, i)).1) (hcol : β (x, j) = β (x, i)) :
    edge φ e (!(σ x).getD false) (between c x i j) =
      β (x, i) * edge φ e ((σ (next μ c F (x, i)).1).getD false) (between c (next μ c F (x, i)).1
        (next μ c F (x, i)).2 (next μ c F (x, j)).2) * (β (x, i))⁻¹ := by
  have h₁ : (F x j).1 = (F x i).1 := by
    have : μ (F x j).1 = μ (F x i).1 := hij
    rw [← hμ.invol (F x j).1, this, hμ.invol]
  have h₂ := (hβ _).2 (hF.of_isStepEnd hi).2.2
  have h₃ := (hβ _).2 (hF.of_isStepEnd hj).2.2
  dsimp only at h₂ h₃
  rw [h₁, hcol] at h₃
  have h₄ := bridge_mul h₂ h₃
  rw [sideMap_mu hμ h (F x i).1] at h₄
  simp only [next, h₁]
  exact h₄

lemma IsLoopFollow.notMem_range (hF : IsLoopFollow e d ρ γ σ c F Good)
    (hμ : IsPairing e s γ σ μ c) {β : D × ℕ → H} (hβ : IsBridge e d ρ γ σ c F β) {x : D} {i : ℕ}
    (hi : IsStepEnd Good (x, i)) (hx : 0 < (c x).norm) (hx' : 0 < (c (next μ c F (x, i)).1).norm)
    (hne : (σ (next μ c F (x, i)).1).getD false ≠ (σ x).getD false) :
    β (x, i) ∉ (edge φ e (!(σ x).getD false)).range := by
  have hsome {x} (hx : 0 < (c x).norm) : ∃ ε, σ x = some ε := by
    match h : σ x with
    | none => simp [(hμ.of_none x h).2] at hx
    | some ε => exact ⟨ε, rfl⟩
  obtain ⟨ε, hε⟩ := hsome hx
  obtain ⟨ε', hε'⟩ := hsome hx'
  have h₁ := (hμ.of_some _ _ hε').1
  simp only [next, hμ.invol] at h₁
  rw [hε, hε', Option.getD_some, Option.getD_some] at hne
  obtain rfl : ε = !ε' := (Bool.eq_not_of_ne hne.symm)
  rintro ⟨w, hw⟩
  rw [hε, Option.getD_some] at hw
  have h₂ := hF.of_isStepEnd hi
  refine h₂.2.1 ⟨_, hε, h₁, pre (c x) i * w * (pre (c (F x i).1) (F x i).2)⁻¹, ?_⟩
  have h₃ := (hβ _).2 h₂.2.2
  dsimp only at h₃
  rw [side, side, sideMap_of_some hε, sideMap_of_some h₁, ← hw, ← eq_mul_inv_iff_mul_eq] at h₃
  rw [h₃]
  simp only [map_mul, map_inv, mul_assoc]

/-- Two points that are followed through the same corridors, with the same bridges, define a
sequence of rows. -/
lemma IsLoopFollow.isHalfAnnulus (hF : IsLoopFollow e d ρ γ σ c F Good)
    (hμ : IsPairing e s γ σ μ c) (h : IsLoop S s γ σ) {β : D × ℕ → H}
    (hβ : IsBridge e d ρ γ σ c F β) {p q : D × ℕ} {m : ℕ}
    (hpq : ∀ k ≤ m, ((next μ c F)^[k] q).1 = ((next μ c F)^[k] p).1)
    (hp : ∀ k < m, IsStepEnd Good ((next μ c F)^[k] p))
    (hq : ∀ k < m, IsStepEnd Good ((next μ c F)^[k] q))
    (hpos : ∀ k ≤ m, 0 < (c ((next μ c F)^[k] p).1).norm)
    (hcol : ∀ k < m, β ((next μ c F)^[k] q) = β ((next μ c F)^[k] p)) :
    IsHalfAnnulus φ e m (fun k ↦ (σ ((next μ c F)^[k] p).1).getD false)
      (fun k ↦ β ((next μ c F)^[k] p))
      (fun k ↦ between c ((next μ c F)^[k] p).1 ((next μ c F)^[k] p).2 ((next μ c F)^[k] q).2) := by
  have hq' (k) (hk : k ≤ m) : (next μ c F)^[k] q =
      (((next μ c F)^[k] p).1, ((next μ c F)^[k] q).2) := Prod.ext (hpq k hk) rfl
  refine ⟨fun k hk ↦ ?_, fun k hk ↦ ?_⟩
  · have h₁ := hq k hk
    have h₂ := hcol k hk
    have h₃ := hpq (k + 1) hk
    simp only [Function.iterate_succ_apply'] at h₃ ⊢
    rw [hq' k hk.le] at h₁ h₂ h₃ ⊢
    exact hF.row hμ h hβ (hp k hk) h₁ h₃ h₂
  · have h₁ := hpos (k + 1) hk
    simp only [Function.iterate_succ_apply'] at h₁ ⊢
    exact hF.notMem_range hμ hβ (hp k hk) (hpos k hk.le) h₁

/-- The orbits of the points of a run of steps that are good up to level `m`. -/
lemma IsMonoFollow.orbit {len : D → ℕ} {G : D × ℕ → D × ℕ} (hG : IsMonoFollow len G Good)
    {x : D} {u v m : ℕ} (hrun : ∀ i, u ≤ i → i < v → GoodAt len G Good m x i) {k : ℕ} (hk : k ≤ m)
    {i j : ℕ} (hi : u ≤ i) (hij : i ≤ j) (hj : j ≤ v) :
    (G^[k] (x, j)).1 = (G^[k] (x, i)).1 ∧ (G^[k] (x, i)).2 ≤ (G^[k] (x, j)).2 ∧
      (k < m → ∀ q, (G^[k] (x, i)).2 ≤ q → q < (G^[k] (x, j)).2 → Good (G^[k] (x, i)).1 q) ∧
      ((G^[k] (x, i)).2 < (G^[k] (x, j)).2 → (G^[k] (x, j)).2 ≤ len (G^[k] (x, i)).1) := by
  induction j, hij using Nat.le_induction with
  | base => exact ⟨rfl, le_rfl, fun _ q h₁ h₂ ↦ by omega, fun h ↦ absurd h (lt_irrefl _)⟩
  | succ j hij ih =>
    obtain ⟨h₁, h₂, h₃, h₄⟩ := ih (by omega)
    have hg := hrun j (hi.trans hij) hj
    obtain ⟨h₅, h₆, h₇⟩ := hG.goodAt_spec (hg.mono hk)
    refine ⟨h₅.trans h₁, h₂.trans h₆, fun hk' q hq hq' ↦ ?_, fun h₈ ↦ ?_⟩
    · obtain h₈ | h₈ := lt_or_ge q (G^[k] (x, j)).2
      · exact h₃ hk' q hq h₈
      · rw [← h₁]
        exact hg.2 k hk' q h₈ hq'
    · obtain h₉ | h₉ := h₆.lt_or_eq
      · exact h₁ ▸ h₇ h₉
      · rw [← h₉] at h₈ ⊢
        exact h₄ h₈

/-- A bound for the length of runs whose image under `next^[k]` has length zero. -/
def degenerateBound (M κ ρ : ℕ) : ℕ → ℕ
  | 0 => 0
  | k + 1 => κ * (M * degenerateBound M κ ρ k + 2 * ρ)

/-- Crossing a face and a corridor shortens long intervals by at most a bounded factor. -/
lemma IsLoopFollow.sub_le_next (hF : IsLoopFollow e d ρ γ σ c F Good)
    (hμ : IsPairing e s γ σ μ c) (hd : IsEdgeDist φ e d δ M κ) {x : D} {i j : ℕ}
    (hi : IsStepEnd Good (x, i)) (hj : IsStepEnd Good (x, j)) (hij : i ≤ j) (hjx : j ≤ (c x).norm)
    (h₁ : (next μ c F (x, j)).1 = (next μ c F (x, i)).1)
    (h₂ : (next μ c F (x, i)).2 ≤ (next μ c F (x, j)).2) :
    j - i ≤ κ * (M * ((next μ c F (x, j)).2 - (next μ c F (x, i)).2) + 2 * ρ) := by
  have h₃ : (F x j).1 = (F x i).1 := by
    have : μ (F x j).1 = μ (F x i).1 := h₁
    rw [← hμ.invol (F x j).1, this, hμ.invol]
  obtain ⟨hi₁, -, a, ha, ha'⟩ := hF.of_isStepEnd hi
  obtain ⟨hj₁, -, b, hb, hb'⟩ := hF.of_isStepEnd hj
  simp only [next, h₃] at hi₁ hj₁ h₂ ha' hb' ⊢
  have h₄ := bridge_mul ha' hb'
  have h₅ := norm_pre_inv_mul_pre (c x) hij hjx
  have h₆ := hd.norm_le (!(σ x).getD false) (between c x i j)
  rw [between, h₅] at h₆
  refine h₆.trans (Nat.mul_le_mul_left _ ?_)
  change d 1 (sideMap φ e σ x (between c x i j)) ≤ _
  rw [h₄]
  have h₇ : d 1 (sideMap φ e σ (F x i).1 (between c (F x i).1 (F x i).2 (F x j).2)) ≤
      M * ((F x i).2 - (F x j).2) := by
    have h₈ := (hd.isSides (σ := σ) (c := c) fun _ ↦ 1).dist_le hd.hyp (e := (F x i).1)
      (i := (F x j).2) (j := (F x i).2) (by omega) hi₁
    rw [hd.hyp.comm, ← hd.mul_left (side' (φ := φ) e (fun _ ↦ 1) σ c (F x i).1 (F x i).2)⁻¹,
      inv_mul_cancel] at h₈
    convert h₈ using 2
    simp [side', between]
  have h₈ : d 1 b⁻¹ = d 1 b := by
    rw [← hd.mul_left b, mul_one, mul_inv_cancel, hd.hyp.comm]
  have h₉ := hd.hyp.triangle 1
    (a * sideMap φ e σ (F x i).1 (between c (F x i).1 (F x i).2 (F x j).2))
    (a * sideMap φ e σ (F x i).1 (between c (F x i).1 (F x i).2 (F x j).2) * b⁻¹)
  have h₁₀ := hd.hyp.triangle 1 a
    (a * sideMap φ e σ (F x i).1 (between c (F x i).1 (F x i).2 (F x j).2))
  rw [hd.dist_mul] at h₉ h₁₀
  have h₁₁ : (c (F x i).1).norm - (F x j).2 - ((c (F x i).1).norm - (F x i).2) =
      (F x i).2 - (F x j).2 := by omega
  rw [h₁₁]
  omega

/-- A long run of good steps does not degenerate. -/
lemma IsLoopFollow.nondegenerate (hF : IsLoopFollow e d ρ γ σ c F Good)
    (hμ : IsPairing e s γ σ μ c) (h : IsLoop S s γ σ) (hd : IsEdgeDist φ e d δ M κ) {x : D}
    {u v m : ℕ} (hrun : ∀ i, u ≤ i → i < v →
      GoodAt (fun x ↦ (c x).norm) (next μ c F) Good m x i)
    (huv : degenerateBound M κ ρ m < v - u) {k : ℕ} (hk : k ≤ m) :
    degenerateBound M κ ρ (m - k) <
      ((next μ c F)^[k] (x, v)).2 - ((next μ c F)^[k] (x, u)).2 := by
  have hG := hF.isMonoFollow hμ h
  induction k with
  | zero => simpa using huv
  | succ k ih =>
    have h₁ := ih (by omega)
    obtain ⟨h₂, h₃, h₄, h₅⟩ := hG.orbit hrun (k := k) (by omega) le_rfl (by omega) le_rfl
    obtain ⟨h₆, h₇, -, -⟩ := hG.orbit hrun hk le_rfl (by omega) le_rfl
    have e₁ : (next μ c F)^[k] (x, v) =
      (((next μ c F)^[k] (x, u)).1, ((next μ c F)^[k] (x, v)).2) := Prod.ext h₂ rfl
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply', e₁] at h₆ h₇
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply', e₁]
    have h₈ := hF.sub_le_next hμ hd (i := ((next μ c F)^[k] (x, u)).2)
      (j := ((next μ c F)^[k] (x, v)).2) ⟨_, h₄ (by omega) _ le_rfl (by omega), .inl rfl⟩
      ⟨((next μ c F)^[k] (x, v)).2 - 1, h₄ (by omega) _ (by omega) (by omega),
        .inr (by dsimp only; omega)⟩ h₃ (h₅ (by omega)) h₆ h₇
    by_contra! h₉
    have h₁₀ := h₈.trans (Nat.mul_le_mul_left κ (Nat.add_le_add_right
      (Nat.mul_le_mul_left M h₉) (2 * ρ)))
    rw [show m - k = m - (k + 1) + 1 by omega, degenerateBound] at h₁
    omega

end Gersten
