module

public import Gersten.External.Brinkmann.Return
import Mathlib.Data.Finset.Sort
import Mathlib.Order.Fin.Basic

/-!
# Disjoint pieces of a segment

A map with bounded cancellation carries disjoint pieces of a segment to disjoint pieces of the
image segment, after cutting their ends. So pieces that grow under the map make the segment grow.
-/

@[expose] public section

namespace Gersten.Brinkmann

variable {F V : Type*} [Group F] [MulAction F V] {d : V → V → ℕ} {R R' : V → V → Prop}
  {φ ψ : V → V} {C : ℕ} {a b : V} {r : ℕ}

/-- `φ` maps segments into the `C`-neighbourhood of segments. -/
def Cancels (d : V → V → ℕ) (φ : V → V) (C : ℕ) : Prop :=
  ∀ a b c, Btw d a b c → ∃ z, Btw d (φ a) z (φ c) ∧ d (φ b) z ≤ C

/-- The segment from `a` to `b` contains `r` pieces with property `R`, one after the other. -/
def HasPieces (d : V → V → ℕ) (R : V → V → Prop) (a b : V) (r : ℕ) : Prop :=
  ∃ x y : ℕ → V, ∀ i < r, Btw d a (x i) b ∧ Btw d a (y i) b ∧ d a (x i) ≤ d a (y i) ∧
    (i + 1 < r → d a (y i) ≤ d a (x (i + 1))) ∧ R (x i) (y i)

/-- `x, y` is a subsegment of the segment from `a` to `b`, more than `C` away from its ends. -/
def Inner (d : V → V → ℕ) (C : ℕ) (a b x y : V) : Prop :=
  Btw d a x b ∧ Btw d x y b ∧ C < d a x ∧ C < d y b

lemma HasPieces.mono (h : HasPieces d R a b r) (hR : ∀ x y, R x y → R' x y) :
    HasPieces d R' a b r := by
  obtain ⟨x, y, hxy⟩ := h
  exact ⟨x, y, fun i hi ↦ ⟨(hxy i hi).1, (hxy i hi).2.1, (hxy i hi).2.2.1, (hxy i hi).2.2.2.1,
    hR _ _ (hxy i hi).2.2.2.2⟩⟩

section

variable (hd : IsTreeDist d)

include hd

lemma HasPieces.mul_le {t : ℕ} (h : HasPieces d R a b r) (hR : ∀ x y, R x y → t ≤ d x y) :
    r * t ≤ d a b := by
  obtain ⟨x, y, hxy⟩ := h
  have key (i : ℕ) (hi : i < r) : (i + 1) * t ≤ d a (y i) := by
    have h1 (i : ℕ) (hi : i < r) : d a (x i) + t ≤ d a (y i) := by
      obtain ⟨hx, hy, hle, -, hR'⟩ := hxy i hi
      have := hd.btw_of_le hx hy hle
      have := hR _ _ hR'
      unfold Btw at *; omega
    induction i with
    | zero => have := h1 0 hi; omega
    | succ i ih =>
      have := ih (by omega); have := h1 (i + 1) hi; have := (hxy i (by omega)).2.2.2.1 hi
      rw [add_mul, one_mul]; omega
  rcases r with - | r
  · simp
  · have := key r (by omega); have := (hxy r (by omega)).2.1
    unfold Btw at this; omega

/-- Transport of pieces by a map with bounded cancellation. -/
theorem HasPieces.map (hφ : Cancels d φ C) (h : HasPieces d R a b r)
    (hR : ∀ x y, R x y → ∃ x' y', Inner d C (φ x) (φ y) x' y' ∧ R' x' y') :
    HasPieces d R' (φ a) (φ b) r := by
  obtain ⟨x, y, hxy⟩ := h
  have hex (i : ℕ) : ∃ x' y', i < r → Inner d C (φ (x i)) (φ (y i)) x' y' ∧ R' x' y' := by
    by_cases hi : i < r
    · obtain ⟨x', y', h⟩ := hR _ _ (hxy i hi).2.2.2.2
      exact ⟨x', y', fun _ ↦ h⟩
    · exact ⟨a, a, fun h ↦ absurd h hi⟩
  choose x' y' h' using hex
  refine ⟨x', y', fun i hi ↦ ?_⟩
  obtain ⟨hx, hy, hle, hnext, -⟩ := hxy i hi
  obtain ⟨⟨hxb, hxyb, hCx, hCy⟩, hR''⟩ := h' i hi
  have hyb := (hd.trans_right hxb hxyb).2
  have hCx' : C < d (x' i) (φ (y i)) := by unfold Btw at hxyb; omega
  have hCy' : C < d (φ (x i)) (y' i) := by
    have := (hd.trans_right hxb hxyb).1
    unfold Btw at this; omega
  have hxy' := hd.btw_of_le hx hy hle
  obtain ⟨p, hp, hp'⟩ := hφ _ _ _ hx
  obtain ⟨q, hq, hq'⟩ := hφ _ _ _ hy
  obtain ⟨p₁, hp₁, hp₁'⟩ := hφ _ _ _ hxy'
  have h1 := hd.btw_of_near hxb hp hq hp' hq' hCx hCx'
  have h2 := hd.btw_of_near hyb hp hq hp' hq' hCy' hCy
  have h0 := hd.self (φ (y i))
  have h3 := hd.btw_of_near hxb hp₁ (hd.right _ _) hp₁' (by omega) hCx hCx'
  have h4 := hd.btw_of_near hyb hp₁ (hd.right _ _) hp₁' (by omega) hCy' hCy
  refine ⟨h1, h2, by unfold Btw at h3 h4 hxyb; omega, fun hi' ↦ ?_, hR''⟩
  -- The next piece.
  obtain ⟨hx₂, hy₂, hle₂, -, -⟩ := hxy (i + 1) hi'
  obtain ⟨⟨hxb₂, hxyb₂, hCx₂, hCy₂⟩, -⟩ := h' (i + 1) hi'
  have hCx₂' : C < d (x' (i + 1)) (φ (y (i + 1))) := by unfold Btw at hxyb₂; omega
  have h5 := hd.btw_of_le hy hx₂ (hnext hi')
  have h6 := hd.btw_of_le hx hx₂ (hle.trans (hnext hi'))
  obtain ⟨p₂, hp₂, hp₂'⟩ := hφ _ _ _ h6
  obtain ⟨q₂, hq₂, hq₂'⟩ := hφ _ _ _ h5
  have h7 := hd.btw_of_near hyb hp₂ hq₂ hp₂' hq₂' hCy' hCy
  obtain ⟨q₃, hq₃, hq₃'⟩ := hφ _ _ _ (hd.trans_left hy₂ (hd.btw_of_le hx₂ hy₂ hle₂)).1
  have h8 := hd.self (φ (x (i + 1)))
  have h9 := hd.btw_of_near hxb₂ (hd.left _ _) hq₃ (by omega) hq₃' hCx₂ hCx₂'
  obtain ⟨p₄, hp₄, hp₄'⟩ := hφ _ _ _ hx₂
  obtain ⟨q₄, hq₄, hq₄'⟩ := hφ _ _ _ hy₂
  have h10 := hd.btw_of_near hxb₂ hp₄ hq₄ hp₄' hq₄' hCx₂ hCx₂'
  have h11 := hd.btw_of_btw_btw h7 h9 h2 h10
  unfold Btw at h11; omega

omit hd in
/-- Some of the steps of a path along a segment, as pieces. -/
lemma Geod.hasPieces {u : ℕ → V} {n : ℕ} (hu : Geod d u n) (I : Finset ℕ)
    (hI : ∀ i ∈ I, i < n ∧ R (u i) (u (i + 1))) : HasPieces d R (u 0) (u n) I.card := by
  classical
  set e := I.orderEmbOfFin rfl with he
  have hmem (i : Fin I.card) : e i ∈ I := I.orderEmbOfFin_mem rfl i
  refine ⟨fun i ↦ if h : i < I.card then u (e ⟨i, h⟩) else u 0,
    fun i ↦ if h : i < I.card then u (e ⟨i, h⟩ + 1) else u 0, fun i hi ↦ ?_⟩
  have h1 := hI _ (hmem ⟨i, hi⟩)
  have mono (j k : ℕ) (hjk : j ≤ k) (hk : k ≤ n) : d (u 0) (u j) ≤ d (u 0) (u k) := by
    have := hu 0 j k (Nat.zero_le _) hjk hk
    unfold Btw at this; omega
  simp only [hi, dite_true]
  refine ⟨hu _ _ _ (Nat.zero_le _) h1.1.le le_rfl, hu _ _ _ (Nat.zero_le _) h1.1 le_rfl,
    mono _ _ (Nat.le_succ _) h1.1, fun hi' ↦ ?_, h1.2⟩
  simp only [hi', dite_true]
  refine mono _ _ ?_ (hI _ (hmem ⟨i + 1, hi'⟩)).1.le
  exact Nat.succ_le_of_lt (e.strictMono (Fin.mk_lt_mk.mpr (Nat.lt_succ_self i)))

/-- Replace every piece by a subsegment. -/
lemma HasPieces.map' (h : HasPieces d R a b r)
    (hR : ∀ x y, R x y → ∃ x' y', Btw d x x' y ∧ Btw d x' y' y ∧ R' x' y') :
    HasPieces d R' a b r := by
  obtain ⟨x, y, hxy⟩ := h
  have hex (i : ℕ) : ∃ x' y', i < r → Btw d (x i) x' (y i) ∧ Btw d x' y' (y i) ∧ R' x' y' := by
    by_cases hi : i < r
    · obtain ⟨x', y', h⟩ := hR _ _ (hxy i hi).2.2.2.2
      exact ⟨x', y', fun _ ↦ h⟩
    · exact ⟨a, a, fun h ↦ absurd h hi⟩
  choose x' y' h' using hex
  have key (i : ℕ) (hi : i < r) : Btw d a (x' i) b ∧ Btw d a (y' i) b ∧ d a (x i) ≤ d a (x' i) ∧
      d a (x' i) ≤ d a (y' i) ∧ d a (y' i) ≤ d a (y i) := by
    obtain ⟨hx, hy, hle, -, -⟩ := hxy i hi
    obtain ⟨h1, h2, -⟩ := h' i hi
    have h3 := hd.btw_of_le hx hy hle
    have h4 := hd.trans_right h3 h1
    have h5 := hd.trans_right h4.2 h2
    refine ⟨(hd.trans_left hy h4.2).2, (hd.trans_left hy h5.2).2, ?_, ?_, ?_⟩
    · have := h4.1; unfold Btw at this; omega
    · have := h5.1; unfold Btw at this; omega
    · have := h5.2; unfold Btw at this; omega
  refine ⟨x', y', fun i hi ↦ ⟨(key i hi).1, (key i hi).2.1, (key i hi).2.2.2.1, fun hi' ↦ ?_,
    (h' i hi).2.2⟩⟩
  exact (key i hi).2.2.2.2.trans (((hxy i hi).2.2.2.1 hi').trans (key _ hi').2.2.1)

omit hd in
/-- The pieces with property `P` or `Q` contain half as many with only one of the properties. -/
lemma HasPieces.or {P Q : V → V → Prop} (h : HasPieces d (fun x y ↦ P x y ∨ Q x y) a b r) :
    ∃ r', r ≤ 2 * r' ∧ (HasPieces d P a b r' ∨ HasPieces d Q a b r') := by
  classical
  obtain ⟨x, y, hxy⟩ := h
  have mono (i j : ℕ) (hij : i < j) (hj : j < r) : d a (y i) ≤ d a (x j) := by
    induction j, hij using Nat.le_induction with
    | base => exact (hxy i (by omega)).2.2.2.1 hj
    | succ j hij ih =>
      have h1 := hxy j (by omega)
      exact (ih (by omega)).trans (h1.2.2.1.trans (h1.2.2.2.1 hj))
  have sub (T : V → V → Prop) (I : Finset ℕ) (hI : ∀ i ∈ I, i < r ∧ T (x i) (y i)) :
      HasPieces d T a b I.card := by
    set e := I.orderEmbOfFin rfl with he
    have hmem (i : Fin I.card) : e i ∈ I := I.orderEmbOfFin_mem rfl i
    refine ⟨fun i ↦ if h : i < I.card then x (e ⟨i, h⟩) else a,
      fun i ↦ if h : i < I.card then y (e ⟨i, h⟩) else a, fun i hi ↦ ?_⟩
    have h1 := hI _ (hmem ⟨i, hi⟩)
    simp only [hi, dite_true]
    refine ⟨(hxy _ h1.1).1, (hxy _ h1.1).2.1, (hxy _ h1.1).2.2.1, fun hi' ↦ ?_, h1.2⟩
    simp only [hi', dite_true]
    exact mono _ _ (e.strictMono (Fin.mk_lt_mk.mpr (Nat.lt_succ_self i)))
      (hI _ (hmem ⟨i + 1, hi'⟩)).1
  set I := (Finset.range r).filter fun i ↦ P (x i) (y i) with hI
  set J := (Finset.range r).filter fun i ↦ ¬P (x i) (y i) with hJ
  have hIJ : I.card + J.card = r :=
    (Finset.card_filter_add_card_filter_not _).trans (Finset.card_range r)
  have h1 := sub P I fun i hi ↦ by
    simpa [hI] using hi
  have h2 := sub Q J fun i hi ↦ by
    obtain ⟨hi, hi'⟩ := Finset.mem_filter.mp hi
    exact ⟨Finset.mem_range.mp hi, (hxy i (Finset.mem_range.mp hi)).2.2.2.2.resolve_left hi'⟩
  rcases le_total I.card J.card with h | h
  · exact ⟨J.card, by omega, .inr h2⟩
  · exact ⟨I.card, by omega, .inl h1⟩

/-- Under `φ`, pieces of level `t` contain pieces of level `t + 1`, also after cutting their
ends. A piece of level `t` has length at least `2 ^ t`. -/
structure Grows (d : V → V → ℕ) (φ : V → V) (C : ℕ) (Q : ℕ → V → V → Prop) : Prop where
  exists_inner t x y : Q t x y → ∃ x' y', Inner d C (φ x) (φ y) x' y' ∧ Q (t + 1) x' y'
  pow_le t x y : Q t x y → 2 ^ t ≤ d x y

omit hd in
lemma Grows.or {C : ℕ} {P Q : ℕ → V → V → Prop} (hP : Grows d φ C P) (hQ : Grows d φ C Q) :
    Grows d φ C fun t x y ↦ P t x y ∨ Q t x y where
  exists_inner t x y h := by
    rcases h with h | h
    · obtain ⟨x', y', h1, h2⟩ := hP.exists_inner t x y h
      exact ⟨x', y', h1, .inl h2⟩
    · obtain ⟨x', y', h1, h2⟩ := hQ.exists_inner t x y h
      exact ⟨x', y', h1, .inr h2⟩
  pow_le t x y h := h.elim (hP.pow_le t x y) (hQ.pow_le t x y)

/-- Growing pieces make the images of a segment grow exponentially. -/
theorem HasPieces.pow_le {C : ℕ} {Q : ℕ → V → V → Prop} (hφ : Cancels d φ C) (hQ : Grows d φ C Q)
    (h : HasPieces d (Q 0) a b r) (t : ℕ) : r * 2 ^ t ≤ d (φ^[t] a) (φ^[t] b) := by
  have key : HasPieces d (Q t) (φ^[t] a) (φ^[t] b) r := by
    induction t with
    | zero => exact h
    | succ t ih =>
      rw [Function.iterate_succ_apply', Function.iterate_succ_apply']
      exact ih.map hd hφ fun x y ↦ hQ.exists_inner t x y
  exact key.mul_le hd fun x y ↦ hQ.pow_le t x y

/-- An equivariant map to a metric space with an isometric action is Lipschitz. -/
lemma exists_lipschitz_map (hF : IsTreeAction F d) {G W : Type*} [Group G] [MulAction G W]
    {d' : W → W → ℕ} (h0 : ∀ x, d' x x = 0) (ht : ∀ x y z, d' x z ≤ d' x y + d' y z)
    (hs : ∀ (γ : G) x y, d' (γ • x) (γ • y) = d' x y) {β : F → G} {φ : V → W}
    (hφ : ∀ (γ : F) x, φ (γ • x) = β γ • φ x) : ∃ K, ∀ x y, d' (φ x) (φ y) ≤ K * d x y := by
  obtain ⟨T, hT, hT'⟩ := exists_finite_triples hd hF 1
  obtain ⟨K, hK⟩ := (hT.image fun p ↦ d' (φ p.1) (φ p.2.1)).bddAbove
  refine ⟨K, hd.le_mul_of_step h0 ht φ fun u v huv ↦ ?_⟩
  obtain ⟨γ, hγ⟩ := hT' u v v huv.le (by simp [hd.self])
  have := hK ⟨_, hγ, rfl⟩
  simpa only [hφ, hs] using this

lemma exists_lipschitz (hF : IsTreeAction F d) {β : MulAut F}
    (hφ : ∀ (γ : F) x, φ (γ • x) = β γ • φ x) : ∃ K, ∀ x y, d (φ x) (φ y) ≤ K * d x y :=
  exists_lipschitz_map hd hF hd.self hd.triangle hF.dist_smul hφ

/-- An equivariant map with an equivariant map in the other direction has bounded cancellation. -/
theorem exists_cancels (hF : IsTreeAction F d) {β : MulAut F}
    (hφ : ∀ (γ : F) x, φ (γ • x) = β γ • φ x) (hψ : ∀ (γ : F) x, ψ (γ • x) = β⁻¹ γ • ψ x) :
    ∃ C, Cancels d φ C := by
  obtain ⟨K₁, hK₁⟩ := exists_lipschitz hd hF hφ
  obtain ⟨K₂, hK₂⟩ := exists_lipschitz hd hF hψ
  obtain ⟨S, hS, hS'⟩ := hF.exists_finite
  obtain ⟨κ, hκ⟩ := (hS.image fun x ↦ d x (ψ (φ x))).bddAbove
  have hgh (x : V) : d x (ψ (φ x)) ≤ κ := by
    obtain ⟨γ, hγ⟩ := hS' x
    have := hκ ⟨_, hγ, rfl⟩
    simpa only [hφ, hψ, MulAut.inv_apply_self, hF.dist_smul] using this
  exact ⟨_, fun a b c hb ↦ hd.exists_btw_near
    (fun x y ↦ (hK₁ x y).trans (Nat.mul_le_mul_right _ (le_max_left K₁ K₂)))
    (fun x y ↦ (hK₂ x y).trans (Nat.mul_le_mul_right _ (le_max_right K₁ K₂))) hgh hb⟩

end

end Gersten.Brinkmann
