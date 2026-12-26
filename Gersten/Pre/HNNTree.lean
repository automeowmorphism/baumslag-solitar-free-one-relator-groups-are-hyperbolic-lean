module

public import Mathlib.GroupTheory.HNNExtension
import TauCeti.GroupTheory.HNNExtension.Basic

/-!
# The Bass–Serre tree of an HNN extension

The vertices of the Bass–Serre tree of an HNN extension of `H` are the cosets `xH`. We do not build
the tree. We only construct its distance function, as a function of two group elements, and prove
the properties that we need from Britton's lemma.
-/

public section

open HNNExtension HNNExtension.NormalWord

namespace Gersten

/-- `d x y` behaves like the distance from `x • v` to `y • v`, where `v` is a vertex with
stabilizer `V` in a tree on which `G` acts without inversions. -/
structure IsTreeDist {G : Type*} [Group G] (V : Subgroup G) (d : G → G → ℕ) : Prop where
  mul_left : ∀ g x y, d (g * x) (g * y) = d x y
  eq_zero_iff : ∀ x, d 1 x = 0 ↔ x ∈ V
  comm : ∀ x y, d x y = d y x
  four_point : ∀ x y z w, d x y + d z w ≤ max (d x z + d y w) (d x w + d y z)
  exists_between : ∀ x y, ∀ k ≤ d x y, ∃ z, d x z = k ∧ d z y = d x y - k
  /-- There are no inversions. -/
  mul_self : ∀ x, d 1 x = 1 → d 1 (x * x) = 2

variable {H : Type*} [Group H] {A B : Subgroup H} (φ : A ≃* B)

private lemma exists_word (x : HNNExtension H A B φ) : ∃ w : ReducedWord H A B, w.prod φ = x := by
  obtain ⟨T⟩ := TransversalPair.nonempty H A B
  exact ⟨(x • (empty : NormalWord T)).toReducedWord, by simp⟩

/-- The number of letters `t` and `t⁻¹` in a reduced word for `x`. -/
private noncomputable def len (x : HNNExtension H A B φ) : ℕ :=
  (exists_word φ x).choose.toList.length

private lemma len_prod (w : ReducedWord H A B) : len φ (w.prod φ) = w.toList.length := by
  have h := (ReducedWord.map_fst_eq_and_of_prod_eq φ (exists_word φ (w.prod φ)).choose_spec).1
  simpa [len] using congrArg List.length h

private lemma prod_cons' (h : H) (u : ℤˣ) (k : H) (l : List (ℤˣ × H)) (hl) (hl') :
    (⟨h, (u, k) :: l, hl⟩ : ReducedWord H A B).prod φ =
      of h * t ^ (u : ℤ) * (⟨k, l, hl'⟩ : ReducedWord H A B).prod φ := by
  simp [ReducedWord.prod, mul_assoc]

/-- If two reduced words leave the base vertex along different edges, then there is no cancellation
in the product of the inverse of the first one and the second one. -/
private lemma len_inv_mul (l : List (ℤˣ × H)) (h : H) (hl) (w : ReducedWord H A B)
    (hw : ∀ a ∈ l.head?, ∀ b ∈ w.toList.head?, a.1 = b.1 → h⁻¹ * w.head ∉ toSubgroup A B (-a.1)) :
    len φ (((⟨h, l, hl⟩ : ReducedWord H A B).prod φ)⁻¹ * w.prod φ) =
      l.length + w.toList.length := by
  induction l generalizing h w with
  | nil =>
    have : ((⟨h, [], hl⟩ : ReducedWord H A B).prod φ)⁻¹ * w.prod φ =
        (⟨h⁻¹ * w.head, w.toList, w.chain⟩ : ReducedWord H A B).prod φ := by
      simp [ReducedWord.prod, mul_assoc]
    rw [this, len_prod]
    simp
  | cons a l ih =>
    obtain ⟨u, k⟩ := a
    have hl' := (List.isChain_cons.mp hl).2
    let w' : ReducedWord H A B := ⟨1, (-u, h⁻¹ * w.head) :: w.toList, by
      refine List.isChain_cons.mpr ⟨fun b hb hmem ↦ ?_, w.chain⟩
      by_contra hne
      refine hw (u, k) (by simp) b hb ?_ hmem
      rcases Int.units_eq_one_or u with rfl | rfl <;>
        rcases Int.units_eq_one_or b.1 with h | h <;> simp_all⟩
    have : ((⟨h, (u, k) :: l, hl⟩ : ReducedWord H A B).prod φ)⁻¹ * w.prod φ =
        ((⟨k, l, hl'⟩ : ReducedWord H A B).prod φ)⁻¹ * w'.prod φ := by
      rw [prod_cons' φ h u k l hl hl']
      simp [w', ReducedWord.prod, mul_assoc]
    rw [this, ih k hl' w' ?_]
    · simp [w']
      omega
    · intro a ha b hb hab hmem
      obtain rfl : (-u, h⁻¹ * w.head) = b := by simpa [w'] using hb
      have := (List.isChain_cons.mp hl).1 a ha
      simp only [hab, neg_neg, w', mul_one, inv_mem_iff] at hmem this
      have := this hmem
      rcases Int.units_eq_one_or u with rfl | rfl <;> simp at this

/-- The first edge from the base vertex to the vertex of `w` is the one given by `h` and `u`. -/
private lemma len_edge_inv_mul_iff (h : H) (u : ℤˣ) (w : ReducedWord H A B) :
    len φ ((of h * t ^ (u : ℤ))⁻¹ * w.prod φ) + 1 = len φ (w.prod φ) ↔
      ∃ b ∈ w.toList.head?, u = b.1 ∧ h⁻¹ * w.head ∈ toSubgroup A B (-u) := by
  constructor
  · intro hs
    by_contra! hne
    have := len_inv_mul φ [(u, 1)] h (List.isChain_singleton _) w fun a ha b hb hab ↦ by
      obtain rfl : (u, 1) = a := by simpa using ha
      exact hne b hb hab
    rw [len_prod] at hs
    simp only [ReducedWord.prod, List.map_cons, map_one, mul_one, List.map_nil, List.prod_cons,
      List.prod_nil, List.length_singleton] at this hs
    omega
  · obtain ⟨k, l, hl⟩ := w
    rintro ⟨⟨u, m⟩, hb, rfl, hmem⟩
    cases l with
    | nil => simp at hb
    | cons b l =>
    obtain rfl : b = (u, m) := by simpa using hb
    obtain ⟨c, -, hc⟩ := exists_t_zpow_conj_eq_of (φ := φ) u hmem
    have : (of h * t ^ (u : ℤ))⁻¹ * (⟨k, (u, m) :: l, hl⟩ : ReducedWord H A B).prod φ =
        (⟨c * m, l, (List.isChain_cons.mp hl).2⟩ : ReducedWord H A B).prod φ := by
      simp only [ReducedWord.prod, List.map_cons, List.prod_cons, map_mul, ← hc, map_inv]
      group
    rw [this, len_prod, len_prod]
    simp

private lemma len_eq_zero_iff (x : HNNExtension H A B φ) :
    len φ x = 0 ↔ x ∈ (of : H →* HNNExtension H A B φ).range := by
  obtain ⟨w, rfl⟩ := exists_word φ x
  rw [len_prod, List.length_eq_zero_iff]
  refine ⟨fun h ↦ ⟨w.head, by simp [ReducedWord.prod, h]⟩,
    ReducedWord.toList_eq_nil_of_mem_of_range φ w⟩

/-- `s` moves the base vertex to the first vertex on the way to the vertex of `x`. -/
private def IsFirst (s x : HNNExtension H A B φ) : Prop :=
  (∃ (h : H) (u : ℤˣ), s = of h * t ^ (u : ℤ)) ∧ len φ (s⁻¹ * x) + 1 = len φ x

private lemma exists_isFirst {x : HNNExtension H A B φ} (hx : len φ x ≠ 0) :
    ∃ s, IsFirst φ s x := by
  obtain ⟨w, rfl⟩ := exists_word φ x
  rw [len_prod] at hx
  obtain ⟨b, hb⟩ : ∃ b, b ∈ w.toList.head? := by
    cases h : w.toList <;> simp_all
  exact ⟨_, ⟨w.head, b.1, rfl⟩, (len_edge_inv_mul_iff φ _ _ w).mpr ⟨b, hb, rfl, by simp⟩⟩

private lemma len_inv_mul_of_not_isFirst {s x y : HNNExtension H A B φ} (hx : IsFirst φ s x)
    (hy : ¬IsFirst φ s y) : len φ (x⁻¹ * y) = len φ x + len φ y := by
  obtain ⟨⟨h, u, rfl⟩, hx⟩ := hx
  replace hy := fun hy' ↦ hy ⟨⟨h, u, rfl⟩, hy'⟩
  obtain ⟨⟨k, l, hl⟩, rfl⟩ := exists_word φ x
  obtain ⟨w, rfl⟩ := exists_word φ y
  rw [len_edge_inv_mul_iff] at hx hy
  obtain ⟨b, hb, rfl, hbm⟩ := hx
  rw [len_inv_mul, len_prod, len_prod]
  intro a ha c hc hac hmem
  obtain rfl : a = b := Option.mem_unique ha hb
  refine hy ⟨c, hc, hac, ?_⟩
  have := mul_mem hbm hmem
  simpa [mul_assoc] using this

private lemma len_one : len φ (1 : HNNExtension H A B φ) = 0 :=
  (len_eq_zero_iff φ 1).mpr (one_mem _)

private lemma len_inv (x : HNNExtension H A B φ) : len φ x⁻¹ = len φ x := by
  by_cases hx : len φ x = 0
  · rw [hx, len_eq_zero_iff]
    exact inv_mem ((len_eq_zero_iff φ x).mp hx)
  · obtain ⟨s, hs⟩ := exists_isFirst φ hx
    have := len_inv_mul_of_not_isFirst φ (y := 1) hs fun h ↦ by simpa [len_one] using h.2
    simpa [len_one] using this

private lemma len_inv_mul_comm (x y : HNNExtension H A B φ) :
    len φ (x⁻¹ * y) = len φ (y⁻¹ * x) := by
  rw [← len_inv]
  simp

private lemma len_inv_mul_le (x y : HNNExtension H A B φ) :
    len φ (x⁻¹ * y) ≤ len φ x + len φ y := by
  induction hn : len φ x generalizing x y with
  | zero =>
    by_cases hy : len φ y = 0
    · rw [(len_eq_zero_iff φ _).mpr (mul_mem (inv_mem ((len_eq_zero_iff φ x).mp hn))
        ((len_eq_zero_iff φ y).mp hy))]
      omega
    · obtain ⟨s, hs⟩ := exists_isFirst φ hy
      rw [len_inv_mul_comm, len_inv_mul_of_not_isFirst φ hs fun h ↦ by have := h.2; omega]
      omega
  | succ n ih =>
    obtain ⟨s, hs⟩ := exists_isFirst φ (x := x) (by omega)
    by_cases hy : IsFirst φ s y
    · have := ih (s⁻¹ * x) (s⁻¹ * y) (by have := hs.2; omega)
      have := hy.2
      simp only [mul_inv_rev, inv_inv, mul_assoc, mul_inv_cancel_left] at *
      omega
    · rw [len_inv_mul_of_not_isFirst φ hs hy, hn]

private lemma len_four_point (x y z : HNNExtension H A B φ) :
    len φ (x⁻¹ * y) + len φ z ≤
      max (len φ (z⁻¹ * x) + len φ y) (len φ x + len φ (z⁻¹ * y)) := by
  induction hn : len φ z generalizing x y z with
  | zero =>
    have := len_inv_mul_le φ x y
    have h := len_inv_mul_le φ z⁻¹ (z⁻¹ * y)
    rw [inv_inv, mul_inv_cancel_left, len_inv] at h
    omega
  | succ n ih =>
    obtain ⟨s, hs⟩ := exists_isFirst φ (x := z) (by omega)
    have := len_inv_mul_le φ x y
    by_cases hx : IsFirst φ s x
    · by_cases hy : IsFirst φ s y
      · have h := ih (s⁻¹ * x) (s⁻¹ * y) (s⁻¹ * z) (by have := hs.2; omega)
        have := hx.2
        have := hy.2
        simp only [mul_inv_rev, inv_inv, mul_assoc, mul_inv_cancel_left] at *
        omega
      · rw [len_inv_mul_of_not_isFirst φ hs hy]
        omega
    · rw [len_inv_mul_of_not_isFirst φ hs hx]
      omega

private lemma exists_len_between (x : HNNExtension H A B φ) (k : ℕ) (hk : k ≤ len φ x) :
    ∃ z, len φ z = k ∧ len φ (z⁻¹ * x) = len φ x - k := by
  induction k generalizing x with
  | zero => exact ⟨1, len_one φ, by simp⟩
  | succ k ih =>
    obtain ⟨s, hs⟩ := exists_isFirst φ (x := x) (by omega)
    have hs₂ := hs.2
    obtain ⟨z, hz, hzx⟩ := ih (s⁻¹ * x) (by omega)
    have h₁ : len φ s ≤ 1 := by
      obtain ⟨h, u, rfl⟩ := hs.1
      have := len_prod φ ⟨h, [(u, 1)], List.isChain_singleton _⟩
      simp only [ReducedWord.prod, List.map_cons, map_one, mul_one, List.map_nil, List.prod_cons,
        List.prod_nil, List.length_singleton] at this
      omega
    have h₂ := len_inv_mul_le φ s⁻¹ z
    have h₃ := len_inv_mul_le φ (s * z)⁻¹ ((s * z)⁻¹ * x)
    rw [inv_inv, len_inv] at h₂
    rw [inv_inv, mul_inv_cancel_left, len_inv] at h₃
    have h₄ : (s * z)⁻¹ * x = z⁻¹ * (s⁻¹ * x) := by group
    rw [h₄] at h₃
    exact ⟨s * z, by omega, by rw [h₄]; omega⟩

private lemma len_mul_self (x : HNNExtension H A B φ) (hx : len φ x = 1) :
    len φ (x * x) = 2 := by
  obtain ⟨⟨h, l, hl⟩, rfl⟩ := exists_word φ x
  rw [len_prod] at hx
  obtain ⟨⟨u, k⟩, rfl⟩ := List.length_eq_one_iff.mp hx
  have := len_prod φ (⟨h, [(u, k * h), (u, k)], by simp⟩ : ReducedWord H A B)
  simpa [ReducedWord.prod, mul_assoc] using this

/-- The distance function of the Bass–Serre tree of an HNN extension. -/
theorem exists_isTreeDist : ∃ d, IsTreeDist (of : H →* HNNExtension H A B φ).range d := by
  refine ⟨fun x y ↦ len φ (x⁻¹ * y), fun g x y ↦ ?_, fun x ↦ ?_, len_inv_mul_comm φ,
    fun x y z w ↦ ?_, fun x y k hk ↦ ?_, fun x hx ↦ ?_⟩
  · simp [mul_assoc]
  · simpa using len_eq_zero_iff φ x
  · have := len_four_point φ (w⁻¹ * x) (w⁻¹ * y) (w⁻¹ * z)
    simp only [mul_inv_rev, inv_inv, mul_assoc, mul_inv_cancel_left] at this
    rw [len_inv_mul_comm φ z w, len_inv_mul_comm φ x z, len_inv_mul_comm φ y w,
      len_inv_mul_comm φ x w, len_inv_mul_comm φ y z]
    exact this
  · obtain ⟨z, hz, hzx⟩ := exists_len_between φ (x⁻¹ * y) k hk
    refine ⟨x * z, by simpa using hz, ?_⟩
    simpa [mul_assoc] using hzx
  · simpa using len_mul_self φ x (by simpa using hx)

end Gersten
