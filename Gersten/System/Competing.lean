module

public import Gersten.System.Failure
public import Gersten.System.Resident
public import Gersten.Tree.Axis

/-!
# A competing window along a segment of the path stabilizer

This file proves the second half of `exp:finite-failure`, in the form needed for periodic lines. Let
a line follow a long segment of the path stabilizer `M` and have a window different from the
prescribed one. Then most of the segment lies on the axis of an element of `M` that fixes the other
window and has bounded translation length. The paper reads the segment in a fiber product of two
finite graphs. We count windows instead.
-/

public section

open scoped Pointwise

namespace Gersten

variable {ι G : Type*} [Finite ι] [DecidableEq ι] [Group G] {f : FreeGroup ι →* G} {t : G}
  {height : G →* Multiplicative ℤ} {μ : Current ι} {E : ℤ → G ⧸ f.range} {l r : ℕ}

open Flow

omit [Finite ι] [DecidableEq ι] in
lemma windowStab_congr {l r : ℕ} {E E' : ℤ → G ⧸ f.range}
    (h : ∀ s ∈ Set.Icc (-l : ℤ) r, E s = E' s) : windowStab l r E = windowStab l r E' := by
  ext x
  exact forall₂_congr fun s hs ↦ by rw [h s hs]

/-- Finitely many windows cover all windows whose hull meets a given ball. -/
lemma IsSystem.exists_finset_window_near (hS : IsSystem f t height) (l r D : ℕ) :
    ∃ T : Finset (ℤ → G ⧸ f.range), ∀ E p, IsWindowOf t l r E p → Near D p 1 →
      ∃ E' ∈ T, ∀ s ∈ Set.Icc (-l : ℤ) r, E s = E' s := by
  classical
  choose T hT using hS.exists_finset_window l r
  refine ⟨(finite_setOf_len_le 1 D).toFinset.biUnion T, fun E p hE ⟨w, hw, h⟩ ↦ ?_⟩
  obtain ⟨E', hE', h'⟩ := hT w E hE.isWindow hE.not_isCyclic
    ⟨p.1, hE.fst_mem, p.2, hE.snd_mem, hw⟩
  exact ⟨E', Finset.mem_biUnion.mpr ⟨w, by simpa using h, hE'⟩, h'⟩


variable {k : ℕ} {a : FreeGroup (Fin k) →* FreeGroup ι}

/-- Near each end of the segment, some element of `M` fixes the window and has its axis nearby. -/
private lemma IsSystem.exists_near_axis (hS : IsSystem f t height) (ha : Function.Injective a)
    (l r Q : ℕ) : ∃ V D C : ℕ, ∀ x y (E' : ℤ → G ⧸ f.range) p, IsWindowOf t l r E' p → Near Q p (a x) →
      Near Q p (a y) → C ≤ len x y → ∃ c, c ≠ 1 ∧ a c ∈ windowStab l r E' ∧
        (∃ u, len u (c * u) ≤ V) ∧ ∀ r' s', IsAxis c r' s' → Near D (r', s') x := by
  classical
  obtain ⟨Q₀, hQ₀⟩ := exists_trim ha
  obtain ⟨R, hR⟩ := hQ₀ Q
  obtain ⟨T, hT⟩ := hS.exists_finset_window_near l r Q₀
  -- The axes of the elements of bounded length are at bounded distance from `1`.
  have hB : ∃ D, ∀ b : FreeGroup (Fin k), len 1 b ≤ T.card → ∀ r' s', IsAxis b r' s' →
      Near D (r', s') 1 := by
    have h1 (b : FreeGroup (Fin k)) : ∃ D, ∀ r' s', IsAxis b r' s' → Near D (r', s') 1 := by
      by_cases hb : b = 1
      · exact ⟨0, fun r' s' h ↦ absurd hb h.ne_one⟩
      obtain ⟨r₀, s₀, h₀⟩ := exists_isAxis hb
      obtain ⟨o, ho⟩ := h₀.nonempty
      refine ⟨len 1 o, fun r' s' h ↦ ⟨o, ?_, le_rfl⟩⟩
      rcases h.eq_or_eq h₀ with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · exact ho
      · rwa [hull_comm]
    choose D hD using h1
    have hfin := finite_setOf_len_le (1 : FreeGroup (Fin k)) T.card
    refine ⟨hfin.toFinset.sup D, fun b hb r' s' h ↦ (hD b r' s' h).mono ?_⟩
    exact Finset.le_sup (by simpa using hb)
  obtain ⟨D, hD⟩ := hB
  refine ⟨T.card, R + T.card + D, 2 * R + T.card, fun x y E' p hE' hx hy hC ↦ ?_⟩
  obtain ⟨x', y', hx', hy', e1, e2, e3, e4, e5⟩ := exists_shorten x y (R := R) (by omega)
  let u (i : ℕ) := ray (ofVertex y') x' i
  have hu i (hi : i ≤ T.card) : len x' (u i) = i ∧ u i ∈ hull (ofVertex x') (ofVertex y') := by
    refine len_ray_and_mem_hull fun m hm h0 ↦ ?_
    rw [ofVertex_apply, dir_eq_none] at h0
    have := h0 ▸ len_ray_le (ofVertex y') x' m
    omega
  have hnear i (hi : i ≤ T.card) : Near Q₀ ((a (u i))⁻¹ • p) 1 := by
    obtain ⟨h1, h2⟩ := hu i hi
    have h3 : u i ∈ hull (ofVertex x) (ofVertex y) :=
      mem_hull_of_between hx' hy' (mem_hull_ofVertex.mp h2)
    have h4 := mem_hull_ofVertex.mp h2
    have h5 := mem_hull_ofVertex.mp h3
    have h6 := len_triangle x (u i) y'
    have h7 := len_triangle y y' (u i)
    have h8 := len_triangle x x' (u i)
    have h9 := len_triangle (u i) y' y
    rw [len_comm y (u i)] at h7
    rw [len_comm y' y] at h9
    rw [← inv_mul_cancel (a (u i)), near_smul]
    refine hR p x y (u i) h3 ?_ ?_ hx hy
    · have := len_triangle x' (u i) y
      have := mem_hull_ofVertex.mp hx'
      have := len_triangle x (u i) x'
      omega
    · rw [len_comm]
      have := mem_hull_ofVertex.mp hy'
      rw [len_comm y' y] at this
      have := len_triangle x' y' y
      have := len_triangle x' (u i) y
      have := mem_hull_ofVertex.mp hx'
      rw [len_comm y' y] at *
      omega
  -- Two of the first vertices see the same window.
  choose! w hwT hw using fun i (hi : i ≤ T.card) ↦
    hT _ _ (hE'.smul (a (u i))⁻¹) (hnear i hi)
  obtain ⟨i, hi, j, hj, hij, hwij⟩ := Finset.exists_ne_map_eq_of_card_lt_of_maps_to
    (s := Finset.range (T.card + 1)) (t := T) (f := w) (by simp)
    fun i hi ↦ hwT i (Finset.mem_range_succ_iff.mp hi)
  rw [Finset.mem_range_succ_iff] at hi hj
  wlog hlt : i < j generalizing i j
  · exact this j hj i hi hij.symm hwij.symm (by omega)
  have hlen : len (u i) (u j) ≤ T.card := by
    have : u j = ray (ofVertex y') (u i) (j - i) := by
      rw [← ray_add, Nat.add_sub_of_le hlt.le]
    rw [this]
    exact (len_ray_le _ _ _).trans (by omega)
  refine ⟨u j * (u i)⁻¹, ?_, fun s hs ↦ ?_, ⟨u i, by simpa using hlen⟩, fun r' s' h ↦ ?_⟩
  · rw [Ne, mul_inv_eq_one]
    intro h
    have := (hu i hi).1
    have := (hu j hj).1
    rw [h] at this
    omega
  · have h1 := (hw i hi s hs).trans ((congrFun hwij s).trans (hw j hj s hs).symm)
    simp only [Pi.smul_apply, map_inv] at h1
    rw [map_mul, map_mul, map_inv, map_inv, mul_smul, h1, smul_inv_smul]
  · have h1 := hD ((u i)⁻¹ * u j) (by rwa [← len_mul_left (u i), mul_one, mul_inv_cancel_left])
      ((u i)⁻¹ • r') ((u i)⁻¹ • s') (by simpa [mul_assoc] using h.smul (u i)⁻¹)
    have h2 : Near D (r', s') (u i) := by
      rw [← near_smul (g := (u i)⁻¹)]
      simpa using h1
    obtain ⟨o, ho, h3⟩ := h2
    refine ⟨o, ho, ?_⟩
    have := len_triangle x x' (u i)
    have := len_triangle x (u i) o
    have := (hu i hi).1
    omega

/-- Most of the segment from `x` to `y` lies on the axis of an element `e` that fixes the other
window. Its translation length is at most `V`, so the number `m` of periods in the segment is
large. -/
lemma IsSystem.exists_competing_axis (hS : IsSystem f t height) (hE : IsWindow f t l r E)
    (ha : Function.Injective a) (haE : a.range ≤ windowStab l r E) (Q : ℕ) :
    ∃ V C : ℕ, ∀ x y (E' : ℤ → G ⧸ f.range) p, IsWindowOf t l r E' p → (∃ s ∈ Set.Icc (-l : ℤ) r, E' s ≠ E s) →
      Near Q p (a x) → Near Q p (a y) → C ≤ len x y →
        ∃ e r' s' o m, IsAxis e r' s' ∧ a e ∈ windowStab l r E' ∧ o ∈ hull r' s' ∧
          o ∈ hull (ofVertex x) (ofVertex y) ∧ e ^ m * o ∈ hull (ofVertex x) (ofVertex y) ∧
            len x y ≤ V * m + C := by
  obtain ⟨V, D, C, h⟩ := hS.exists_near_axis ha l r Q
  refine ⟨V, C + V + 2 * (D + 1), fun x y E' p hE' hne hx hy hC ↦ ?_⟩
  obtain ⟨c, hc, hcE, ⟨u, hu⟩, hcx⟩ := h x y E' p hE' hx hy (by omega)
  obtain ⟨c', hc', hcE', -, hcy⟩ := h y x E' p hE' hy hx (by rw [len_comm]; omega)
  -- Both elements are powers of one element `e`.
  let K := (windowStab l r E' ⊓ windowStab l r E).comap a
  have hK : IsCyclic K := by
    have := hS.isCyclic_inf hE'.isWindow hE hne
    let g : K →* ↥(windowStab l r E' ⊓ windowStab l r E) :=
      (a.comp K.subtype).codRestrict _ fun x ↦ x.2
    exact isCyclic_of_injective g ((MonoidHom.injective_codRestrict _ _ _).mpr
      (ha.comp K.subtype_injective))
  obtain ⟨⟨e, heK⟩, he⟩ := IsCyclic.exists_generator (α := K)
  obtain ⟨i, hi⟩ := he ⟨c, hcE, haE ⟨c, rfl⟩⟩
  obtain ⟨j, hj⟩ := he ⟨c', hcE', haE ⟨c', rfl⟩⟩
  replace hi : e ^ i = c := congrArg Subtype.val hi
  replace hj : e ^ j = c' := congrArg Subtype.val hj
  have he1 : e ≠ 1 := by
    rintro rfl
    exact hc (by rw [← hi, one_zpow])
  obtain ⟨r', s', hax⟩ := exists_isAxis he1
  have nx := hcx r' s' (hi ▸ hax.zpow (hi ▸ hc))
  have ny := hcy r' s' (hj ▸ hax.zpow (hj ▸ hc'))
  obtain ⟨x', y', hx', hy', e1, e2, e3, e4, e5⟩ := exists_shorten x y (R := D + 1) (by omega)
  have mx := mem_hull_of_near nx ny hx' (by omega) (by omega)
  have my := mem_hull_of_near nx ny hy' (by omega) (by omega)
  -- Choose the end of the axis in the direction of `y'`.
  obtain ⟨r', s', hax, mx, my⟩ : ∃ r' s', IsAxis e r' s' ∧ x' ∈ hull r' s' ∧
      y' ∈ hull (ofVertex x') r' := by
    rcases mem_hull_ofVertex_or (x := x') my with h | h
    · exact ⟨r', s', hax, mx, h⟩
    · exact ⟨s', r', hax.symm, hull_comm _ _ ▸ mx, h⟩
  obtain ⟨d, hd, hray, -, hle⟩ := hax.exists_length
  have hdV : d ≤ V := by
    have h0 : 1 ≤ i.natAbs := Nat.one_le_iff_ne_zero.mpr fun h ↦ hc (by
      rw [← hi, Int.natAbs_eq_zero.mp h, zpow_zero])
    have h1 := hle u i.natAbs
    have h2 : len u (e ^ i.natAbs * u) = len u (c * u) := by
      rw [← hi]
      rcases i.natAbs_eq with h | h
      · conv_rhs => rw [h, zpow_natCast]
      · conv_rhs => rw [h, zpow_neg, zpow_natCast, ← len_mul_left (e ^ i.natAbs),
          mul_inv_cancel_left, len_comm]
    have := Nat.le_mul_of_pos_left d h0
    omega
  obtain ⟨w, hw, hwray⟩ := hray x' mx
  set L := len x' y'
  have hyray : ray r' x' L = y' := ray_len_of_mem_hull my
  have hmL : L / d * d ≤ L := Nat.div_mul_le_self _ _
  have hwm : w ^ (L / d) * x' ∈ hull (ofVertex x') (ofVertex y') := by
    rw [hwray, mem_hull_ofVertex, hax.left.len_ray]
    have : y' = ray r' (ray r' x' (L / d * d)) (L - L / d * d) := by
      rw [← ray_add, Nat.add_sub_of_le hmL, hyray]
    conv_lhs => rw [this, hax.left.len_ray]
    omega
  refine ⟨w, r', s', x', L / d, ?_, ?_, mx, hx',
    mem_hull_of_between hx' hy' (mem_hull_ofVertex.mp hwm), ?_⟩
  · rcases hw with rfl | rfl
    exacts [hax, hax.inv]
  · have : a e ∈ windowStab l r E' := heK.1
    rcases hw with rfl | rfl
    exacts [this, by rw [map_inv]; exact inv_mem this]
  · have h1 : L < (L / d + 1) * d := by
      have := Nat.div_add_mod L d
      have := Nat.mod_lt L hd
      rw [add_mul, one_mul, mul_comm (L / d)]
      omega
    have h2 : (L / d + 1) * d ≤ V * (L / d + 1) := by rw [mul_comm]; exact Nat.mul_le_mul_right _ hdV
    rw [mul_add, mul_one] at h2
    omega

end Gersten
