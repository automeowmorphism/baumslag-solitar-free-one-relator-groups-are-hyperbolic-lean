module

public import Gersten.Tree.Near
public import Gersten.Tree.Rational

/-!
# Axes of elements of a free group
-/

public section

namespace Gersten.Flow

variable {ι κ : Type*} [Finite ι] [DecidableEq ι] [Finite κ] [DecidableEq κ]
  {r s : Flow ι} {x y u z : FreeGroup ι}

/-- The line with ends `r` and `s` is the axis of `z`. -/
structure IsAxis (z : FreeGroup ι) (r s : Flow ι) : Prop where
  ne_one : z ≠ 1
  left : r.IsEnd
  right : s.IsEnd
  ne : r ≠ s
  smul_left : z • r = r
  smul_right : z • s = s

lemma exists_isAxis (hz : z ≠ 1) : ∃ r s, IsAxis z r s := by
  obtain ⟨r, s, hrs, h⟩ := Set.ncard_eq_two.mp (ncard_setOf_smul_eq hz)
  have hr : r ∈ {ξ : Flow ι | ξ.IsEnd ∧ z • ξ = ξ} := h ▸ by simp
  have hs : s ∈ {ξ : Flow ι | ξ.IsEnd ∧ z • ξ = ξ} := h ▸ by simp
  exact ⟨r, s, hz, hr.1, hs.1, hrs, hr.2, hs.2⟩

omit [Finite ι] in
/-- From a vertex of a line, another vertex of the line is seen in the direction of one end. -/
lemma mem_hull_ofVertex_or (hu : u ∈ hull r s) :
    u ∈ hull (ofVertex x) r ∨ u ∈ hull (ofVertex x) s := by
  by_cases hxu : u = x
  · exact .inl (.inl (by simp [hxu]))
  by_contra! hc
  simp only [mem_hull, ofVertex_apply, not_or, not_not] at hc
  rcases hu with h | h
  · exact hxu (dir_eq_none.mp (hc.1.2.trans h))
  · exact h (hc.1.2.symm.trans hc.2.2)

namespace IsAxis

omit [Finite ι] [DecidableEq ι] in
lemma symm (h : IsAxis z r s) : IsAxis z s r :=
  ⟨h.ne_one, h.right, h.left, h.ne.symm, h.smul_right, h.smul_left⟩

omit [Finite ι] [DecidableEq ι] in
lemma inv (h : IsAxis z r s) : IsAxis z⁻¹ r s :=
  ⟨inv_ne_one.mpr h.ne_one, h.left, h.right, h.ne, inv_smul_eq_iff.mpr h.smul_left.symm,
    inv_smul_eq_iff.mpr h.smul_right.symm⟩

omit [Finite ι] [DecidableEq ι] in
lemma smul (h : IsAxis z r s) (g : FreeGroup ι) : IsAxis (g * z * g⁻¹) (g • r) (g • s) := by
  refine ⟨by simpa using h.ne_one, isEnd_smul.mpr h.left, isEnd_smul.mpr h.right,
    fun he ↦ h.ne (smul_left_cancel g he), ?_, ?_⟩
  · rw [smul_smul, inv_mul_cancel_right, mul_smul, h.smul_left]
  · rw [smul_smul, inv_mul_cancel_right, mul_smul, h.smul_right]

lemma map {z : FreeGroup κ} {r s : Flow κ} (h : IsAxis z r s) {θ : FreeGroup κ →* FreeGroup ι}
    (hθ : Function.Injective θ) : IsAxis (θ z) (r.map θ hθ) (s.map θ hθ) := by
  refine ⟨(map_ne_one_iff θ hθ).mpr h.ne_one, (isEnd_map hθ).mpr h.left, (isEnd_map hθ).mpr h.right,
    (map_injective hθ).ne h.ne, ?_, ?_⟩
  · rw [← Flow.map_smul, h.smul_left]
  · rw [← Flow.map_smul, h.smul_right]

/-- The axis is unique up to orientation. -/
lemma eq_or_eq {r' s' : Flow ι} (h : IsAxis z r s) (h' : IsAxis z r' s') :
    (r = r' ∧ s = s') ∨ (r = s' ∧ s = r') := by
  obtain ⟨p, q, -, hS⟩ := Set.ncard_eq_two.mp (ncard_setOf_smul_eq h.ne_one)
  have mem {ξ : Flow ι} (h1 : ξ.IsEnd) (h2 : z • ξ = ξ) : ξ = p ∨ ξ = q := by
    have : ξ ∈ ({p, q} : Set (Flow ι)) := hS ▸ ⟨h1, h2⟩
    simpa using this
  have := h.ne
  have := h'.ne
  rcases mem h.left h.smul_left, mem h.right h.smul_right, mem h'.left h'.smul_left,
    mem h'.right h'.smul_right with ⟨rfl | rfl, rfl | rfl, rfl | rfl, rfl | rfl⟩ <;> simp_all

omit [Finite ι] [DecidableEq ι] in
lemma pow (h : IsAxis z r s) {n : ℕ} (hn : z ^ n ≠ 1) : IsAxis (z ^ n) r s := by
  have fix {ξ : Flow ι} (h : z • ξ = ξ) : z ^ n • ξ = ξ := by
    clear hn
    induction n with
    | zero => simp
    | succ n ih => rw [pow_succ, mul_smul, h, ih]
  exact ⟨hn, h.left, h.right, h.ne, fix h.smul_left, fix h.smul_right⟩

omit [Finite ι] [DecidableEq ι] in
lemma zpow (h : IsAxis z r s) {n : ℤ} (hn : z ^ n ≠ 1) : IsAxis (z ^ n) r s := by
  obtain ⟨n, rfl | rfl⟩ := n.eq_nat_or_neg
  · rw [zpow_natCast] at hn ⊢
    exact h.pow hn
  · rw [zpow_neg, zpow_natCast] at hn ⊢
    exact (h.pow (inv_ne_one.mp hn)).inv

omit [Finite ι] in
lemma nonempty (h : IsAxis z r s) : ∃ x, x ∈ hull r s := by
  by_contra! hc
  exact h.ne (Flow.ext' fun v ↦ by simpa [mem_hull, h.left v] using hc v)

omit [Finite ι] in
/-- `z` or its inverse translates the axis towards `r`. -/
private lemma exists_ray (h : IsAxis z r s) (hx : x ∈ hull r s) :
    ∃ w, (w = z ∨ w = z⁻¹) ∧ ∀ n, w ^ n * x = ray r x (n * len x (z * x)) := by
  have hzx : z * x ∈ hull r s := by
    rw [← h.smul_left, ← h.smul_right, mem_hull_smul]
    simpa using hx
  have key {w : FreeGroup ι} (hw : w • r = r) (h1 : w * x = ray r x (len x (z * x))) n :
      w ^ n * x = ray r x (n * len x (z * x)) := by
    induction n with
    | zero => simp
    | succ n ih =>
      rw [pow_succ', mul_assoc, ih, ← smul_ray, hw, h1, ← ray_add]
      congr 1
      ring
  rcases mem_hull_ofVertex_or (x := x) hzx with h1 | h1
  · exact ⟨z, .inl rfl, key h.smul_left (ray_len_of_mem_hull h1).symm⟩
  · refine ⟨z⁻¹, .inr rfl, key h.inv.smul_left ?_⟩
    have hne : z * x ≠ x := by simpa using h.ne_one
    have h2 : x ∈ hull (ofVertex (z * x)) r := by
      refine .inr fun h2 ↦ ?_
      rw [ofVertex_apply] at h2
      have h3 : dir x (z * x) ≠ s x := h2 ▸ (hx.resolve_left (h.left x))
      rcases h1 with h1 | h1
      · exact hne (dir_eq_none.mp h1)
      · exact h1 (apply_eq_dir hne h3).symm
    have h3 := ray_len_of_mem_hull h2
    rw [inv_mul_eq_iff_eq_mul, ← smul_ray, h.smul_left, len_comm, h3]

omit [Finite ι] in
/-- The translation length `d` of `z`. -/
lemma exists_length (h : IsAxis z r s) : ∃ d ≥ 1,
    (∀ x ∈ hull r s, ∃ w, (w = z ∨ w = z⁻¹) ∧ ∀ n, w ^ n * x = ray r x (n * d)) ∧
      (∀ x ∈ hull r s, ∀ n, len x (z ^ n * x) = n * d) ∧ ∀ y n, n * d ≤ len y (z ^ n * y) := by
  have on {x} (hx : x ∈ hull r s) n : len x (z ^ n * x) = n * len x (z * x) := by
    obtain ⟨w, rfl | rfl, hw⟩ := h.exists_ray hx
    · rw [hw, h.left.len_ray]
    · have := hw n
      rw [← len_mul_left (z⁻¹ ^ n), inv_pow, inv_mul_cancel_left, len_comm, ← inv_pow, hw,
        h.left.len_ray]
  have off {x} (hx : x ∈ hull r s) y n : n * len x (z * x) ≤ len y (z ^ n * y) := by
    have pow m : len y ((z ^ n) ^ m * y) ≤ m * len y (z ^ n * y) := by
      induction m with
      | zero => simp
      | succ m ih =>
        have := len_triangle y ((z ^ n) ^ m * y) ((z ^ n) ^ (m + 1) * y)
        rw [pow_succ, mul_assoc, len_mul_left] at this
        rw [pow_succ, mul_assoc, add_mul, one_mul]
        omega
    by_contra! hc
    have h1 := pow (2 * len x y + 1)
    have h2 := on hx (n * (2 * len x y + 1))
    have h3 := len_triangle x y (z ^ (n * (2 * len x y + 1)) * x)
    have h4 := len_triangle y (z ^ (n * (2 * len x y + 1)) * y) (z ^ (n * (2 * len x y + 1)) * x)
    rw [len_mul_left, len_comm y x] at h4
    rw [← pow_mul] at h1
    nlinarith
  obtain ⟨x, hx⟩ := h.nonempty
  have hd {y} (hy : y ∈ hull r s) : len y (z * y) = len x (z * x) := by
    have h1 := off hx y 1
    have h2 := off hy x 1
    simp only [one_mul, pow_one] at h1 h2
    omega
  refine ⟨len x (z * x), Nat.one_le_iff_ne_zero.mpr fun h0 ↦ h.ne_one ?_, fun y hy ↦ ?_,
    fun y hy n ↦ hd hy ▸ on hy n, off hx⟩
  · simpa [eq_comm] using len_eq_zero.mp h0
  · rw [← hd hy]
    exact h.exists_ray hy

omit [Finite ι] in
/-- A line that contains two translates of a vertex of the axis contains those in between. -/
lemma pow_mul_mem_hull {p q : Flow ι} (h : IsAxis z r s) (hx : x ∈ hull r s) {i m : ℕ} (hi : i ≤ m)
    (h1 : x ∈ hull p q) (h2 : z ^ m * x ∈ hull p q) : z ^ i * x ∈ hull p q := by
  obtain ⟨d, -, -, hlen, -⟩ := h.exists_length
  obtain ⟨n, rfl⟩ := Nat.exists_eq_add_of_le hi
  refine mem_hull_of_between h1 h2 ?_
  rw [pow_add, mul_assoc, len_mul_left, ← mul_assoc, ← pow_add, hlen x hx, hlen x hx, hlen x hx,
    add_mul]

/-- Part of `exp:period-pullback`. If the axis of `z` shares `m` periods with a line, then after an
automorphism `ψ` the images share at least `m - C` periods. -/
lemma exists_pullback (ψ : MulAut (FreeGroup ι)) : ∃ C : ℕ, ∀ {z : FreeGroup ι} {r s p q : Flow ι}
    {x : FreeGroup ι} {m : ℕ}, IsAxis z r s → x ∈ hull r s → x ∈ hull p q →
      z ^ (m + C) * x ∈ hull p q → ∃ y ∈ hull (r.map ψ.toMonoidHom ψ.injective)
        (s.map ψ.toMonoidHom ψ.injective),
          y ∈ hull (p.map ψ.toMonoidHom ψ.injective) (q.map ψ.toMonoidHom ψ.injective) ∧
          ψ z ^ m * y ∈ hull (p.map ψ.toMonoidHom ψ.injective) (q.map ψ.toMonoidHom ψ.injective) := by
  obtain ⟨B, hB⟩ := exists_hull_map_near (θ := ψ.toMonoidHom) ψ.injective
  refine ⟨2 * (2 * B + 1), fun {z r s p q x m} h hx hxp hzp ↦ ?_⟩
  have h' := h.map (θ := ψ.toMonoidHom) ψ.injective
  obtain ⟨d, hd, -, hlen, -⟩ := h'.exists_length
  change ∀ x ∈ _, ∀ n, len x (ψ z ^ n * x) = n * d at hlen
  obtain ⟨o, ho, hxo⟩ := (hB r s).1 x hx
  obtain ⟨w, hw, hxw⟩ := (hB p q).1 x hxp
  obtain ⟨w', hw', hxw'⟩ := (hB p q).1 _ hzp
  change len (ψ x) o ≤ B at hxo
  change len (ψ x) w ≤ B at hxw
  change len (ψ (z ^ _ * x)) w' ≤ B at hxw'
  rw [map_mul, map_pow] at hxw'
  set M := m + 2 * (2 * B + 1)
  set z' := ψ z
  have n1 : Near (2 * B) (p.map ψ.toMonoidHom ψ.injective, q.map ψ.toMonoidHom ψ.injective) o := by
    refine ⟨w, hw, ?_⟩
    have := len_triangle o (ψ x) w
    rw [len_comm o (ψ x)] at this
    omega
  have n2 : Near (2 * B) (p.map ψ.toMonoidHom ψ.injective, q.map ψ.toMonoidHom ψ.injective)
      (z' ^ M * o) := by
    refine ⟨w', hw', ?_⟩
    have := len_triangle (z' ^ M * o) (z' ^ M * ψ x) w'
    rw [len_mul_left, len_comm o (ψ x)] at this
    omega
  have hon n : z' ^ n * o ∈ hull (r.map ψ.toMonoidHom ψ.injective)
      (s.map ψ.toMonoidHom ψ.injective) := by
    induction n with
    | zero => simpa using ho
    | succ n ih =>
      rw [pow_succ', mul_assoc, ← h'.smul_left, ← h'.smul_right, mem_hull_smul]
      change (ψ z)⁻¹ * _ ∈ _
      rwa [inv_mul_cancel_left]
  have mid n (h1 : 2 * B + 1 ≤ n) (h2 : n + (2 * B + 1) ≤ M) : z' ^ n * o ∈
      hull (p.map ψ.toMonoidHom ψ.injective) (q.map ψ.toMonoidHom ψ.injective) := by
    have e1 := hlen o ho n
    have e2 : len (z' ^ n * o) (z' ^ M * o) = (M - n) * d := by
      rw [show M = n + (M - n) by omega, pow_add, mul_assoc, len_mul_left, hlen o ho]
      congr 1
      omega
    have e3 := hlen o ho M
    refine mem_hull_of_near n1 n2 (mem_hull_ofVertex.mpr ?_) ?_ ?_
    · rw [e1, e2, e3, ← add_mul]
      congr 1
      omega
    · rw [e1]
      nlinarith
    · rw [len_comm, e2]
      nlinarith [show 2 * B + 1 ≤ M - n by omega]
  refine ⟨z' ^ (2 * B + 1) * o, hon _, mid _ le_rfl (by omega), ?_⟩
  rw [← mul_assoc, ← pow_add]
  exact mid _ (by omega) (by omega)

end IsAxis

end Gersten.Flow
