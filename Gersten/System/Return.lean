module

public import Gersten.External
public import Gersten.System.PathGroup
public import Gersten.System.Support
import Gersten.Current.Length

/-!
# The return automorphism

The stabilizer `M` of a periodic path carries an automorphism, conjugation by the element that
translates the path. This file proves a part of `car:expansion`, and `car:zero-mass` for path
stabilizers in place of maximal carriers: a power of the automorphism expands every element in one
of the two directions, and therefore a stationary current gives no mass to the lines of `M`.
-/

public section

open MeasureTheory

namespace Gersten

variable {ι G : Type*} [Finite ι] [DecidableEq ι] [Group G] {f : FreeGroup ι →* G} {t : G}
  {height : G →* Multiplicative ℤ} {μ : Current ι}

/-- The stabilizer of the path `E`, parametrized by `a`, with an automorphism `β` given by
conjugation by an element `v` that moves the path forward by `q` edges. -/
structure IsReturn (μ : Current ι) (E : ℤ → G ⧸ f.range) {k : ℕ}
    (a : FreeGroup (Fin k) →* FreeGroup ι) (ha : Function.Injective a)
    (β : MulAut (FreeGroup (Fin k))) (q : ℕ) (v : G) (l : ℝ) : Prop where
  range_eq : a.range = pathStab E
  one_le : 1 ≤ q
  smul_eq s : v • E s = E (s + q)
  apply_eq x : f (a (β x)) = v⁻¹ * f (a x) * v
  four_lt : 4 < l
  expand x : l * len 1 x ≤ max (len 1 (β x) : ℝ) (len 1 (β⁻¹ x))
  mass_eq_zero : (μ.comap a ha).mass = 0

omit [Finite ι] [DecidableEq ι] in
/-- Conjugation by an element that translates the path is an automorphism of the stabilizer. -/
private lemma exists_mulAut {E : ℤ → G ⧸ f.range} (hf : Function.Injective f)
    (h0 : E 0 = (1 : G)) {κ : Type*} {a : FreeGroup κ →* FreeGroup ι} (ha : Function.Injective a)
    (hr : a.range = pathStab E) {q : ℕ} {v : G} (hv : ∀ s, v • E s = E (s + q)) :
    ∃ α : MulAut (FreeGroup κ), ∀ x, f (a (α x)) = v⁻¹ * f (a x) * v := by
  have key {u : G} {d : ℤ} (hu : ∀ s, u • E s = E (s + d)) (x : FreeGroup κ) :
      ∃ y, f (a y) = u⁻¹ * f (a x) * u := by
    have hx : a x ∈ pathStab E := hr ▸ ⟨x, rfl⟩
    have hfix s : (u⁻¹ * f (a x) * u) • E s = E s := by
      rw [mul_smul, mul_smul, hu, hx, inv_smul_eq_iff, hu]
    obtain ⟨y, hy⟩ : u⁻¹ * f (a x) * u ∈ f.range := by
      have := hfix 0
      rw [h0, MulAction.Quotient.smul_mk, eq_comm, QuotientGroup.eq] at this
      simpa using this
    obtain ⟨z, rfl⟩ : y ∈ a.range := hr ▸ fun s ↦ hy ▸ hfix s
    exact ⟨z, hy⟩
  choose α hα using key hv
  have hv' s : v⁻¹ • E s = E (s + -q) := by rw [inv_smul_eq_iff, hv, neg_add_cancel_right]
  have hinj : Function.Injective fun x ↦ f (a x) := hf.comp ha
  refine ⟨.ofBijective (MonoidHom.mk' α fun x y ↦ hinj ?_) ⟨fun x y h ↦ hinj ?_, fun y ↦ ?_⟩, hα⟩
  · simp only [map_mul, hα]
    group
  · have : f (a (α x)) = f (a (α y)) := congrArg (fun z ↦ f (a z)) h
    simpa [hα] using this
  · obtain ⟨x, hx⟩ := key hv' y
    refine ⟨x, hinj ?_⟩
    change f (a (α x)) = f (a y)
    rw [hα, hx]
    group

section Expansion

variable {κ : Type*} [DecidableEq κ] {γ : MulAut (FreeGroup κ)} {l : ℝ}

/-- If `γ` expands `w`, then it expands the images of `w` too. -/
private lemma pow_mul_len_le (hl : 1 < l)
    (h : ∀ w, l * len 1 w ≤ max (len 1 (γ w) : ℝ) (len 1 (γ⁻¹ w))) {w : FreeGroup κ}
    (hw : l * len 1 w ≤ len 1 (γ w)) (j : ℕ) : l ^ j * len 1 w ≤ len 1 ((γ ^ j) w) := by
  have step (j : ℕ) : l * len 1 ((γ ^ j) w) ≤ len 1 ((γ ^ (j + 1)) w) := by
    induction j with
    | zero => simpa using hw
    | succ j ih =>
      have h1 := h ((γ ^ (j + 1)) w)
      rw [← MulAut.mul_apply, ← MulAut.mul_apply, ← pow_succ', pow_succ' γ j, inv_mul_cancel_left,
        ← pow_succ'] at h1
      refine (le_max_iff.mp h1).elim id fun h2 ↦ ?_
      have h3 : (0 : ℝ) ≤ len 1 ((γ ^ j) w) := Nat.cast_nonneg _
      have h4 : (0 : ℝ) ≤ len 1 ((γ ^ (j + 1)) w) := Nat.cast_nonneg _
      have h5 : (0 : ℝ) ≤ len 1 ((γ ^ (j + 1 + 1)) w) := Nat.cast_nonneg _
      nlinarith
  induction j with
  | zero => simp
  | succ j ih =>
    refine le_trans ?_ (step j)
    rw [pow_succ', mul_assoc]
    gcongr

/-- A power of an expanding automorphism expands by any given factor. -/
private lemma pow_expand (hl : 1 < l)
    (h : ∀ w, l * len 1 w ≤ max (len 1 (γ w) : ℝ) (len 1 (γ⁻¹ w))) (j : ℕ) (w : FreeGroup κ) :
    l ^ j * len 1 w ≤ max (len 1 ((γ ^ j) w) : ℝ) (len 1 ((γ ^ j)⁻¹ w)) := by
  refine (le_max_iff.mp (h w)).elim (fun hw ↦ le_max_of_le_left (pow_mul_len_le hl h hw j))
    fun hw ↦ le_max_of_le_right ?_
  rw [← inv_pow]
  exact pow_mul_len_le hl (fun w ↦ by rw [inv_inv, max_comm]; exact h w) hw j

end Expansion

/-- Part of `car:expansion`, and `car:zero-mass` for path stabilizers. -/
theorem IsStationary.exists_isReturn (hbr : BrinkmannExpansion) (hS : IsSystem f t height)
    (hμ : IsStationary f t μ) {E : ℤ → G ⧸ f.range} (hE : IsPath f t E)
    (hcyc : ∀ n, ¬IsCyclic (windowStab n n E)) (hne : pathStab E ≠ ⊥) :
    ∃ k a ha β q v l, IsReturn (k := k) μ E a ha β q v l := by
  obtain ⟨-, hfg, q, v, hq, hv⟩ := hS.exists_return hE hcyc hne
  obtain ⟨k, a, ha, hr⟩ := exists_injective_range_eq hfg
  obtain ⟨α, hα⟩ := exists_mulAut hS.injective (hE 0).zero ha hr hv
  have hvn (n : ℕ) s : v ^ n • E s = E (s + (n * q : ℕ)) := by
    induction n generalizing s with
    | zero => simp
    | succ n ih =>
      rw [pow_succ', mul_smul, ih, hv]
      congr 1
      push_cast
      ring
  have hαn (n : ℕ) x : f (a ((α ^ n) x)) = (v ^ n)⁻¹ * f (a x) * v ^ n := by
    induction n with
    | zero => simp
    | succ n ih =>
      rw [pow_succ', MulAut.mul_apply, hα, ih, pow_succ]
      group
  -- A periodic conjugacy class would give an element of nonzero height that commutes with `w`.
  obtain ⟨m, hm, l, hl, hexp⟩ := hbr k α fun n hn w hw u h ↦ by
    have hheight : height (v ^ n * f (a u)) = .ofAdd ((n * q : ℕ) : ℤ) := by
      rw [map_mul, hS.height_apply, mul_one]
      refine hS.height_eq hE _ _ ?_
      have := hvn n 0
      rw [(hE 0).zero, MulAction.Quotient.smul_mk, zero_add] at this
      simpa using this.symm
    refine hS.not_commensurates (c := a w) ((map_ne_one_iff a ha).mpr hw)
      (v := v ^ n * f (a u)) (m := 1) (n := 1) ?_ one_ne_zero one_ne_zero ?_
    · rw [hheight]
      intro h0
      have h0 : ((n * q : ℕ) : ℤ) = 0 := h0
      have := Nat.mul_pos hn hq
      omega
    · have := hαn n w
      rw [h, map_mul, map_mul, map_mul, map_mul, map_inv, map_inv] at this
      simp only [zpow_one, mul_inv_rev]
      calc _ = v ^ n * (f (a u) * f (a w) * (f (a u))⁻¹) * (v ^ n)⁻¹ := by group
        _ = f (a w) := by rw [this]; group
  -- Pass to a power that expands by a factor larger than four.
  obtain ⟨j, hj⟩ := pow_unbounded_of_one_lt 4 hl
  have hj0 : 0 < j := Nat.pos_of_ne_zero (by rintro rfl; norm_num at hj)
  have hexp' := pow_expand (γ := α ^ m) hl (fun w ↦ by simpa [len] using hexp w) j
  rw [← pow_mul] at hexp'
  set n := m * j
  refine ⟨k, a, ha, α ^ n, n * q, v ^ n, l ^ j, hr,
    Nat.mul_pos (Nat.mul_pos hm hj0) hq, hvn n, hαn n, hj, hexp', ?_⟩
  -- The transfer along the path from `E 0` to `E (n * q)` preserves the current.
  refine Current.mass_eq_zero_of_comap_eq (hμ.isLine.comap ha) (β := α ^ n) ?_ hj hexp'
  refine (Current.comap_comap ha (α ^ n).injective μ).trans (Eq.symm ?_)
  refine hμ.comap_eq hS (hE (n * q)) (s := (n * q : ℕ)) (h := v ^ n)
    (b := a.comp (α ^ n).toMonoidHom) ⟨by omega, le_rfl⟩ ?_ ha (ha.comp (α ^ n).injective)
    (fun x ↦ ?_) (hr.trans_le (pathStab_le _ _))
  · have := hvn n 0
    rw [(hE 0).zero, MulAction.Quotient.smul_mk, zero_add] at this
    simpa using this.symm
  · change _ = v ^ n * f (a ((α ^ n) x)) * (v ^ n)⁻¹
    rw [hαn]
    group

end Gersten
