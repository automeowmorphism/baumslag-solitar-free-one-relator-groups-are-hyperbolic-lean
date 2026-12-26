module

public import Gersten.System.Failure
import Gersten.System.Competing

/-!
# No periodic lines in the support

This file proves `exp:no-periodic`, `exp:carrier-periodic` for path stabilizers in place of maximal
carriers, and a part of `exp:support`.
-/

public section

open Filter Topology
open scoped Pointwise

namespace Gersten

variable {ι G : Type*} [Finite ι] [DecidableEq ι] [Group G] {f : FreeGroup ι →* G} {t : G}
  {height : G →* Multiplicative ℤ} {μ : Current ι} {E : ℤ → G ⧸ f.range} {p : Flow ι × Flow ι}

open Flow

/-- If a line has two different windows of the same shape, then it is periodic. -/
private lemma IsSystem.exists_smul_eq (hS : IsSystem f t height) {l r : ℕ} {E E' : ℤ → G ⧸ f.range}
    (hE : IsWindow f t l r E) (hE' : IsWindow f t l r E') (hne : ∃ s ∈ Set.Icc (-l : ℤ) r, E s ≠ E' s)
    (h₁ : p.1 ∈ limitSet (windowStab l r E) ∧ p.2 ∈ limitSet (windowStab l r E))
    (h₂ : p.1 ∈ limitSet (windowStab l r E') ∧ p.2 ∈ limitSet (windowStab l r E')) :
    ∃ g : FreeGroup ι, g ≠ 1 ∧ g • p = p := by
  have hC := hS.isCyclic_inf hE hE' hne
  have hinf := limitSet_inf (hS.fg_windowStab hE) (hS.fg_windowStab hE')
  have e₁ : p.1 ∈ limitSet (windowStab l r E ⊓ windowStab l r E') := hinf ▸ ⟨h₁.1, h₂.1⟩
  have e₂ : p.2 ∈ limitSet (windowStab l r E ⊓ windowStab l r E') := hinf ▸ ⟨h₁.2, h₂.2⟩
  obtain ⟨c, hc⟩ := IsCyclic.exists_generator (α := ↥(windowStab l r E ⊓ windowStab l r E'))
  have hcomm : ∀ x ∈ windowStab l r E ⊓ windowStab l r E', (c : FreeGroup ι) * x = x * c := by
    intro x hx
    obtain ⟨n, hn⟩ := hc ⟨x, hx⟩
    have : (c : FreeGroup ι) ^ n = x := congrArg Subtype.val hn
    rw [← this]
    exact (Commute.self_zpow _ n).eq
  refine ⟨c, fun h1 ↦ ?_, Prod.ext (smul_eq_of_forall_commute e₁ hcomm)
    (smul_eq_of_forall_commute e₂ hcomm)⟩
  have : windowStab l r E ⊓ windowStab l r E' = ⊥ := by
    refine (Subgroup.eq_bot_iff_forall _).mpr fun x hx ↦ ?_
    obtain ⟨n, hn⟩ := hc ⟨x, hx⟩
    rw [← show (c : FreeGroup ι) ^ n = x from congrArg Subtype.val hn, h1, one_zpow]
  rw [this, limitSet_bot] at e₁
  exact e₁

/-- `exp:carrier-periodic`, for path stabilizers in place of maximal carriers. If a support line has
both ends in the limit set of a path stabilizer, then the support contains a periodic line. -/
theorem IsStationary.exists_periodic_of_mem_pathStab (hbr : BrinkmannExpansion)
    (hS : IsSystem f t height) (hμ : IsStationary f t μ) (hE : IsPath f t E)
    (hcyc : ∀ n, ¬IsCyclic (windowStab n n E)) (hp : p ∈ supportLines μ)
    (h₁ : p.1 ∈ limitSet (pathStab E)) (h₂ : p.2 ∈ limitSet (pathStab E)) :
    ∃ p' ∈ supportLines μ, ∃ g : FreeGroup ι, g ≠ 1 ∧ g • p' = p' := by
  have hne : pathStab E ≠ ⊥ := fun h ↦ by rw [h, limitSet_bot] at h₁; exact h₁
  obtain ⟨k, a, ha, β, q, v, l, hR⟩ := hμ.exists_isReturn hbr hS hE hcyc hne
  obtain ⟨D₀, hD₀⟩ := exists_hull_map_near ha
  obtain ⟨Q, hQ, L, hfail⟩ := hR.exists_fails hS hμ hE D₀
  set W := windowStab q q E with hWdef
  have hMW : a.range ≤ W := hR.range_eq ▸ pathStab_le q q
  rw [← hR.range_eq, limitSet_range ha] at h₁ h₂
  obtain ⟨r, hr, hrp⟩ := h₁
  obtain ⟨s, hs, hsp⟩ := h₂
  have hpe : p = (r.map a ha, s.map a ha) := Prod.ext hrp.symm hsp.symm
  obtain ⟨o, ho⟩ : ∃ o, o ∈ hull r s := by
    by_contra! hc
    refine (isLine_of_mem_supportLines hμ.isLine hp).2.2 ?_
    rw [← hrp, ← hsp]
    exact congrArg _ (Flow.ext' fun v ↦ by simpa [mem_hull, hr v] using hc v)
  -- Longer and longer segments near which the return map fails, centered at `1`.
  have hseq (n : ℕ) : ∃ x y : FreeGroup (Fin k), 1 ∈ hull (ofVertex x) (ofVertex y) ∧
      n ≤ len 1 x ∧ n ≤ len 1 y ∧ Fails μ E a q Q x y := by
    set y := ray r o (L + 2 * n)
    have hlen : len o y = L + 2 * n := hr.len_ray _ _
    have hy : y ∈ hull r s := hull_comm s r ▸ ray_mem_hull_of_mem (hull_comm r s ▸ ho) _
    have near {x} (hx : x ∈ hull r s) : Near Q p (a x) := by
      obtain ⟨w, hw, h⟩ := (hD₀ r s).1 x hx
      exact ⟨w, by rwa [hpe], h.trans hQ⟩
    obtain ⟨γ, hγ, hγl⟩ : ∃ γ, (γ = β ∨ γ = β⁻¹) ∧ l * len o y ≤ len (γ o) (γ y) := by
      have := hR.expand (o⁻¹ * y)
      simp only [len, map_mul, map_inv, inv_one, one_mul] at this
      rcases le_max_iff.mp this with h | h
      exacts [⟨β, .inl rfl, h⟩, ⟨β⁻¹, .inr rfl, by simpa [len] using h⟩]
    obtain ⟨n', x', y', h1, ⟨p', hp', hx', hy', hW⟩, -⟩ := hfail γ hγ o y (by omega) hγl
      ⟨p, hp, near ho, near hy⟩
    have h2 : 2 * n ≤ len x' y' := by
      have : len o y ≤ 2 ^ n' * len o y := Nat.le_mul_of_pos_left _ (by positivity)
      omega
    obtain ⟨m, -, hm, -, e1, e2, -⟩ := exists_shorten x' y' h2
    refine ⟨m⁻¹ * x', m⁻¹ * y', ?_, ?_, ?_, (a m)⁻¹ • p', smul_mem_supportLines _ hp', ?_, ?_, ?_⟩
    · rw [← smul_ofVertex, ← smul_ofVertex, mem_hull_smul]
      simpa using hm
    · rw [← len_mul_left m, mul_one, mul_inv_cancel_left, len_comm]
      exact e1.le
    · rwa [← len_mul_left m, mul_one, mul_inv_cancel_left, len_comm]
    · rwa [map_mul, map_inv, near_smul]
    · rwa [map_mul, map_inv, near_smul]
    · refine fun h ↦ hW ?_
      have hmW : a m ∈ W := hMW ⟨m, rfl⟩
      exact ⟨by simpa using smul_mem_limitSet hmW h.1, by simpa using smul_mem_limitSet hmW h.2⟩
  choose x y hxy hx hy P hP hPx hPy hPW using hseq
  obtain ⟨D, hD⟩ := exists_near_one ha Q
  obtain ⟨N, hN⟩ := hD 0
  have hP1 n (hn : N ≤ n) : Near D (P n) 1 :=
    (hN _ _ _ (hxy n) (hn.trans (hx n)) (hn.trans (hy n)) (hPx n) (hPy n)).1
  -- Each of the lines has a window different from that of `E`, and there are finitely many.
  choose E' hE' using fun n ↦ hμ.exists_isTrajectoryOf hS (hP n)
  have hwin n : IsWindowOf t q q (E' n) (P n) :=
    ⟨(hE' n).isPath q, (hE' n).not_isCyclic q, (hE' n).mem_limitSet q |>.1,
      (hE' n).mem_limitSet q |>.2⟩
  obtain ⟨T, hT⟩ := hS.exists_finset_window_near q q D
  let u : Ultrafilter ℕ := hyperfilter ℕ
  have hu : (u : Filter ℕ) ≤ atTop := Nat.hyperfilter_le_atTop
  obtain ⟨p', -, hp'⟩ := isCompact_univ.ultrafilter_le_nhds (u.map P) (by simp)
  replace hp' : Tendsto P u (𝓝 p') := hp'
  obtain ⟨E₀, -, hE₀⟩ : ∃ E₀ ∈ T, ∀ᶠ n in (u : Filter ℕ), ∀ s ∈ Set.Icc (-q : ℤ) q, E' n s = E₀ s :=
    (Ultrafilter.eventually_exists_mem_iff T.finite_toSet).mp
      (hu ((eventually_ge_atTop N).mono fun n hn ↦ hT _ _ (hwin n) (hP1 n hn)))
  obtain ⟨n₀, hn₀⟩ := hE₀.exists
  have hstab : ∀ᶠ n in (u : Filter ℕ), windowStab q q (E' n) = windowStab q q (E' n₀) :=
    hE₀.mono fun n hn ↦ windowStab_congr fun s hs ↦ (hn s hs).trans (hn₀ s hs).symm
  have hne₀ : ∃ s ∈ Set.Icc (-q : ℤ) q, E s ≠ E' n₀ s := by
    by_contra! hc
    refine hPW n₀ ?_
    rw [windowStab_congr hc]
    exact (hE' n₀).mem_limitSet q
  -- The limit line passes near `1` and lies in the limit set of `M`.
  have hnear : Near D p' 1 := (isClopen_setOf_near D 1).1.mem_of_tendsto hp'
    (hu ((eventually_ge_atTop N).mono hP1))
  obtain ⟨o', ho', -⟩ := id hnear
  have hsupp : p' ∈ supportLines μ := mem_supportLines_of_tendsto (.of_forall hP) hp' ho'
  have hline := isLine_of_mem_supportLines hμ.isLine hsupp
  have hrange : ∀ w ∈ hull p'.1 p'.2, ∃ e ∈ a.range, len w e ≤ D := fun w hw ↦ by
    obtain ⟨N', hN'⟩ := hD (len 1 w)
    obtain ⟨n, hn, hwn⟩ := (Eventually.and (hu (eventually_ge_atTop N'))
      (hp'.eventually ((isClopen_through w).2.mem_nhds hw))).exists
    exact (hN' _ _ _ (hxy n) (le_trans hn (hx n)) (le_trans hn (hy n)) (hPx n) (hPy n)).2 w hwn le_rfl
  refine ⟨p', hsupp, hS.exists_smul_eq (hE q) ((hE' n₀).isPath q) hne₀
    ⟨limitSet_mono hMW (mem_limitSet_of_near hline.1 ho' hrange),
      limitSet_mono hMW (mem_limitSet_of_near hline.2.1 (hull_comm _ _ ▸ ho')
        fun w hw ↦ hrange w (hull_comm _ _ ▸ hw))⟩ ⟨?_, ?_⟩⟩
  · exact (isClosed_limitSet _).mem_of_tendsto ((continuous_fst.tendsto _).comp hp')
      (hstab.mono fun n hn ↦ hn ▸ ((hE' n).mem_limitSet q).1)
  · exact (isClosed_limitSet _).mem_of_tendsto ((continuous_snd.tendsto _).comp hp')
      (hstab.mono fun n hn ↦ hn ▸ ((hE' n).mem_limitSet q).2)

section Iterates

variable {k : ℕ} {β : MulAut (FreeGroup (Fin k))} {z : FreeGroup (Fin k)} {r s : Flow (Fin k)}

/-- The image of an end under `β ^ n`. -/
private noncomputable def iter (β : MulAut (FreeGroup (Fin k))) (n : ℕ) (r : Flow (Fin k)) :
    Flow (Fin k) := r.map (β ^ n).toMonoidHom (β ^ n).injective

private lemma iter_zero : iter β 0 r = r := Flow.map_id r

private lemma iter_succ (n : ℕ) :
    iter β (n + 1) r = (iter β n r).map β.toMonoidHom β.injective := by
  refine Eq.trans ?_ (Flow.map_map (β ^ n).injective β.injective r).symm
  rw [iter]
  congr 1
  rw [pow_succ']
  rfl

private lemma iter_add (m n : ℕ) : iter β n (iter β m r) = iter β (m + n) r := by
  induction n with
  | zero => rw [iter_zero, add_zero]
  | succ n ih => rw [iter_succ, ih, ← add_assoc, iter_succ]

private lemma map_symm_iter_succ (n : ℕ) :
    (iter β (n + 1) r).map β⁻¹.toMonoidHom β⁻¹.injective = iter β n r := by
  rw [iter_succ]
  refine (Flow.map_map β.injective β⁻¹.injective _).trans ?_
  refine Eq.trans ?_ (Flow.map_id _)
  congr 1
  exact MonoidHom.ext fun x ↦ β.symm_apply_apply x

private lemma isAxis_iter (h : IsAxis z r s) (n : ℕ) :
    IsAxis ((β ^ n) z) (iter β n r) (iter β n s) :=
  h.map (θ := (β ^ n).toMonoidHom) (β ^ n).injective

/-- If `β` expands lengths in one of the two directions, then along the forward orbit of `z` the
translation length grows at some time `n ≥ N`. -/
private lemma exists_growth {l : ℝ} (hl : 4 < l)
    (hexp : ∀ x, l * len 1 x ≤ max (len 1 (β x) : ℝ) (len 1 (β⁻¹ x))) (h : IsAxis z r s) (N : ℕ) :
    ∃ n ≥ N, ∀ K, ∀ x ∈ hull (iter β n r) (iter β n s),
      l * len x (((β ^ n) z) ^ K * x) ≤ len (β x) (β (((β ^ n) z) ^ K * x)) := by
  choose d hd _ hlen hle using fun n ↦ (isAxis_iter (β := β) h n).exists_length
  have hexp' x y : l * len x y ≤ max (len (β x) (β y) : ℝ) (len (β⁻¹ x) (β⁻¹ y)) := by
    simpa only [len, map_mul, map_inv, inv_one, one_mul] using hexp (x⁻¹ * y)
  -- The displacement of any vertex is the translation length up to a constant.
  have hup n x : ∃ c : ℕ, ∀ m, len x (((β ^ n) z) ^ m * x) ≤ m * d n + c := by
    obtain ⟨o, ho⟩ := (isAxis_iter (β := β) h n).nonempty
    refine ⟨2 * len x o, fun m ↦ ?_⟩
    have h1 := hlen n o ho m
    have h2 := len_triangle x o (((β ^ n) z) ^ m * x)
    have h3 := len_triangle o (((β ^ n) z) ^ m * o) (((β ^ n) z) ^ m * x)
    rw [len_mul_left, len_comm o x] at h3
    omega
  have hs n : β ((β ^ n) z) = (β ^ (n + 1)) z := by rw [pow_succ']; rfl
  have hs' n : β⁻¹ ((β ^ (n + 1)) z) = (β ^ n) z := by
    rw [← hs, MulAut.inv_apply_self]
  have hmax n : l * d (n + 1) ≤ max (d (n + 2) : ℝ) (d n) := by
    obtain ⟨x, hx⟩ := (isAxis_iter (β := β) h (n + 1)).nonempty
    obtain ⟨c, hc⟩ := hup (n + 2) (β x)
    obtain ⟨c', hc'⟩ := hup n (β⁻¹ x)
    by_contra! hlt
    rw [max_lt_iff] at hlt
    obtain ⟨m, hm⟩ := exists_nat_gt (max (c / (l * d (n + 1) - d (n + 2)))
      (c' / (l * d (n + 1) - d n)))
    rw [max_lt_iff, div_lt_iff₀ (by linarith), div_lt_iff₀ (by linarith)] at hm
    have h1 := hexp' x (((β ^ (n + 1)) z) ^ m * x)
    rw [hlen (n + 1) x hx m, map_mul, map_mul, map_pow, map_pow, hs, hs'] at h1
    have h2 : (len (β x) (((β ^ (n + 1 + 1)) z) ^ m * β x) : ℝ) ≤ m * d (n + 2) + c := by
      exact_mod_cast hc m
    have h3 : (len (β⁻¹ x) (((β ^ n) z) ^ m * β⁻¹ x) : ℝ) ≤ m * d n + c' := by
      exact_mod_cast hc' m
    push_cast at h1
    rcases le_max_iff.mp h1 with h1 | h1 <;> nlinarith
  obtain ⟨n, hn, hgrow⟩ : ∃ n ≥ N, l * d n ≤ d (n + 1) := by
    by_contra! hc
    have hdec j : d (N + j) + j ≤ d N := by
      induction j with
      | zero => simp
      | succ j ih =>
        have h1 := (le_max_iff.mp (hmax (N + j))).resolve_left (hc (N + j + 1) (by omega)).not_ge
        have h2 : (1 : ℝ) ≤ d (N + j + 1) := by exact_mod_cast hd (N + j + 1)
        have h3 : (d (N + j + 1) : ℝ) < d (N + j) := by nlinarith
        have h4 : d (N + j + 1) < d (N + j) := by exact_mod_cast h3
        rw [show N + (j + 1) = N + j + 1 from rfl]
        omega
    have := hdec (d N + 1)
    omega
  refine ⟨n, hn, fun K x hx ↦ ?_⟩
  rw [hlen n x hx K, map_mul, map_pow, hs]
  have h1 : (K * d (n + 1) : ℝ) ≤ len (β x) (((β ^ (n + 1)) z) ^ K * β x) := by
    exact_mod_cast hle (n + 1) (β x) K
  push_cast
  nlinarith [Nat.cast_nonneg (α := ℝ) K]

/-- Part of `exp:period-pullback`, applied `n` times. -/
private lemma exists_pullback_iter {C : ℕ} (hC : ∀ {z : FreeGroup (Fin k)} {r s p q : Flow (Fin k)}
      {x : FreeGroup (Fin k)} {m : ℕ}, IsAxis z r s → x ∈ hull r s → x ∈ hull p q →
        z ^ (m + C) * x ∈ hull p q → ∃ y ∈ hull (r.map β⁻¹.toMonoidHom β⁻¹.injective)
          (s.map β⁻¹.toMonoidHom β⁻¹.injective),
          y ∈ hull (p.map β⁻¹.toMonoidHom β⁻¹.injective) (q.map β⁻¹.toMonoidHom β⁻¹.injective) ∧
          β⁻¹ z ^ m * y ∈
            hull (p.map β⁻¹.toMonoidHom β⁻¹.injective) (q.map β⁻¹.toMonoidHom β⁻¹.injective))
    (r s : Flow (Fin k)) (n : ℕ) : ∀ {e : FreeGroup (Fin k)} {p q : Flow (Fin k)}
      {o : FreeGroup (Fin k)} {m : ℕ}, IsAxis e p q → o ∈ hull p q →
        o ∈ hull (iter β n r) (iter β n s) →
        e ^ (m + n * C) * o ∈ hull (iter β n r) (iter β n s) → ∃ e' p' q' o', (β ^ n) e' = e ∧
          IsAxis e' p' q' ∧ o' ∈ hull p' q' ∧ o' ∈ hull r s ∧ e' ^ m * o' ∈ hull r s := by
  induction n with
  | zero =>
    intro e p q o m h h1 h2 h3
    rw [iter_zero, iter_zero] at h2 h3
    exact ⟨e, p, q, o, rfl, h, h1, h2, by simpa using h3⟩
  | succ n ih =>
    intro e p q o m h h1 h2 h3
    rw [add_mul, one_mul, ← add_assoc] at h3
    obtain ⟨y, hy, hy', hy''⟩ := hC h h1 h2 h3
    rw [map_symm_iter_succ, map_symm_iter_succ] at hy' hy''
    obtain ⟨e', p', q', o', he, h'⟩ :=
      ih (h.map (θ := β⁻¹.toMonoidHom) β⁻¹.injective) hy hy' hy''
    refine ⟨e', p', q', o', ?_, h'⟩
    rw [pow_succ', MulAut.mul_apply, he]
    exact β.apply_symm_apply e

end Iterates

/-- The iterates of a line under the return map belong to the trajectory of the line. -/
private lemma IsTrajectoryOf.iter (hE : IsTrajectoryOf t μ E p) {k : ℕ}
    {a : FreeGroup (Fin k) →* FreeGroup ι} {ha : Function.Injective a}
    {β : MulAut (FreeGroup (Fin k))} {q : ℕ} {v : G} {l : ℝ} (hR : IsReturn μ E a ha β q v l)
    {r s : Flow (Fin k)} (hr : r.IsEnd) (hs : s.IsEnd) (hrp : r.map a ha = p.1)
    (hsp : s.map a ha = p.2) (n : ℕ) : E (n * q : ℕ) = (v ^ n : G) ∧
      Gersten.shiftPath (v ^ n) (n * q : ℕ) E = E ∧
      Transfer f (v ^ n) p.1 ((iter β n r).map a ha) ∧
      Transfer f (v ^ n) p.2 ((iter β n s).map a ha) := by
  have hv (n : ℕ) j : (v ^ n) • E j = E (j + (n * q : ℕ)) := by
    induction n generalizing j with
    | zero => simp
    | succ n ih =>
      rw [pow_succ, mul_smul, hR.smul_eq, ih]
      congr 1
      push_cast
      ring
  have hβ x : f (a x) = v ^ n * f (a ((β ^ n) x)) * (v ^ n)⁻¹ := by
    induction n with
    | zero => simp
    | succ n ih =>
      have h1 : f (a ((β ^ (n + 1)) x)) = v⁻¹ * f (a ((β ^ n) x)) * v := by
        rw [pow_succ', MulAut.mul_apply, hR.apply_eq]
      rw [h1, ih]
      group
  have htr {r : Flow (Fin k)} (hr : r.IsEnd) :
      Transfer f (v ^ n) (r.map a ha) ((Gersten.iter β n r).map a ha) :=
    ⟨k, a, a.comp (β ^ n).toMonoidHom, ha, ha.comp (β ^ n).injective, hβ, r, hr, rfl,
      (Flow.map_map (β ^ n).injective ha r).symm⟩
  refine ⟨?_, funext fun j ↦ ?_, hrp ▸ htr hr, hsp ▸ htr hs⟩
  · have := hv n 0
    rw [(hE.isPath 0).zero, zero_add] at this
    rw [← this, MulAction.Quotient.smul_mk]
    simp
  · rw [Gersten.shiftPath, add_comm, ← hv, inv_smul_smul]

/-- `exp:no-periodic` -/
theorem IsStationary.smul_ne (hbr : BrinkmannExpansion) (hS : IsSystem f t height)
    (hμ : IsStationary f t μ) (hp : p ∈ supportLines μ) {g : FreeGroup ι} (hg : g ≠ 1) :
    g • p ≠ p := by
  intro hgp
  -- Some power of `g` fixes a trajectory of `p`, which is therefore periodic.
  obtain ⟨E, hE⟩ := hμ.exists_isTrajectoryOf hS hp
  obtain ⟨n₁, hn₁, hgE⟩ := hS.exists_pow_mem_pathStab hE hg hgp
  have hg1 : g ^ n₁ ≠ 1 := fun h ↦ hg (pow_left_injective (by omega) (h.trans (one_pow n₁).symm))
  obtain ⟨k, a, ha, β, q, v, l, hR⟩ := hμ.exists_isReturn hbr hS hE.isPath hE.not_isCyclic
    fun h ↦ hg1 (by simpa [h] using hgE)
  have haW : a.range ≤ windowStab q q E := hR.range_eq ▸ pathStab_le q q
  have hline := isLine_of_mem_supportLines hμ.isLine hp
  have haxp : IsAxis g p.1 p.2 := ⟨hg, hline.1, hline.2.1, hline.2.2, congrArg Prod.fst hgp,
    congrArg Prod.snd hgp⟩
  replace haxp := haxp.pow hg1
  obtain ⟨z, hz⟩ : g ^ n₁ ∈ a.range := hR.range_eq ▸ hgE
  rw [← hz] at haxp
  have hz1 : z ≠ 1 := fun h ↦ haxp.ne_one (by rw [h, map_one])
  have hends {ξ : Flow ι} (h1 : ξ.IsEnd) (h2 : a z • ξ = ξ) :
      ∃ r : Flow (Fin k), r.IsEnd ∧ z • r = r ∧ r.map a ha = ξ := by
    have : ξ ∈ limitSet a.range := limitSet_mono (by simp)
      (mem_limitSet_zpowers h1 haxp.ne_one h2)
    rw [limitSet_range ha] at this
    obtain ⟨r, hr, rfl⟩ := this
    exact ⟨r, hr, map_injective ha (by rw [Flow.map_smul, h2]), rfl⟩
  obtain ⟨r, hr, hzr, hrp⟩ := hends haxp.left haxp.smul_left
  obtain ⟨s, hs, hzs, hsp⟩ := hends haxp.right haxp.smul_right
  have hax : IsAxis z r s := ⟨hz1, hr, hs, by rintro rfl; exact haxp.ne (hrp.symm.trans hsp), hzr,
    hzs⟩
  -- The late iterates of `p` have only one window.
  obtain ⟨N, hN⟩ : ∃ N, ∀ n ≥ N,
      ¬IsExceptional t q q E ((iter β n r).map a ha, (iter β n s).map a ha) := by
    have hfin := (hS.finite_isExceptional hE hg hgp q q).preimage
      (f := fun n : ℕ ↦ ((n * q : ℕ) : ℤ)) fun m _ n _ h ↦
        Nat.eq_of_mul_eq_mul_right hR.one_le (Nat.cast_injective (R := ℤ) h)
    obtain ⟨N, hN⟩ := hfin.bddAbove
    refine ⟨N + 1, fun n hn h ↦ ?_⟩
    obtain ⟨h1, h2, h3, h4⟩ := hE.iter hR hr hs hrp hsp n
    have : n ≤ N := hN ⟨v ^ n, _, h1, h3, h4, by rwa [h2]⟩
    omega
  obtain ⟨n₀, hn₀, hgrow⟩ := exists_growth hR.four_lt hR.expand hax N
  -- Start at the time `n₀`.
  replace hax := isAxis_iter (β := β) hax n₀
  set z₀ := (β ^ n₀) z
  set r₀ := iter β n₀ r with hr₀
  set s₀ := iter β n₀ s with hs₀
  obtain ⟨D₀, hD₀⟩ := exists_hull_map_near ha
  obtain ⟨Q, hQ, L, hfail⟩ := hR.exists_fails hS hμ hE.isPath D₀
  obtain ⟨V, C, hcomp⟩ := hS.exists_competing_axis (hE.isPath q) ha haW Q
  obtain ⟨C₄, hC₄⟩ := IsAxis.exists_pullback β⁻¹
  obtain ⟨D, hD⟩ := exists_len_le_of_mem_hull (E := .zpowers z₀) (inferInstanceAs (IsMulFG _))
  have hball := finite_setOf_len_le (1 : FreeGroup (Fin k)) D
  set P := hball.toFinset.card
  let K := (V + 1) * (C₄ + P + 1) + C + L
  obtain ⟨x, hx⟩ := hax.nonempty
  obtain ⟨d, hd, -, hlen, -⟩ := hax.exists_length
  have hzpow n {x} (hx : x ∈ hull r₀ s₀) : z₀ ^ n * x ∈ hull r₀ s₀ := by
    induction n with
    | zero => simpa using hx
    | succ n ih =>
      rw [pow_succ', mul_assoc, ← hax.smul_left, ← hax.smul_right, mem_hull_smul]
      rwa [inv_mul_cancel_left]
  have hKlen : K ≤ len x (z₀ ^ K * x) := by
    rw [hlen x hx]
    exact Nat.le_mul_of_pos_right _ hd
  have hsupp : ((iter β n₀ r).map a ha, (iter β n₀ s).map a ha) ∈ supportLines μ := by
    obtain ⟨h1, -, h3, h4⟩ := hE.iter hR hr hs hrp hsp n₀
    exact hE.transfer_mem (p' := (_, _)) h1 h3 h4
  have hnear {x} (hx : x ∈ hull r₀ s₀) :
      Near Q ((iter β n₀ r).map a ha, (iter β n₀ s).map a ha) (a x) := by
    obtain ⟨w, hw, h⟩ := (hD₀ r₀ s₀).1 x hx
    exact ⟨w, hw, h.trans hQ⟩
  obtain ⟨n, x', y', hlen', ⟨p', hp', hx', hy', hW⟩, hon⟩ := hfail β (.inl rfl) x (z₀ ^ K * x)
    (by omega) (hgrow K x hx) ⟨_, hsupp, hnear hx, hnear (hzpow K hx)⟩
  obtain ⟨hon₁, hon₂⟩ := hon r₀ s₀ hx (hzpow K hx)
  -- The line near the segment has another window.
  obtain ⟨E', hE'⟩ := hμ.exists_isTrajectoryOf hS hp'
  have hwin : IsWindowOf t q q E' p' :=
    ⟨hE'.isPath q, hE'.not_isCyclic q, (hE'.mem_limitSet q).1, (hE'.mem_limitSet q).2⟩
  have hne : ∃ s ∈ Set.Icc (-q : ℤ) q, E' s ≠ E s := by
    by_contra! hc
    exact hW (windowStab_congr hc ▸ hE'.mem_limitSet q)
  have hpow : (n + 1) * K ≤ len x' y' := by
    have h1 : n + 1 ≤ 2 ^ n := Nat.lt_two_pow_self
    exact (Nat.mul_le_mul h1 hKlen).trans hlen'
  have hK1 : K ≤ (n + 1) * K := Nat.le_mul_of_pos_left _ (by omega)
  obtain ⟨e, p₁, p₂, o, m, he, heE', ho, ho', hoe, hm⟩ :=
    hcomp x' y' E' p' hwin hne hx' hy' (by omega)
  have hmn : P + n * C₄ ≤ m := by
    by_contra! hlt
    have h1 : V * m ≤ V * (P + n * C₄) := Nat.mul_le_mul_left _ hlt.le
    have h2 : (n + 1) * K = (n + 1) * ((V + 1) * (C₄ + P + 1)) + (n + 1) * C + (n + 1) * L := by
      ring
    have h3 : C ≤ (n + 1) * C := Nat.le_mul_of_pos_left _ (by omega)
    have h4 : (n + 1) * (C₄ + P + 1) = n * C₄ + n * P + n + C₄ + P + 1 := by ring
    have h5 : V * (P + n * C₄) ≤ V * ((n + 1) * (C₄ + P + 1)) := Nat.mul_le_mul_left _ (by omega)
    have h6 : (n + 1) * ((V + 1) * (C₄ + P + 1)) =
      V * ((n + 1) * (C₄ + P + 1)) + (n + 1) * (C₄ + P + 1) := by ring
    omega
  -- Pull the axis of `e` back to the time `n₀`.
  have seg {u} (hu : u ∈ hull (ofVertex x') (ofVertex y')) : u ∈ hull (iter β n r₀) (iter β n s₀) :=
    mem_hull_of_between hon₁ hon₂ (mem_hull_ofVertex.mp hu)
  have hoe' := he.pow_mul_mem_hull ho hmn (seg ho') (seg hoe)
  obtain ⟨e₁, p₁', p₂', o₁, hee, he₁, ho₁, ho₁', ho₁''⟩ :=
    exists_pullback_iter hC₄ r₀ s₀ n he ho (seg ho') hoe'
  -- Two of the first `P + 1` translates agree modulo `z₀`.
  have hmem i (hi : i ≤ P) := he₁.pow_mul_mem_hull ho₁ hi ho₁' ho₁''
  have hclass i (hi : i ≤ P) : ∃ w ∈ hball.toFinset, ∃ j : ℤ, z₀ ^ j * w = e₁ ^ i * o₁ := by
    have hl : r₀ ∈ limitSet (.zpowers z₀) := mem_limitSet_zpowers hax.left hax.ne_one hax.smul_left
    have hl' : s₀ ∈ limitSet (.zpowers z₀) :=
      mem_limitSet_zpowers hax.right hax.ne_one hax.smul_right
    obtain ⟨_, ⟨j, rfl⟩, h⟩ := hD r₀ (.inl hl) s₀ (.inl hl') _ (hmem i hi)
    refine ⟨(z₀ ^ j)⁻¹ * (e₁ ^ i * o₁), ?_, j, by simp⟩
    rw [Set.Finite.mem_toFinset, Set.mem_ofPred_eq, ← len_mul_left (z₀ ^ j), mul_one,
      mul_inv_cancel_left, len_comm]
    exact h
  choose! w hwP j hwj using hclass
  obtain ⟨i, hi, i', hi', hii, hw⟩ := Finset.exists_ne_map_eq_of_card_lt_of_maps_to
    (s := Finset.range (P + 1)) (t := hball.toFinset) (f := w) (by simp [P])
    fun i hi ↦ hwP i (Finset.mem_range_succ_iff.mp hi)
  rw [Finset.mem_range_succ_iff] at hi hi'
  have hpows : e₁ ^ ((i : ℤ) - i') = z₀ ^ (j i - j i') := by
    have h1 := hwj i hi
    have h2 := hwj i' hi'
    rw [hw] at h1
    rw [zpow_sub, zpow_sub, zpow_natCast, zpow_natCast]
    calc e₁ ^ i * (e₁ ^ i')⁻¹ = e₁ ^ i * o₁ * (e₁ ^ i' * o₁)⁻¹ := by group
      _ = z₀ ^ j i * (z₀ ^ j i')⁻¹ := by rw [← h1, ← h2]; group
  -- So the iterate of `p` at the time of the failure has the other window as well.
  have hzn := isAxis_iter (β := β) hax n
  have hpow1 : e ^ ((i : ℤ) - i') = ((β ^ n) z₀) ^ (j i - j i') := by
    rw [← hee, ← map_zpow, hpows, map_zpow]
  have hne1 : e ^ ((i : ℤ) - i') ≠ 1 := by
    intro h
    have hinj := injective_zpow_iff_not_isOfFinOrder.mpr
      (show ¬IsOfFinOrder e from fun h ↦ he.ne_one ?_)
    · exact hii (by have := hinj (h.trans (zpow_zero e).symm); omega)
    · obtain ⟨n, hn, h⟩ := isOfFinOrder_iff_pow_eq_one.mp h
      exact pow_left_injective hn.ne' (h.trans (one_pow n).symm)
  have hfix := ((hpow1 ▸ hzn.zpow (hpow1 ▸ hne1) : IsAxis (e ^ ((i : ℤ) - i')) _ _)).map ha
  have hmemE : a (e ^ ((i : ℤ) - i')) ∈ windowStab q q E' := by
    rw [map_zpow]
    exact zpow_mem heE' _
  have hlim {ξ : Flow ι} (h1 : ξ.IsEnd) (h2 : a (e ^ ((i : ℤ) - i')) • ξ = ξ) :
      ξ ∈ limitSet (windowStab q q E') :=
    limitSet_mono (by simpa using hmemE) (mem_limitSet_zpowers h1 hfix.ne_one h2)
  refine hN (n₀ + n) (by omega) ⟨E', ⟨hwin.isWindow, hwin.not_isCyclic, ?_, ?_⟩, hne⟩
  · rw [← iter_add]
    exact hlim hfix.left hfix.smul_left
  · rw [← iter_add (r := s)]
    exact hlim hfix.right hfix.smul_right

/-- The form in which we use `exp:support`, the first assertion. No end of a support line lies in
the limit set of the stabilizer of a two-sided path. -/
theorem IsStationary.notMem_limitSet_pathStab (hbr : BrinkmannExpansion)
    (hS : IsSystem f t height) (hμ : IsStationary f t μ) (hE : IsPath f t E)
    (hcyc : ∀ n, ¬IsCyclic (windowStab n n E)) (hp : p ∈ supportLines μ) :
    p.1 ∉ limitSet (pathStab E) ∧ p.2 ∉ limitSet (pathStab E) := by
  have key {p : Flow ι × Flow ι} (hp : p ∈ supportLines μ) : p.2 ∉ limitSet (pathStab E) := by
    intro h
    have hne : pathStab E ≠ ⊥ := fun h' ↦ by rw [h', limitSet_bot] at h; exact h
    obtain ⟨p', hp', h₁, h₂⟩ := exists_mem_supportLines_of_mem_limitSet hμ.isLine
      (hS.exists_return hE hcyc hne).2.1 hp h
    obtain ⟨p'', hp'', g, hg, hgp⟩ :=
      hμ.exists_periodic_of_mem_pathStab hbr hS hE hcyc hp' h₁ h₂
    exact hμ.smul_ne hbr hS hp'' hg hgp
  exact ⟨key (swap_mem_supportLines hp), key hp⟩

/-- `exp:support`, the assertion on rational ends. No end of a support line is rational. -/
theorem IsStationary.not_isRational (hbr : BrinkmannExpansion) (hS : IsSystem f t height)
    (hμ : IsStationary f t μ) (hp : p ∈ supportLines μ) : ¬p.1.IsRational ∧ ¬p.2.IsRational := by
  have key {p : Flow ι × Flow ι} (hp : p ∈ supportLines μ) : ¬p.2.IsRational := by
    rintro ⟨h, g, hg, hgp⟩
    -- Move along the line towards the rational end.
    obtain ⟨p', hp', h₁, h₂⟩ := exists_mem_supportLines_of_mem_limitSet hμ.isLine
      (inferInstanceAs (IsMulFG (Subgroup.zpowers g))) hp (mem_limitSet_zpowers h hg hgp)
    rw [← setOf_smul_eq hg] at h₁ h₂
    exact hμ.smul_ne hbr hS hp' hg (Prod.ext h₁.2 h₂.2)
  exact ⟨key (swap_mem_supportLines hp), key hp⟩

end Gersten
