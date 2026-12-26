module

public import Gersten.External.Quasiconvex.Limit
public import Gersten.External.Quasiconvex.NoLadder
import Mathlib.Tactic.Group

/-!
# Infinite strips do not exist

An infinite strip is a ladder. Since its windows have large stabilizers, all its edges point in the
same direction, and we can apply the theorem on ladders to `t` or to `t⁻¹`.
-/

public section

open HNNExtension

open scoped Pointwise

namespace Gersten

section System

variable {ι G : Type*} [Group G] {f : FreeGroup ι →* G} {t : G} {height : G →* Multiplicative ℤ}

lemma IsSystem.inv (h : IsSystem f t height) : IsSystem f t⁻¹ height⁻¹ where
  injective := h.injective
  height_apply x := by simp [h.height_apply]
  height_t := by simp [h.height_t]
  inert_left := h.inert_right
  inert_right := by simpa using h.inert_left
  not_commensurates hc v hv m n hm hn := h.not_commensurates hc (by simpa using hv) hm hn

variable [Finite ι] [DecidableEq ι]

omit [Finite ι] in
/-- Points that are close in one row are close in the next one. -/
private lemma exists_len_le {f : FreeGroup ι →* G} (hf : Function.Injective f) {S : Set G}
    [Finite ι] (hS : S.Finite) (r : ℕ) : ∃ R, r ≤ R ∧ ∀ w w', ∀ s ∈ S, ∀ s' ∈ S,
      (s * f w' = f w * s' ∨ f w' * s' = s * f w) → len 1 w ≤ r → len 1 w' ≤ R := by
  have hB := (finite_setOf_len_le (1 : FreeGroup ι) r).image f
  have hT : (f ⁻¹' ((S⁻¹ * f '' {w | len 1 w ≤ r} * S) ∪
      (S * f '' {w | len 1 w ≤ r} * S⁻¹))).Finite :=
    Set.Finite.preimage hf.injOn (((hS.inv.mul hB).mul hS).union ((hS.mul hB).mul hS.inv))
  obtain ⟨R, hR⟩ := (hT.image fun w ↦ len 1 w).bddAbove
  refine ⟨max r R, le_max_left _ _, fun w w' s hs s' hs' h hw ↦ le_max_of_le_right ?_⟩
  refine hR ⟨w', ?_, rfl⟩
  have hw : f w ∈ f '' {w | len 1 w ≤ r} := ⟨w, hw, rfl⟩
  obtain h | h := h
  · have := Set.mul_mem_mul (Set.mul_mem_mul (Set.inv_mem_inv.mpr hs) hw) hs'
    rw [mul_assoc s⁻¹ (f w), ← h, inv_mul_cancel_left] at this
    exact .inl this
  · have := Set.mul_mem_mul (Set.mul_mem_mul hs hw) (Set.inv_mem_inv.mpr hs')
    rw [← h, mul_inv_cancel_right] at this
    exact .inr this

omit [Finite ι] in
/-- Points that are close in one row are close in any other row. -/
lemma exists_len_le_of_step {f : FreeGroup ι →* G} (hf : Function.Injective f) {S : Set G}
    [Finite ι] (hS : S.Finite) {v : ℕ → G} {x : ℕ → ℤ → FreeGroup ι}
    (h : ∀ j k, (pt f v x j k)⁻¹ * pt f v x (j + 1) k ∈ S) (j r : ℕ) :
    ∃ R, ∀ a b, (len (x 0 a) (x 0 b) ≤ r → len (x j a) (x j b) ≤ R) ∧
      (len (x j a) (x j b) ≤ r → len (x 0 a) (x 0 b) ≤ R) := by
  have key (j) (a b) : ∃ s ∈ S, ∃ s' ∈ S,
      s * f ((x (j + 1) a)⁻¹ * x (j + 1) b) = f ((x j a)⁻¹ * x j b) * s' := by
    refine ⟨_, h j a, _, h j b, ?_⟩
    simp only [pt, map_mul, map_inv]
    group
  have e (j a b) : len 1 ((x j a)⁻¹ * x j b) = len (x j a) (x j b) := by
    rw [← len_mul_left (x j a), mul_one, mul_inv_cancel_left]
  induction j generalizing r with
  | zero => exact ⟨r, fun a b ↦ ⟨id, id⟩⟩
  | succ j ih =>
    obtain ⟨R₁, h₁⟩ := ih r
    obtain ⟨R₂, -, h₂⟩ := exists_len_le hf hS R₁
    obtain ⟨R₃, -, h₃⟩ := exists_len_le hf hS r
    obtain ⟨R₄, h₄⟩ := ih R₃
    refine ⟨max R₂ R₄, fun a b ↦ ⟨fun h ↦ le_max_of_le_left ?_, fun h ↦ le_max_of_le_right ?_⟩⟩
    · obtain ⟨s, hs, s', hs', h₅⟩ := key j a b
      rw [← e]
      exact h₂ _ _ s hs s' hs' (.inl h₅) (by rw [e]; exact (h₁ a b).1 h)
    · obtain ⟨s, hs, s', hs', h₅⟩ := key j a b
      refine (h₄ a b).2 ?_
      rw [← e]
      exact h₃ _ _ s hs s' hs' (.inr h₅.symm) (by rwa [e])

end System

variable {H : Type*} [Group H] {A B : Subgroup H} {φ : A ≃* B} {P : Subgroup H} {ι : Type*}
  [Finite ι] [DecidableEq ι] {e : FreeGroup ι ≃* A} {d : H → H → ℕ} {δ M κ K C : ℕ} {l : ℕ → ℕ}
  {v : ℕ → HNNExtension H A B φ} {ε : ℕ → Bool} {x : ℕ → ℤ → FreeGroup ι}

/-- An infinite strip is a ladder. -/
private lemma exists_isLadder (hd : ∀ r, {x | d 1 x ≤ r}.Finite)
    (h : ∀ n, IsPiece φ P e d K C l n v ε x) :
    ∃ C₂, IsLadder (edgeHom φ e) (steps φ d K) C C₂ l v x := by
  have hstep (j k) : (pt (edgeHom φ e) v x j k)⁻¹ * pt (edgeHom φ e) v x (j + 1) k ∈
      steps φ d K := by
    obtain ⟨g, hg, hg'⟩ := (h (j + 1 + k.natAbs)).step j (by omega) k (by omega) (by omega)
    exact ⟨g, _, _, hg, hg'⟩
  have hlen := exists_len_le_of_step edgeHom_injective (finite_steps hd K) hstep
  -- the ends of the rows
  have hfar (j N : ℕ) : ∃ m : ℕ, N ≤ len (x j 0) (x j m) ∧ N ≤ len (x j 0) (x j (-m : ℤ)) := by
    obtain ⟨R, hR⟩ := hlen j N
    have h₁ (i i' : ℤ) (hi : i ≤ i') (hi' : i' = i + (K * R + K + 1 : ℕ)) :
        R < len (x 0 i) (x 0 i') := by
      by_contra! h₂
      have h₃ := (h (i.natAbs + i'.natAbs)).far i i' (by omega) hi (by omega)
      have h₄ := Nat.mul_le_mul_left K h₂
      rw [hi'] at h₃ h₄
      push_cast at h₃
      zify at h₄
      omega
    refine ⟨K * R + K + 1, ?_, ?_⟩ <;> by_contra! h₂
    · have := (hR _ _).2 h₂.le
      have := h₁ 0 _ (by omega) (zero_add _).symm
      omega
    · have := (hR _ _).2 h₂.le
      have := h₁ (-(K * R + K + 1 : ℕ)) 0 (by omega) (by omega)
      rw [len_comm] at this
      omega
  -- the jumps
  have hjump : ∃ C₂, ∀ j k, len (x j k) (x j (k + 1)) ≤ C₂ := by
    choose R hR using fun j ↦ hlen j K
    refine ⟨C + ∑ j ∈ Finset.range (l K), R j, fun j k ↦ ?_⟩
    have h₁ := (h (j + 1 + k.natAbs)).jump k (by omega) (by omega)
    obtain hj | hj := lt_or_ge j (l K)
    · have h₂ := (hR j k (k + 1)).1 h₁
      have h₃ := Finset.single_le_sum (f := R) (fun _ _ ↦ Nat.zero_le _) (Finset.mem_range.mpr hj)
      omega
    · have h₂ := (h (j + 1 + k.natAbs)).contract K 0 j k (k + 1) (by omega) (by omega) (by omega)
        (by omega) (by omega) h₁ hj
      rw [zero_add] at h₂
      omega
  obtain ⟨C₂, hC₂⟩ := hjump
  refine ⟨C₂, fun j ↦ ⟨fun {a b c} hab hbc ↦ ?_, hC₂ j⟩, fun j N ↦ ?_, fun j N ↦ ?_, hstep,
    fun r i j a b hr hi ↦ ?_⟩
  · exact (h (j + a.natAbs + c.natAbs)).add j (by omega) a b c (by omega) hab hbc (by omega)
  · obtain ⟨m, hm, -⟩ := hfar j N
    exact ⟨m, by omega, hm⟩
  · obtain ⟨m, -, hm⟩ := hfar j N
    exact ⟨-m, by omega, hm⟩
  · exact (h (j + i + a.natAbs + b.natAbs)).contract r j i a b (by omega) (by omega) (by omega)
      (by omega) (by omega) hr hi

omit [Finite ι] [DecidableEq ι] in
private lemma mem_edgeGroup (ε : Bool) : edgeGroup A B ε ∈ ({A, B} : Set (Subgroup H)) := by
  cases ε <;> simp [edgeGroup]

omit [Finite ι] [DecidableEq ι] in
/-- If the stabilizer of two consecutive edges is not cyclic, then the edges point in the same
direction. -/
private lemma exists_eq_of_not_isCyclic (hR : IsRestricted A B φ) {h : H} {i : ℕ}
    (hv : v (i + 1) = v i * (outLetter φ (ε i) * of h * inLetter φ (ε (i + 1))))
    (hcyc : ¬IsCyclic (windowStab 1 0 (ladderWindow (edgeHom φ e) v i 1 1))) :
    ∃ w w', v (i + 1) = v i * edgeHom φ e w * (outLetter φ (ε i) * inLetter φ (ε (i + 1))) *
      edgeHom φ e w' := by
  have h₁ := (hR.isCyclic_or_mem _ (mem_edgeGroup (!ε (i + 1))) _ (mem_edgeGroup (ε i))
    h⁻¹).resolve_left
    fun hc ↦ hcyc <| by
      let W := windowStab 1 0 (ladderWindow (edgeHom φ e) v i 1 1)
      let g := (edge φ e (!ε (i + 1))).comp W.subtype
      have hg (y : W) : g y ∈ edgeGroup A B (!ε (i + 1)) ⊓
          MulAut.conj h⁻¹ • edgeGroup A B (ε i) := by
        refine Subgroup.mem_inf.mpr ⟨by rw [← range_edge (φ := φ) (e := e)]; exact ⟨_, rfl⟩, ?_⟩
        have h₂ := mem_windowStab_ladderWindow.mp y.2 0 (by omega)
        rw [one_mul, inv_one, mul_one, add_zero, eq_comm, QuotientGroup.eq] at h₂
        obtain ⟨w, hw⟩ := h₂
        rw [Subgroup.mem_pointwise_smul_iff_inv_smul_mem, ← range_edge (φ := φ) (e := e)]
        refine ⟨w, of_injective φ ?_⟩
        have h₃ := edge_mul_inLetter (φ := φ) (e := e) (ε (i + 1)) y
        have h₄ := edgeHom_mul_outLetter (φ := φ) (e := e) (ε i) w
        rw [← eq_mul_inv_iff_mul_eq] at h₃
        rw [← inv_mul_eq_iff_eq_mul, hw, hv] at h₄
        rw [← h₄, ← map_inv]
        change _ = of (h⁻¹⁻¹ * edge φ e (!ε (i + 1)) y * h⁻¹⁻¹⁻¹)
        simp only [map_mul, map_inv, h₃]
        group
      have hg' : Function.Injective (g.codRestrict _ hg) := by
        intro y y' hy
        exact Subtype.ext (edge_injective φ e _ (congrArg Subtype.val hy))
      exact isCyclic_of_injective _ hg'
  obtain ⟨b, hb, a, ha, hab⟩ := Set.mem_mul.mp h₁
  rw [← range_edge (φ := φ) (e := e)] at ha hb
  obtain ⟨w', rfl⟩ := hb
  obtain ⟨w, rfl⟩ := ha
  refine ⟨w⁻¹, w'⁻¹, ?_⟩
  have h₂ : h = edge φ e (ε i) w⁻¹ * edge φ e (!ε (i + 1)) w'⁻¹ := by
    rw [← inv_inj, ← hab]
    simp
  rw [hv, h₂, map_mul]
  simp only [mul_assoc, edge_mul_inLetter]
  rw [← mul_assoc (edgeHom φ e w⁻¹), edgeHom_mul_outLetter]
  simp only [mul_assoc]

/-- There is no infinite strip. -/
theorem false_of_isPiece (hR : IsRestricted A B φ) (hBS : BSFree (HNNExtension H A B φ))
    (hd : ∀ r, {x | d 1 x ≤ r}.Finite) {dG : HNNExtension H A B φ → HNNExtension H A B φ → ℕ}
    {δG : ℕ} (hdG : IsGroupDist dG δG) (hcyc : ∀ c, ∃ κ, IsUndistorted dG κ c)
    (hM : ∀ g ∉ withT φ P, IsCyclic ↥(withT φ P ⊓ MulAut.conj g • withT φ P))
    (h : ∀ n, IsPiece φ P e d K C l n v ε x) : False := by
  obtain ⟨C₂, hL⟩ := exists_isLadder hd h
  obtain ⟨height, hsys⟩ := hR.exists_isSystem e hBS
  have hlevel (j) : edgeLevel φ P (v j) = j := by
    have h₁ := (h j).level_in j le_rfl
    have h₂ := (h j).level_out j le_rfl
    rw [edgeLevel]
    cases hε : ε j <;> simp only [hε, inLetter, outLetter, ite_true, ite_false, Bool.false_eq_true,
      inv_one, mul_one] at h₁ h₂ <;> omega
  have hstep (j) : ∃ w w', v (j + 1) = v j * edgeHom φ e w *
      (outLetter φ (ε j) * inLetter φ (ε (j + 1))) * edgeHom φ e w' := by
    obtain ⟨g, -, hg⟩ := (h (j + 1)).step j (by omega) 0 (by omega) (by omega)
    rw [(h (j + 1)).one j (by omega), (h (j + 1)).one (j + 1) le_rfl, map_one, mul_one, mul_one,
      inv_mul_eq_iff_eq_mul] at hg
    exact exists_eq_of_not_isCyclic hR hg (hL.not_isCyclic_windowStab (finite_steps hd K)
      edgeHom_injective hdG.hyp hdG.mul_left hcyc j 1)
  have hsign (j) : ε (j + 1) = ε j := by
    obtain ⟨w, w', h₁⟩ := hstep j
    by_contra hne
    have h₂ : outLetter φ (ε j) * inLetter φ (ε (j + 1)) = 1 := by
      cases h₃ : ε j <;> cases h₄ : ε (j + 1) <;> simp_all [outLetter, inLetter]
    have h₃ := hlevel (j + 1)
    rw [h₁, h₂, mul_one, edgeLevel_mul_edgeHom, edgeLevel_mul_edgeHom, hlevel] at h₃
    omega
  have hsign (j) : ε j = ε 0 := by
    induction j with
    | zero => rfl
    | succ j ih => rw [hsign, ih]
  have he (j) : ∃ p,
      ((v (j + 1) : HNNExtension H A B φ) : HNNExtension H A B φ ⧸ (edgeHom φ e).range) =
      (v j * edgeHom φ e p * stableLetter φ (ε 0) : HNNExtension H A B φ) := by
    obtain ⟨w, w', h₁⟩ := hstep j
    refine ⟨w, ?_⟩
    rw [hsign, hsign (j + 1)] at h₁
    rw [h₁, eq_comm, QuotientGroup.eq]
    refine ⟨w', ?_⟩
    cases ε 0 <;> simp only [outLetter, inLetter, stableLetter, ite_true, ite_false,
      Bool.false_eq_true] <;> group
  have hbase (k) : ∃ μ ∈ withT φ P, μ⁻¹ * pt (edgeHom φ e) v x 0 k ∈ starts φ d K := by
    obtain ⟨g, hg, hg'⟩ := (h k.natAbs).base k (by omega) (by omega)
    exact ⟨_, hg', g, _, hg, by rw [pt, mul_inv_rev, inv_inv, inv_mul_cancel_right]⟩
  have hinj : ∀ μ ∈ withT φ P, ∀ i i', ((μ * v i : HNNExtension H A B φ) :
      HNNExtension H A B φ ⧸ (edgeHom φ e).range) = v i' → i = i' := by
    intro μ hμ i i' hi
    obtain ⟨w, hw⟩ := QuotientGroup.eq.mp hi
    rw [eq_inv_mul_iff_mul_eq] at hw
    rw [← hlevel i, ← hlevel i', ← hw, edgeLevel_mul_edgeHom, edgeLevel_mul hμ]
  cases hε : ε 0
  · rw [hε] at he
    exact hL.false hsys.inv (finite_steps hd K) he hdG.hyp hdG.mul_left hcyc (finite_starts hd K)
      hbase hinj hM
  · rw [hε] at he
    exact hL.false hsys (finite_steps hd K) he hdG.hyp hdG.mul_left hcyc (finite_starts hd K)
      hbase hinj hM

end Gersten
