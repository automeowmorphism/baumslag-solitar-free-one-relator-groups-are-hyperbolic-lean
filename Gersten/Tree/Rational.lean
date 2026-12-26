module

public import Gersten.Tree.LimitSet
public import Mathlib.GroupTheory.SpecificGroups.Cyclic
import Mathlib.GroupTheory.FreeGroup.CyclicallyReduced
import Mathlib.SetTheory.Cardinal.Free

/-!
# Rational ends

An end is rational if a nontrivial element of the free group fixes it. A nontrivial element `g`
fixes exactly two ends, the limits of its powers.
-/

@[expose] public section

open Filter Topology
open scoped Pointwise

namespace Gersten.Flow

variable {κ ι : Type*}

/-- An end is rational if it is fixed by a nontrivial element. -/
def IsRational (ξ : Flow ι) : Prop := ξ.IsEnd ∧ ∃ g : FreeGroup ι, g ≠ 1 ∧ g • ξ = ξ

variable [DecidableEq ι] {ξ : Flow ι} {g : FreeGroup ι} {E : Subgroup (FreeGroup ι)}

/-- A limit of elements that commute with `g` is fixed by `g`. -/
lemma smul_eq_of_forall_commute [Finite ι] (hξ : ξ ∈ limitSet E) (hE : ∀ x ∈ E, g * x = x * g) :
    g • ξ = ξ := by
  ext1 a
  obtain ⟨x, hx, h⟩ := mem_closure_ofVertex.mp hξ.2 ({g⁻¹ * a} ∪ ({a} ∪ {x | len a x ≤ len 1 g}))
    ((Set.finite_singleton _).union ((Set.finite_singleton _).union (finite_setOf_len_le _ _)))
  rw [smul_apply, ← h _ (.inl rfl), ← h _ (.inr (.inl rfl)), ← dir_mul_left g, mul_inv_cancel_left,
    hE x hx]
  refine (dir_eq_of_len_lt (not_le.mp fun hc ↦ ?_)).symm
  rw [← len_mul_left x⁻¹ x, inv_mul_cancel, inv_mul_cancel_left] at hc
  exact hξ.1 x (h x (.inr (.inr hc)) ▸ dir_self x)

/-- Every limit point of a cyclic subgroup is rational. -/
theorem isRational_of_mem_limitSet [Finite ι] [IsCyclic E] (hξ : ξ ∈ limitSet E) :
    ξ.IsRational := by
  obtain ⟨g, hg⟩ := IsCyclic.exists_generator (α := E)
  refine ⟨hξ.1, g, fun h ↦ ?_, smul_eq_of_forall_commute hξ fun x hx ↦ ?_⟩
  · suffices E = ⊥ by simp [this, limitSet_bot] at hξ
    refine E.eq_bot_iff_forall.mpr fun x hx ↦ ?_
    obtain ⟨n, hn⟩ := hg ⟨x, hx⟩
    simpa [h] using congrArg Subtype.val hn.symm
  · obtain ⟨n, hn⟩ := hg ⟨x, hx⟩
    obtain rfl : (g : FreeGroup ι) ^ n = x := by simpa using congrArg Subtype.val hn
    exact (Commute.self_zpow _ n).eq

/-- An end fixed by `g ≠ 1` is a limit of powers of `g`. -/
lemma mem_limitSet_zpowers [Finite ι] (hξ : ξ.IsEnd) (hg : g ≠ 1) (h : g • ξ = ξ) :
    ξ ∈ limitSet (.zpowers g) := by
  -- The rays from `1` and from `g` merge, so `g` shifts the ray from `1`, up to a finite part.
  obtain ⟨m, n, hmn⟩ := hξ.exists_ray_eq 1 g
  have shift (k : ℕ) : ray ξ 1 (m + k) = g * ray ξ 1 (n + k) := by
    rw [hmn, ← smul_ray, h, mul_one]
  have power (a b : ℕ) (hab : a < b) (e : FreeGroup ι) (he : e ∈ Subgroup.zpowers g)
      (hs : ∀ k, ray ξ 1 (b + k) = e * ray ξ 1 (a + k)) : ξ ∈ limitSet (.zpowers g) := by
    have hp (k : ℕ) : ray ξ 1 (a + (b - a) * k) = e ^ k * ray ξ 1 a := by
      induction k with
      | zero => simp
      | succ k ih =>
        rw [pow_succ', mul_assoc, ← ih, ← hs]
        congr 1
        rw [Nat.mul_succ]
        omega
    have ht : Tendsto (fun k ↦ a + (b - a) * k) atTop atTop :=
      tendsto_atTop_mono (fun k ↦ (Nat.le_mul_of_pos_left k
        (Nat.sub_pos_of_lt hab)).trans (Nat.le_add_left _ _)) tendsto_id
    refine ⟨hξ, hξ.mem_closure_of_near (S := Set.range fun k ↦ ray ξ 1 (a + (b - a) * k))
      (mem_closure_of_tendsto ((tendsto_ray ξ 1).comp ht) (.of_forall fun k ↦ ⟨_, ⟨k, rfl⟩, rfl⟩))
      (len (ray ξ 1 a) 1) ?_⟩
    rintro _ ⟨k, rfl⟩
    refine ⟨e ^ k, pow_mem he k, ?_⟩
    simp only [hp]
    rw [← len_mul_left (e ^ k) _ 1, mul_one]
  rcases lt_trichotomy n m with hlt | rfl | hlt
  · exact power n m hlt g (Subgroup.mem_zpowers g) shift
  · exact absurd (by simpa using shift 0) hg
  · exact power m n hlt g⁻¹ (inv_mem (Subgroup.mem_zpowers g)) fun k ↦ by simp [shift]

/-- The ends fixed by `g ≠ 1` are the limits of its powers. -/
lemma setOf_smul_eq [Finite ι] (hg : g ≠ 1) :
    {ξ : Flow ι | ξ.IsEnd ∧ g • ξ = ξ} = limitSet (.zpowers g) := by
  refine Set.Subset.antisymm (fun ξ hξ ↦ mem_limitSet_zpowers hξ.1 hg hξ.2) fun ξ hξ ↦
    ⟨hξ.1, smul_eq_of_forall_commute hξ ?_⟩
  rintro _ ⟨n, rfl⟩
  exact (Commute.self_zpow _ n).eq

/-- The Cayley tree of `ℤ` is a line, so it has two ends. -/
private lemma ncard_ends_unit : {ξ : Flow Unit | ξ.IsEnd}.ncard = 2 := by
  let c (b : Bool) : Flow Unit := ⟨fun _ ↦ some ((), b), fun _ a ↦ by
    rcases a with ⟨⟨⟩, a⟩; cases a <;> cases b <;> simp [Letter.bar]⟩
  have hc : Function.Injective c := fun b b' h ↦ by
    simpa [c] using congrArg (fun f : Flow Unit ↦ f.toFun 1) h
  have : {ξ : Flow Unit | ξ.IsEnd} = Set.range c := by
    refine Set.Subset.antisymm (fun ξ hξ ↦ ?_) ?_
    · obtain ⟨a, ha⟩ := Option.ne_none_iff_exists'.mp (hξ 1)
      have step (v : FreeGroup Unit) (a' : Letter Unit) (h : ξ v = some a) :
          ξ (v * gen a') = some a := by
        obtain ⟨b, hb⟩ := Option.ne_none_iff_exists'.mp (hξ (v * gen a'))
        rw [hb]
        have ht (x y : Letter Unit) : x = y ∨ x = y.bar := by
          rcases x with ⟨⟨⟩, x⟩; rcases y with ⟨⟨⟩, y⟩; cases x <;> cases y <;> simp [Letter.bar]
        rcases ht b a with rfl | rfl
        · rfl
        · rcases ht a' a with rfl | rfl
          · exact absurd hb (ξ.eq_some_iff.mp h)
          · rw [← hb]
            exact ξ.eq_some_iff.mpr (by simp [h])
      refine ⟨a.2, ext' fun v ↦ ?_⟩
      change some a = _
      rw [← v.mk_toWord]
      induction v.toWord using List.reverseRecOn with
      | nil => exact ha.symm
      | append_singleton l b ih => exact FreeGroup.mul_mk ▸ (step _ b ih.symm).symm
    · rintro _ ⟨b, rfl⟩ v h
      cases h
  rw [this, ← Set.image_univ, Set.ncard_image_of_injective _ hc]
  simp

/-- A nontrivial element fixes exactly two ends, those of its axis. -/
theorem ncard_setOf_smul_eq [Finite ι] (hg : g ≠ 1) :
    {ξ : Flow ι | ξ.IsEnd ∧ g • ξ = ξ}.ncard = 2 := by
  let θ : FreeGroup Unit →* FreeGroup ι := FreeGroup.lift fun _ ↦ g
  have hθ : Function.Injective θ := by
    refine (injective_iff_map_eq_one θ).mpr fun x hx ↦ ?_
    obtain ⟨n, rfl⟩ := FreeGroup.freeGroupUnitEquivInt.symm.surjective x
    change θ (.of () ^ n) = 1 at hx
    change FreeGroup.of () ^ n = 1
    by_contra hn
    have hn : n ≠ 0 := by rintro rfl; simp at hn
    exact hg ((zpow_left_inj hn).mp (by simpa [θ] using hx))
  have : θ.range = .zpowers g := by
    rw [MonoidHom.range_eq_map, ← FreeGroup.closure_range_of, MonoidHom.map_closure,
      Subgroup.zpowers_eq_closure, ← Set.range_comp]
    congr 1
    ext
    simp [θ, eq_comm]
  rw [setOf_smul_eq hg, ← this, limitSet_range hθ,
    Set.ncard_image_of_injective _ (map_injective hθ), ncard_ends_unit]

/-- There are only countably many rational ends. -/
theorem countable_setOf_isRational [Finite ι] : {ξ : Flow ι | ξ.IsRational}.Countable := by
  have : {ξ : Flow ι | ξ.IsRational} ⊆
      ⋃ g ∈ {g : FreeGroup ι | g ≠ 1}, {ξ : Flow ι | ξ.IsEnd ∧ g • ξ = ξ} := by
    rintro ξ ⟨hξ, g, hg, h⟩
    exact Set.mem_biUnion hg ⟨hξ, h⟩
  refine Set.Countable.mono this ((Set.to_countable _).biUnion fun g hg ↦ ?_)
  exact (Set.finite_of_ncard_ne_zero (by simp [ncard_setOf_smul_eq hg])).countable

/-- If `g ≠ 1` fixes a limit point of a finitely generated subgroup `E`, then a power of `g` lies
in `E`. -/
theorem exists_pow_mem [Finite ι] (hE : E.FG) (hξ : ξ ∈ limitSet E) (hg : g ≠ 1)
    (h : g • ξ = ξ) : ∃ n ≥ 1, g ^ n ∈ E := by
  have hmem : ξ ∈ limitSet (.zpowers g ⊓ E) := by
    rw [limitSet_inf (inferInstanceAs (IsMulFG _)) hE]
    exact ⟨mem_limitSet_zpowers hξ.1 hg h, hξ⟩
  obtain ⟨⟨x, ⟨n, rfl⟩, hx⟩, hx1⟩ := Subgroup.ne_bot_iff_exists_ne_one.mp
    fun (hb : .zpowers g ⊓ E = ⊥) ↦ by simp [hb, limitSet_bot] at hmem
  have hn : n ≠ 0 := by rintro rfl; simp at hx1
  refine ⟨n.natAbs, Int.natAbs_pos.mpr hn, ?_⟩
  rcases n.natAbs_eq with h | h
  · rw [← zpow_natCast, ← h]
    exact hx
  · rw [← zpow_natCast, ← inv_mem_iff, ← zpow_neg, ← h]
    exact hx

/-- The boundary map preserves and reflects rationality of ends. -/
theorem isRational_map [Finite ι] [Finite κ] [DecidableEq κ] {θ : FreeGroup κ →* FreeGroup ι}
    (hθ : Function.Injective θ) {ξ : Flow κ} : (map θ hθ ξ).IsRational ↔ ξ.IsRational := by
  refine ⟨fun ⟨hξ, g, hg, h⟩ ↦ ?_, fun ⟨hξ, g, hg, h⟩ ↦
    ⟨(isEnd_map hθ).mpr hξ, θ g, (map_ne_one_iff θ hθ).mpr hg, by rw [← Flow.map_smul, h]⟩⟩
  have hξ' := (isEnd_map hθ).mp hξ
  obtain ⟨n, hn, x, hx⟩ := exists_pow_mem (E := θ.range)
    (inferInstanceAs (IsMulFG _))
    (limitSet_range hθ ▸ Set.mem_image_of_mem _ hξ') hg h
  refine ⟨hξ', x, ?_, map_injective hθ ?_⟩
  · rintro rfl
    rw [map_one] at hx
    exact hg ((pow_eq_one_iff_left (by omega)).mp hx.symm)
  · rw [Flow.map_smul, hx]
    exact MulAction.mem_stabilizer_iff.mp (pow_mem (MulAction.mem_stabilizer_iff.mpr h) n)

end Gersten.Flow
