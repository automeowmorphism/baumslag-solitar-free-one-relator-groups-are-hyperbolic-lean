module

public import Gersten.External.Collins.Statement
public import Mathlib.GroupTheory.Coset.Defs
import Mathlib.GroupTheory.FreeGroup.Reduce

/-!
# Chains of paths in the Cayley graph

The edges of the Cayley graph of `G = ⟨ι | r⟩` are pairs `(u, a)`, from `u` to `ua`. We multiply
labels of edges along paths, and we count edges modulo a subgroup `Z` that acts on the left.
-/

public section

namespace Gersten.Collins

variable {ι : Type} {r : FreeGroup ι} {K L : Type} [Group K] [Group L]

/-- Follow the edge `a` and multiply by its label. -/
@[expose] def stepPerm (lab : PresentedGroup {r} → ι → K) (a : ι) :
    Equiv.Perm (PresentedGroup {r} × K) where
  toFun x := (x.1 * .of a, x.2 * lab x.1 a)
  invFun x := (x.1 * (.of a)⁻¹, x.2 * (lab (x.1 * (.of a)⁻¹) a)⁻¹)
  left_inv x := by simp
  right_inv x := by simp

/-- Follow the path of a word. -/
@[expose] def walk (lab : PresentedGroup {r} → ι → K) :
    FreeGroup ι →* (Equiv.Perm (PresentedGroup {r} × K))ᵐᵒᵖ :=
  FreeGroup.lift fun a ↦ .op (stepPerm lab a)

/-- The product of the labels along the path of `s` that starts at `v`. -/
@[expose] def hol (lab : PresentedGroup {r} → ι → K) (v : PresentedGroup {r}) (s : FreeGroup ι) :
    K :=
  ((walk lab s).unop (v, 1)).2

variable (lab : PresentedGroup {r} → ι → K) (v : PresentedGroup {r})

lemma walk_apply (s : FreeGroup ι) (k : K) :
    (walk lab s).unop (v, k) = (v * PresentedGroup.mk {r} s, k * hol lab v s) := by
  suffices h : ∀ v k, (walk lab s).unop (v, k) = (v * PresentedGroup.mk {r} s,
      k * ((walk lab s).unop (v, 1)).2) from h v k
  induction s using FreeGroup.induction_on with
  | one => simp
  | of a => simp [walk, stepPerm, PresentedGroup.of]
  | inv_of a h => simp [walk, stepPerm, PresentedGroup.of, Equiv.Perm.inv_def]
  | mul s t hs ht =>
    intro v k
    simp only [map_mul, MulOpposite.unop_mul, Equiv.Perm.mul_apply]
    rw [hs, ht, hs v 1, ht _ (1 * _)]
    simp [mul_assoc]

@[simp] lemma hol_one : hol lab v 1 = 1 := by simp [hol]

@[simp] lemma hol_of (a : ι) : hol lab v (.of a) = lab v a := by simp [hol, walk, stepPerm]

lemma hol_mul (s t : FreeGroup ι) :
    hol lab v (s * t) = hol lab v s * hol lab (v * PresentedGroup.mk {r} s) t := by
  rw [hol, map_mul, MulOpposite.unop_mul, Equiv.Perm.mul_apply, walk_apply, walk_apply, one_mul]

lemma hol_inv (s : FreeGroup ι) :
    hol lab v s⁻¹ = (hol lab (v * (PresentedGroup.mk {r} s)⁻¹) s)⁻¹ := by
  rw [eq_inv_iff_mul_eq_one, ← map_inv, ← hol_mul, inv_mul_cancel, hol_one]

variable {lab v}

lemma map_hol (f : K →* L) (s : FreeGroup ι) :
    f (hol lab v s) = hol (fun u a ↦ f (lab u a)) v s := by
  induction s using FreeGroup.induction_on generalizing v with
  | one => simp
  | of a => simp
  | inv_of a => simp [hol_inv]
  | mul s t hs ht => simp [hol_mul, hs, ht]

/-- The label `p(u)⁻¹ p(ua)` telescopes. -/
lemma hol_gauge (p : PresentedGroup {r} → K) (s : FreeGroup ι) :
    hol (fun u a ↦ (p u)⁻¹ * p (u * .of a)) v s = (p v)⁻¹ * p (v * PresentedGroup.mk {r} s) := by
  induction s using FreeGroup.induction_on generalizing v with
  | one => simp
  | of a => simp [PresentedGroup.of]
  | inv_of a h => simp [hol_inv, h]
  | mul s t hs ht => simp [hol_mul, hs, ht, mul_assoc]

@[simp] lemma hol_const_one (s : FreeGroup ι) : hol (fun _ _ ↦ (1 : K)) v s = 1 := by
  simpa using hol_gauge (v := v) (fun _ ↦ (1 : K)) s

lemma hol_smul {g : PresentedGroup {r}} (h : ∀ u a, lab (g * u) a = lab u a) (s : FreeGroup ι) :
    hol lab (g * v) s = hol lab v s := by
  induction s using FreeGroup.induction_on generalizing v with
  | one => simp
  | of a => simp [h]
  | inv_of a h' => simp [hol_inv, mul_assoc, h]
  | mul s t hs ht => simp [hol_mul, hs, ht, mul_assoc]

/-- A path with letters in `S` only sees the labels of edges with letters in `S`. -/
lemma hol_congr {lab' : PresentedGroup {r} → ι → K} {S : Set ι} {s : FreeGroup ι}
    (hs : s ∈ Subgroup.closure (FreeGroup.of '' S))
    (h : ∀ u ∈ letterSubgroup r S, ∀ a ∈ S, lab (v * u) a = lab' (v * u) a) :
    hol lab v s = hol lab' v s := by
  have key : ∀ u ∈ letterSubgroup r S, hol lab (v * u) s = hol lab' (v * u) s := by
    have hmem {t} (ht : t ∈ Subgroup.closure (FreeGroup.of '' S)) :
        PresentedGroup.mk {r} t ∈ letterSubgroup r S := by
      rw [letterSubgroup_eq_map]
      exact Subgroup.mem_map_of_mem _ ht
    induction hs using Subgroup.closure_induction with
    | mem x hx =>
      obtain ⟨a, ha, rfl⟩ := hx
      intro u hu
      simp [h u hu a ha]
    | one => simp
    | mul s t hs ht ihs iht =>
      intro u hu
      rw [hol_mul, hol_mul, ihs u hu, mul_assoc, iht _ (mul_mem hu (hmem hs))]
    | inv s hs ih =>
      intro u hu
      rw [hol_inv, hol_inv, mul_assoc, ih _ (mul_mem hu (inv_mem (hmem hs)))]
  simpa using key 1 (one_mem _)

end Gersten.Collins
