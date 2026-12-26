module

public import Gersten.Tree.Dir
public import Mathlib.Topology.Compactness.Compact
public import Mathlib.Topology.Separation.Hausdorff
import Mathlib.Basic.Finite.Prod
import Mathlib.Data.Fintype.Option
import Mathlib.Topology.Separation.Connected

/-!
# Vertices and ends of the Cayley tree

A vertex or an end `f` of the tree is determined by the direction `f v` from each vertex `v`
towards it. We call such a family of directions a flow. For a vertex the direction is `none` at the
vertex itself, and an end has a direction everywhere. The flows form a compact space, the usual
compactification of the tree.
-/

@[expose] public section

namespace Gersten

variable (ι : Type*)

/-- A vertex or an end of the Cayley tree, given by the direction towards it from each vertex.
Each edge is pointed along by exactly one of its two ends. -/
@[ext]
structure Flow where
  toFun : FreeGroup ι → Option (Letter ι)
  toFun_eq_some_iff' : ∀ v a, toFun v = some a ↔ toFun (v * gen a) ≠ some a.bar

namespace Flow

variable {ι}

instance : FunLike (Flow ι) (FreeGroup ι) (Option (Letter ι)) where
  coe := toFun
  coe_injective _ _ := Flow.ext

lemma eq_some_iff (f : Flow ι) {v : FreeGroup ι} {a : Letter ι} :
    f v = some a ↔ f (v * gen a) ≠ some a.bar := f.toFun_eq_some_iff' v a

@[ext]
lemma ext' {f g : Flow ι} (h : ∀ v, f v = g v) : f = g := DFunLike.ext f g h

/-- Flows are compared through finitely many vertices at a time. -/
instance : TopologicalSpace (Flow ι) :=
  ⨅ v, .induced (fun f ↦ f v) ⊥

instance : MulAction (FreeGroup ι) (Flow ι) where
  smul g f := ⟨fun v ↦ f (g⁻¹ * v), fun v a ↦ by rw [f.eq_some_iff, mul_assoc]⟩
  one_smul f := by ext1 v; change f (1⁻¹ * v) = f v; simp
  mul_smul g h f := by
    ext1 v; change f ((g * h)⁻¹ * v) = f (h⁻¹ * (g⁻¹ * v)); simp [mul_assoc]

@[simp] lemma smul_apply (g : FreeGroup ι) (f : Flow ι) (v : FreeGroup ι) :
    (g • f) v = f (g⁻¹ * v) := rfl

/-- A flow is an end if it has a direction at every vertex. -/
def IsEnd (f : Flow ι) : Prop := ∀ v, f v ≠ none

lemma isEnd_smul {g : FreeGroup ι} {f : Flow ι} : (g • f).IsEnd ↔ f.IsEnd :=
  ⟨fun h v ↦ by simpa using h (g * v), fun h v ↦ h (g⁻¹ * v)⟩

lemma isOpen_setOf_apply (v : FreeGroup ι) (s : Set (Option (Letter ι))) :
    IsOpen {f : Flow ι | f v ∈ s} := by
  have h : (⨅ v, .induced (fun f : Flow ι ↦ f v) ⊥ : TopologicalSpace (Flow ι)) ≤
    .induced (fun f ↦ f v) ⊥ := iInf_le _ v
  exact h _ ⟨s, trivial, rfl⟩

lemma isClopen_setOf_apply (v : FreeGroup ι) (s : Set (Option (Letter ι))) :
    IsClopen {f : Flow ι | f v ∈ s} :=
  ⟨⟨isOpen_setOf_apply v sᶜ⟩, isOpen_setOf_apply v s⟩

lemma isClosed_setOf_isEnd : IsClosed {f : Flow ι | f.IsEnd} := by
  simp only [IsEnd, Set.ofPred_forall]
  exact isClosed_iInter fun v ↦ (isClopen_setOf_apply v {none}ᶜ).1

instance : T2Space (Flow ι) where
  t2 f g h := by
    obtain ⟨v, hv⟩ : ∃ v, f v ≠ g v := by
      by_contra! hc
      exact h (ext' hc)
    exact ⟨_, _, isOpen_setOf_apply v {f v}, isOpen_setOf_apply v {f v}ᶜ, rfl, hv.symm,
      Set.disjoint_left.mpr fun _ h h' ↦ h' h⟩

instance [Finite ι] : CompactSpace (Flow ι) := by
  let _ : TopologicalSpace (Option (Letter ι)) := ⊥
  have : DiscreteTopology (Option (Letter ι)) := ⟨rfl⟩
  have hind : Topology.IsInducing (fun (f : Flow ι) v ↦ f v) := by
    refine ⟨?_⟩
    simp only [Pi.topologicalSpace, induced_iInf, induced_compose]
    rfl
  refine Topology.IsClosedEmbedding.compactSpace (f := fun (f : Flow ι) v ↦ f v)
    ⟨⟨hind, DFunLike.coe_injective⟩, ?_⟩
  have : Set.range (fun (f : Flow ι) v ↦ f v) =
      ⋂ (v) (a), {f | f v = some a ↔ f (v * gen a) ≠ some a.bar} := by
    ext f
    simp only [Set.mem_range, Set.mem_iInter, Set.mem_ofPred_eq]
    exact ⟨by rintro ⟨f, rfl⟩ v a; exact f.eq_some_iff, fun h ↦ ⟨⟨f, h⟩, rfl⟩⟩
  rw [this]
  refine isClosed_iInter fun v ↦ isClosed_iInter fun a ↦ ?_
  have h : Continuous fun f : FreeGroup ι → Option (Letter ι) ↦ (f v, f (v * gen a)) := by
    fun_prop
  exact (isClosed_discrete {p : Option (Letter ι) × Option (Letter ι) |
    p.1 = some a ↔ p.2 ≠ some a.bar}).preimage h

variable [DecidableEq ι]

/-- A vertex as a flow. -/
def ofVertex (x : FreeGroup ι) : Flow ι := ⟨fun v ↦ dir v x, fun _ _ ↦ dir_eq_some_iff⟩

@[simp] lemma ofVertex_apply (x v : FreeGroup ι) : ofVertex x v = dir v x := rfl

@[simp] lemma smul_ofVertex (g x : FreeGroup ι) : g • ofVertex x = ofVertex (g * x) := by
  ext1 v
  rw [smul_apply, ofVertex_apply, ofVertex_apply, ← dir_mul_left g, mul_inv_cancel_left]

end Flow

end Gersten
