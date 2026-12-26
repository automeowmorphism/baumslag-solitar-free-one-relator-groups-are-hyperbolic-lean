module

public import TauCeti.Combinatorics.Graph.Serre.Path.Functoriality

/-!
# Products of dart labels along a path
-/

@[expose] public section

open TauCeti SerreGraph

namespace Gersten

variable {Δ Γ : SerreGraph.{0, 0}} {G H : Type*} [Group G] [Group H]

/-- The product of the labels `f` of the darts of a path. -/
noncomputable def hol (f : Δ.E → G) {a b : Δ.V} (p : Δ.Path a b) : G :=
  ((Path.darts Δ p).map f).prod

@[simp] lemma hol_nil (f : Δ.E → G) (a : Δ.V) : hol f (.nil : Δ.Path a a) = 1 := by simp [hol]

@[simp] lemma hol_cons (f : Δ.E → G) {a b c : Δ.V} (p : Δ.Path a b) (e : b ⟶ c) :
    hol f (p.cons e) = hol f p * f e.val := by simp [hol]

@[simp] lemma hol_comp (f : Δ.E → G) {a b c : Δ.V} (p : Δ.Path a b) (q : Δ.Path b c) :
    hol f (p.comp q) = hol f p * hol f q := by simp [hol]

lemma hol_reverse {f : Δ.E → G} (hf : ∀ e, f (Δ.rev e) = (f e)⁻¹) {a b : Δ.V} (p : Δ.Path a b) :
    hol f p.reverse = (hol f p)⁻¹ := by
  induction p with
  | nil => simp
  | cons p e ih => simp [Quiver.Path.reverse, Quiver.Hom.toPath, ih, hf]

lemma map_hol (φ : G →* H) (f : Δ.E → G) {a b : Δ.V} (p : Δ.Path a b) :
    φ (hol f p) = hol (fun e ↦ φ (f e)) p := by
  simp [hol, map_list_prod, Function.comp_def]

/-- The image of a path under a morphism. -/
def push (i : Δ.Hom Γ) {a b : Δ.V} (p : Δ.Path a b) : Γ.Path (i.mapV a) (i.mapV b) :=
  i.toPrefunctor.mapPath p

@[simp] lemma darts_push (i : Δ.Hom Γ) {a b : Δ.V} (p : Δ.Path a b) :
    Path.darts Γ (push i p) = (Path.darts Δ p).map i.mapE :=
  Hom.darts_mapPath Δ i p

@[simp] lemma hol_push (i : Δ.Hom Γ) (f : Γ.E → G) {a b : Δ.V} (p : Δ.Path a b) :
    hol f (push i p) = hol (fun e ↦ f (i.mapE e)) p := by
  simp [hol, Function.comp_def]

lemma map_ofPath (i : Δ.Hom Γ) {a : Δ.V} (p : Δ.Path a a) :
    PathGroup.map i rfl (.ofPath p) = .ofPath (push i p) :=
  PathGroup.map_ofPath i rfl p

/-- Changing a labelling by a gauge `δ` only changes the product at the endpoints. -/
lemma hol_gauge {f g : Δ.E → G} (δ : Δ.V → G)
    (h : ∀ e, g e = δ (Δ.src e) * f e * (δ (Δ.tgt e))⁻¹) {a b : Δ.V} (p : Δ.Path a b) :
    hol g p = δ a * hol f p * (δ b)⁻¹ := by
  induction p with
  | nil => simp
  | cons p e ih =>
    obtain ⟨e, rfl, rfl⟩ := e
    simp [ih, h, mul_assoc]

lemma lift_ofPath {f : Δ.E → G} (hf : ∀ e, f (Δ.rev e) = (f e)⁻¹) {a : Δ.V} (p : Δ.Path a a) :
    PathGroup.lift f hf (.ofPath p) = hol f p := by
  rw [PathGroup.lift_ofPath, Path.weight_eq_prod_map_darts, hol]

end Gersten
