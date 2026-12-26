module

public import Gersten.Magnus.Statement
public import Gersten.Magnus.Holonomy
import Mathlib.Tactic.Group

/-!
# The HNN splitting from two overlaps

The quotient of a graph `U` that glues two copies `i J` and `j J` of a graph `J` has, after adding a
relator that lifts to `U`, an HNN extension as its group.
-/

@[expose] public section

open TauCeti SerreGraph

namespace Gersten

variable {J U Γ : SerreGraph.{0, 0}}

/-- The graph `Γ` is obtained from `U` by gluing the copies `i J` and `j J` of `J`, and the gluing
closes no cycle in a fibre of `U → Γ`. -/
structure IsGluing (i j : J.Hom U) (p : U.Hom Γ) : Prop where
  mapV_eq (u : J.V) : p.mapV (i.mapV u) = p.mapV (j.mapV u)
  mapE_eq (e : J.E) : p.mapE (i.mapE e) = p.mapE (j.mapE e)
  mapE_surjective : Function.Surjective p.mapE
  exists_potential {N : Type} [Group N] (κ : J.V → N) :
    ∃ P : U.V → N, ∀ u, P (j.mapV u) = P (i.mapV u) * κ u
  descend_V {N : Type} (F : U.V → N) (hF : ∀ u, F (i.mapV u) = F (j.mapV u)) :
    ∃ g : Γ.V → N, ∀ v, g (p.mapV v) = F v
  descend_E {N : Type} (F : U.E → N) (hF : ∀ e, F (i.mapE e) = F (j.mapE e)) :
    ∃ g : Γ.E → N, ∀ e, g (p.mapE e) = F e

private lemma aux₁ {G : Type*} [Group G] {t a a' b b' q e e' : G}
    (h : t * (a * e * a'⁻¹) = q * (b * e' * b'⁻¹) * q⁻¹ * t) :
    e * (a'⁻¹ * t⁻¹ * q * b') = a⁻¹ * t⁻¹ * q * b * e' := by
  obtain rfl : e = a⁻¹ * t⁻¹ * (q * (b * e' * b'⁻¹) * q⁻¹ * t) * a' := by rw [← h]; group
  group

private lemma aux₂ {G : Type*} [Group G] {t a b q : G} (h : t * a = q * b * q⁻¹ * t) :
    a⁻¹ * t⁻¹ * q * b = t⁻¹ * q := by
  obtain rfl : a = t⁻¹ * (q * b * q⁻¹ * t) := by rw [← h]; group
  group

/-- The isomorphism of `mag:hnn`. The vertex group `K` is the group of `U` with a disc glued along
the lift `l` of the relator, and the edge isomorphism carries a loop `i α` to `q (j α) q⁻¹`. Loops
of `U` go to their images in `X`, and the stable letter goes to the image of `q`. -/
theorem IsGluing.exists_mulEquiv_hnnExtension {X : GraphPresentation} {i j : J.Hom U}
    {p : U.Hom X.graph} (h : IsGluing i j p) (hJ : J.Connected) (hU : U.Connected) {x₀ : J.V}
    (hx₀ : p.mapV (i.mapV x₀) = X.base) (q : U.Path (i.mapV x₀) (j.mapV x₀)) {b : U.V}
    (l : U.Path b b) (hl : (Path.darts U l).map p.mapE = Path.darts X.graph X.rel)
    (c : U.Path (i.mapV x₀) b) {K : Type} [Group K] (θ : PathGroup U (i.mapV x₀) →* K)
    (hθ : Function.Surjective θ)
    (hker : θ.ker = Subgroup.normalClosure {.ofPath ((c.comp l).comp c.reverse)})
    {A B : Subgroup K} {φ : A ≃* B}
    (hA : ∀ a : A, ∃ α : J.Path x₀ x₀, θ (.ofPath (push i α)) = a)
    (hφ : ∀ α : J.Path x₀ x₀, ∃ ha : θ (.ofPath (push i α)) ∈ A,
      (φ ⟨_, ha⟩ : K) = θ (.ofPath ((q.comp (push j α)).comp q.reverse))) :
    ∃ F : HNNExtension K A B φ ≃* X.π₁,
      (∀ (α : U.Path (i.mapV x₀) (i.mapV x₀)) (ρ : X.graph.Path X.base X.base),
        Path.darts _ ρ = (Path.darts _ α).map p.mapE →
          F (.of (θ (.ofPath α))) = QuotientGroup.mk (.ofPath ρ)) ∧
      ∀ ρ : X.graph.Path X.base X.base, Path.darts _ ρ = (Path.darts _ q).map p.mapE →
        F HNNExtension.t = QuotientGroup.mk (.ofPath ρ) := by
  obtain ⟨T⟩ := X.graph.exists_spanningTree X.connected
  obtain ⟨TU⟩ := U.exists_spanningTree hU
  -- the tautological labellings of `Γ` and `U`
  let g₀ : X.graph.E → X.π₁ := fun e ↦ QuotientGroup.mk (T.loop X.base e)
  have hg₀ (e) : g₀ (X.graph.rev e) = (g₀ e)⁻¹ := by simp [g₀]
  have hol_g₀ (ρ : X.graph.Path X.base X.base) : hol g₀ ρ = QuotientGroup.mk (.ofPath ρ) := by
    rw [T.ofPath_eq_prod_loop, hol]
    exact ((QuotientGroup.mk' _).map_list_prod _ |>.trans (by simp [g₀, Function.comp_def])).symm
  let k₀ : U.E → K := fun e ↦ θ (TU.loop (i.mapV x₀) e)
  have hk₀ (e) : k₀ (U.rev e) = (k₀ e)⁻¹ := by simp [k₀]
  have hol_k₀ (α : U.Path (i.mapV x₀) (i.mapV x₀)) : hol k₀ α = θ (.ofPath α) := by
    rw [TU.ofPath_eq_prod_loop, hol, map_list_prod, List.map_map]
    rfl
  let g₁ : U.E → X.π₁ := fun e ↦ g₀ (p.mapE e)
  have hg₁ (e) : g₁ (U.rev e) = (g₁ e)⁻¹ := by simp [g₁, hg₀]
  have hl₁ : hol g₁ l = 1 := by
    have : hol g₁ l = hol g₀ X.rel := by simp [hol, ← hl, g₁, Function.comp_def]
    rw [this, hol_g₀]
    exact (QuotientGroup.eq_one_iff _).mpr (Subgroup.subset_normalClosure rfl)
  -- the homomorphism from the HNN extension
  obtain ⟨f, hf⟩ : ∃ f : K →* X.π₁, ∀ α : U.Path (i.mapV x₀) (i.mapV x₀),
      f (θ (.ofPath α)) = hol g₁ α := by
    have hle : θ.ker ≤ (PathGroup.lift (v := i.mapV x₀) g₁ hg₁).ker := by
      rw [hker]
      refine Subgroup.normalClosure_le_normal ?_
      rintro _ rfl
      rw [SetLike.mem_coe, MonoidHom.mem_ker, lift_ofPath]
      simp [hol_reverse hg₁, hl₁]
    exact ⟨θ.liftOfSurjective hθ ⟨_, hle⟩, fun α ↦
      (θ.liftOfRightInverse_comp_apply _ _ ⟨_, hle⟩ _).trans (lift_ofPath hg₁ α)⟩
  have hij (α : J.Path x₀ x₀) :
      hol g₁ (push i α) = hol g₁ (push j α) := by
    simp [g₁, h.mapE_eq]
  let Ψ : HNNExtension K A B φ →* X.π₁ := HNNExtension.lift f (hol g₁ q) fun a ↦ by
    obtain ⟨α, hα⟩ := hA a
    obtain ⟨ha, hφ⟩ := hφ α
    obtain rfl : a = ⟨_, ha⟩ := Subtype.ext hα.symm
    change hol g₁ q * f (θ _) = _
    rw [hφ, hf, hf, hij]
    simp [hol_reverse hg₁, mul_assoc]
  -- the labelling of `U` in the HNN extension
  let k₁ : U.E → HNNExtension K A B φ := fun e ↦ .of (k₀ e)
  have hk₁ (e) : k₁ (U.rev e) = (k₁ e)⁻¹ := by simp [k₁, hk₀]
  have hol_k₁ (α : U.Path (i.mapV x₀) (i.mapV x₀)) : hol k₁ α = .of (θ (.ofPath α)) := by
    rw [← hol_k₀, map_hol]
  have hl₂ : hol k₁ l = 1 := by
    have : hol k₁ ((c.comp l).comp c.reverse) = 1 := by
      rw [hol_k₁, (θ.mem_ker).mp (hker ▸ Subgroup.subset_normalClosure rfl), map_one]
    simpa [hol_reverse hk₁, mul_assoc, mul_eq_one_iff_eq_inv, mul_inv_eq_iff_eq_mul] using this
  have key (α : J.Path x₀ x₀) : HNNExtension.t * hol k₁ (push i α) =
      hol k₁ q * hol k₁ (push j α) * (hol k₁ q)⁻¹ * HNNExtension.t := by
    obtain ⟨ha, hφ⟩ := hφ α
    rw [hol_k₁, show HNNExtension.t * _ = _ from HNNExtension.t_mul_of ⟨_, ha⟩, hφ, ← hol_k₁]
    simp [hol_reverse hk₁, mul_assoc]
  let C (u) : J.Path x₀ u := (J.preconnected_iff.mp (J.connected_iff.mp hJ).2 x₀ u).some
  let κ : J.V → HNNExtension K A B φ := fun u ↦ (hol k₁ (push i (C u)))⁻¹ *
    HNNExtension.t⁻¹ * hol k₁ q * hol k₁ (push j (C u))
  have key' (e : J.E) : k₁ (i.mapE e) * κ (J.tgt e) = κ (J.src e) * k₁ (j.mapE e) := by
    have := key (((C (J.src e)).cons (J.dart e)).comp (C (J.tgt e)).reverse)
    simp only [hol_push, hol_comp, hol_cons, dart_val,
      hol_reverse (f := fun e ↦ k₁ (i.mapE e)) (fun e ↦ by simp [hk₁]),
      hol_reverse (f := fun e ↦ k₁ (j.mapE e)) (fun e ↦ by simp [hk₁])] at this
    simp only [κ, hol_push]
    exact aux₁ this
  obtain ⟨P, hP⟩ := h.exists_potential κ
  obtain ⟨g, hg⟩ := h.descend_E (fun e ↦ P (U.src e) * k₁ e * (P (U.tgt e))⁻¹) fun e ↦ by
    simp only [i.map_src, i.map_tgt, j.map_src, j.map_tgt, hP, mul_inv_rev]
    rw [mul_assoc _ (κ _), ← key']
    simp [mul_assoc]
  have hgrev (e) : g (X.graph.rev e) = (g e)⁻¹ := by
    obtain ⟨e, rfl⟩ := h.mapE_surjective e
    rw [← p.map_rev, hg, hg]
    simp [hk₁, mul_assoc]
  have hol_g {a b : U.V} (α : U.Path a b) :
      hol (fun e ↦ g (p.mapE e)) α = P a * hol k₁ α * (P b)⁻¹ := hol_gauge P hg α
  -- the homomorphism to the HNN extension
  let Θ : X.π₁ →* HNNExtension K A B φ := QuotientGroup.lift _ (PathGroup.lift g hgrev) <| by
    refine Subgroup.normalClosure_le_normal ?_
    rintro _ rfl
    have : hol g X.rel = hol (fun e ↦ g (p.mapE e)) l := by simp [hol, ← hl, Function.comp_def]
    rw [SetLike.mem_coe, MonoidHom.mem_ker, GraphPresentation.relator, lift_ofPath, this, hol_g,
      hl₂, mul_one, mul_inv_cancel]
  have hΘ (ρ : X.graph.Path X.base X.base) : Θ (QuotientGroup.mk (.ofPath ρ)) = hol g ρ :=
    lift_ofPath hgrev ρ
  let δ (v : X.graph.V) := hol g (T.path X.base v)
  have hδ : δ X.base = 1 := by simp [δ]
  have hΘg₀ (e) : Θ (g₀ e) = δ (X.graph.src e) * g e * (δ (X.graph.tgt e))⁻¹ := by
    simp only [g₀, T.loop_def, hΘ, δ, hol_comp, hol_cons, dart_val]
    rw [← T.reverse_path X.base (X.graph.tgt e), hol_reverse hgrev]
  have hΘg₁ {b : U.V} (hb : p.mapV b = X.base) (α : U.Path (i.mapV x₀) b) :
      Θ (hol g₁ α) = P (i.mapV x₀) * hol k₁ α * (P b)⁻¹ := by
    rw [map_hol, hol_gauge (f := fun e ↦ g (p.mapE e)) (fun u ↦ δ (p.mapV u))
      (fun e ↦ by simp [g₁, hΘg₀]), hol_g, hx₀, hb, hδ]
    simp
  have hΘΨ (y) : Θ (Ψ y) = MulAut.conj (P (i.mapV x₀)) y := by
    refine DFunLike.congr_fun (HNNExtension.hom_ext (f := Θ.comp Ψ)
      (g := (MulAut.conj (P (i.mapV x₀))).toMonoidHom) ?_ ?_) y
    · ext y
      obtain ⟨y, rfl⟩ := hθ y
      induction y using PathGroup.induction_on with | h α => ?_
      simp [Ψ, hf, hΘg₁ hx₀, hol_k₁]
    · have : κ x₀ = HNNExtension.t⁻¹ * hol k₁ q := aux₂ (key (C x₀))
      simp [Ψ, hΘg₁ (h.mapV_eq x₀ ▸ hx₀), hP, this, mul_assoc]
  let ε (u : U.V) := hol g₁ (TU.path (i.mapV x₀) u)
  have hε : ε (i.mapV x₀) = 1 := by simp [ε]
  have hΨk₁ {a b : U.V} (α : U.Path a b) : Ψ (hol k₁ α) = ε a * hol g₁ α * (ε b)⁻¹ := by
    refine (map_hol _ _ _).trans (hol_gauge ε (fun e ↦ ?_) α)
    simp only [Ψ, k₁, k₀, HNNExtension.lift_of, TU.loop_def, hf, ε, hol_comp, hol_cons, dart_val]
    rw [← TU.reverse_path _ (U.tgt e), hol_reverse hg₁]
  have hΨt : Ψ HNNExtension.t = hol g₁ q := HNNExtension.lift_t ..
  obtain ⟨γ, hγ⟩ := h.descend_V (fun u ↦ Ψ (P u) * ε u) fun u ↦ by
    have : hol g₁ (push i (C u)) = hol g₁ (push j (C u)) := by simp [g₁, h.mapE_eq]
    simp only [hP, κ, map_mul, map_inv, hΨk₁, hΨt, hε, this]
    simp [mul_assoc]
  have hΨg (e) : Ψ (g e) = γ (X.graph.src e) * g₀ e * (γ (X.graph.tgt e))⁻¹ := by
    obtain ⟨e, rfl⟩ := h.mapE_surjective e
    have := hΨk₁ (U.dart e).toPath
    simp only [hol, Path.darts_toPath, dart_val, List.map_cons, List.map_nil, List.prod_cons,
      List.prod_nil, mul_one] at this
    rw [hg, p.map_src, p.map_tgt, hγ, hγ, map_mul, map_mul, map_inv, this]
    simp [g₁, mul_assoc]
  have hΨΘ (y) : Ψ (Θ y) = MulAut.conj (γ X.base) y := by
    obtain ⟨y, rfl⟩ := QuotientGroup.mk_surjective y
    induction y using PathGroup.induction_on with | h ρ => ?_
    rw [hΘ, map_hol, hol_gauge γ hΨg, hol_g₀]
    rfl
  have hdarts {a b : U.V} (α : U.Path a b) (ρ : X.graph.Path X.base X.base)
      (hρ : Path.darts _ ρ = (Path.darts _ α).map p.mapE) :
      hol g₁ α = QuotientGroup.mk (.ofPath ρ) := by
    rw [← hol_g₀, hol, hol, hρ, List.map_map]
    rfl
  refine ⟨MulEquiv.ofBijective Ψ ⟨?_, ?_⟩, fun α ρ hρ ↦ ?_, fun ρ hρ ↦ hΨt.trans (hdarts q ρ hρ)⟩
  · refine Function.Injective.of_comp (f := Θ) ?_
    rw [show Θ ∘ Ψ = MulAut.conj (P (i.mapV x₀)) from funext hΘΨ]
    exact MulEquiv.injective _
  · refine Function.Surjective.of_comp (g := Θ) ?_
    rw [show Ψ ∘ Θ = MulAut.conj (γ X.base) from funext hΨΘ]
    exact MulEquiv.surjective _
  · have : Ψ (.of (θ (.ofPath α))) = f (θ (.ofPath α)) := by simp [Ψ]
    exact this.trans ((hf α).trans (hdarts α ρ hρ))

end Gersten
