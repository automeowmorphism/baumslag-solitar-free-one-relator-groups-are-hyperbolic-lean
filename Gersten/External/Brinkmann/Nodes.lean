module

public import Gersten.External.Brinkmann.Graph
public import Gersten.External.Brinkmann.Marker
public import Mathlib.Algebra.Group.Action.Sum
import Gersten.External.Brinkmann.Retract
import Gersten.External.Brinkmann.Weighted
import Mathlib.Data.Set.Finite.Lattice

/-!
# Nodes

The node `node m g` is a point on the edge `g`. Two directions in one fiber have the same node of
level `m` if `D ^ m` identifies them.
-/

@[expose] public section

namespace Gersten.Brinkmann

universe u

variable {F : Type*} {V A X : Type u} [Group F] [MulAction F V] [MulAction F A] [MulAction F X]
  {α : MulAut F} {d e : V → V → ℕ} {W : V → V → ℝ} {h : V → V} {L : ℝ} {org : A → V}
  {rev D : A → A} {n : ℕ} {node : ℕ → A → X}

/-- The nodes of level at most `n`. -/
structure IsNodes (W : V → V → ℝ) (org : A → V) (D : A → A) (n : ℕ) (node : ℕ → A → X) :
    Prop where
  exists_node x : ∃ m ≤ n, ∃ g, node m g = x
  node_iff m m' g g' : m ≤ n → m' ≤ n →
    (node m g = node m' g' ↔ m = m' ∧ D^[m] g = D^[m] g' ∧ W (org g) (org g') = 0)

lemma IsDirs.iterate_smul (hS : IsDirs α d W h org rev D) (hT : IsTight α d W h L) (m : ℕ) (γ : F)
    (g : A) : D^[m] (γ • g) = (⇑α)^[m] γ • D^[m] g := by
  induction m with
  | zero => rfl
  | succ m ih => simp only [Function.iterate_succ_apply', ih, hS.D_smul hT]

theorem IsDirs.exists_isNodes (hS : IsDirs α d W h org rev D) (hT : IsTight α d W h L) (n : ℕ) :
    ∃ (X : Type u) (_ : MulAction F X) (node : ℕ → A → X), IsNodes W org D n node ∧
      ∀ (γ : F) m g, γ • node m g = node m (γ • g) := by
  let s : Setoid ({m // m ≤ n} × A) :=
    { r a b := a.1 = b.1 ∧ D^[a.1] a.2 = D^[a.1] b.2 ∧ W (org a.2) (org b.2) = 0
      iseqv :=
        { refl a := ⟨rfl, rfl, hT.self _⟩
          symm {a b} := fun ⟨h1, h2, h3⟩ ↦ ⟨h1.symm, by rw [← h1, h2], by rw [hT.symm, h3]⟩
          trans {a b c} := fun ⟨h1, h2, h3⟩ ⟨h4, h5, h6⟩ ↦ ⟨h1.trans h4, by rw [h2, h1, h5],
            by rw [hT.congr_left h3, h6]⟩ } }
  have hs (γ : F) (a b : {m // m ≤ n} × A)
      (hab : a.1 = b.1 ∧ D^[a.1] a.2 = D^[a.1] b.2 ∧ W (org a.2) (org b.2) = 0) :
      s (a.1, γ • a.2) (b.1, γ • b.2) := by
    refine ⟨hab.1, ?_, ?_⟩
    · rw [hS.iterate_smul hT, hS.iterate_smul hT, hab.2.1]
    · rw [hS.org_smul, hS.org_smul, hT.inv, hab.2.2]
  let f (γ : F) (q : Quotient s) : Quotient s := Quotient.map (fun a ↦ (a.1, γ • a.2)) (hs γ) q
  let act : MulAction F (Quotient s) :=
    { smul := f
      one_smul q := by
        induction q using Quotient.inductionOn with
        | h a => exact congrArg (Quotient.mk s) (Prod.ext rfl (one_smul F a.2))
      mul_smul γ δ q := by
        induction q using Quotient.inductionOn with
        | h a => exact congrArg (Quotient.mk s) (Prod.ext rfl (mul_smul γ δ a.2)) }
  refine ⟨Quotient s, act, fun m g ↦ Quotient.mk s (⟨min m n, min_le_right _ _⟩, g),
    ⟨fun q ↦ ?_, fun m m' g g' hm hm' ↦ ?_⟩, fun γ m g ↦ rfl⟩
  · obtain ⟨⟨⟨m, hm⟩, g⟩, rfl⟩ := Quotient.exists_rep q
    exact ⟨m, hm, g, congrArg (Quotient.mk s) (Prod.ext (Subtype.ext (min_eq_left hm)) rfl)⟩
  · rw [Quotient.eq]
    change (_ = _ ∧ D^[min m n] g = D^[min m n] g' ∧ _) ↔ _
    simp only [min_eq_left hm, min_eq_left hm', Subtype.mk.injEq]

variable (hS : IsDirs α d W h org rev D) (hT : IsTight α d W h L) (hN : IsNodes W org D n node)
  (hsm : ∀ (γ : F) m g, γ • node m g = node m (γ • g))

include hS hT hN hsm

lemma IsNodes.free (γ : F) (x : X) (hx : γ • x = x) : γ = 1 := by
  obtain ⟨m, hm, g, rfl⟩ := hN.exists_node x
  rw [hsm, hN.node_iff _ _ _ _ hm hm, hS.iterate_smul hT] at hx
  have h1 := hS.free hT _ _ hx.2.1
  exact α.injective.iterate m (h1.trans (iterate_map_one α m).symm)

/-- Every node has a root in the fiber of its direction. -/
lemma IsNodes.exists_root : ∃ root : X → V, (∀ (γ : F) x, root (γ • x) = γ • root x) ∧
    ∀ m ≤ n, ∀ g, W (root (node m g)) (org g) = 0 ∧ root (node m g) = root (node n g) := by
  obtain ⟨f, hf⟩ := exists_equivariant (hN.free hS hT hsm)
  choose lv hlv dir hdir using hN.exists_node
  let r (x : X) : V := f x • org (dir ((f x)⁻¹ • x))
  have hr (γ : F) (x : X) : r (γ • x) = γ • r x := by
    simp only [r, hf, mul_inv_rev, mul_smul, inv_smul_smul]
  have hr' (g : A) : W (r (node n g)) (org g) = 0 := by
    have h1 := hdir ((f (node n g))⁻¹ • node n g)
    rw [hsm, hN.node_iff _ _ _ _ (hlv _) le_rfl] at h1
    have h2 := h1.2.2
    rw [hS.org_smul, ← hT.inv (f (node n g)), smul_inv_smul, ← hsm] at h2
    exact h2
  -- Nodes of level `m` determine the node of level `n`.
  have key {m : ℕ} (hm : m ≤ n) {g g' : A} (h1 : node m g = node m g') : node n g = node n g' := by
    rw [hN.node_iff _ _ _ _ hm hm] at h1
    rw [hN.node_iff _ _ _ _ le_rfl le_rfl]
    obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le' hm
    exact ⟨rfl, by rw [Function.iterate_add_apply, h1.2.1, ← Function.iterate_add_apply], h1.2.2⟩
  have hdir' {m : ℕ} (hm : m ≤ n) (g : A) : node n (dir (node m g)) = node n g := by
    have h1 := hdir (node m g)
    have h2 := ((hN.node_iff _ _ _ _ (hlv _) hm).mp h1).1
    rw [h2] at h1
    exact key hm h1
  refine ⟨fun x ↦ r (node n (dir x)), fun γ x ↦ ?_, fun m hm g ↦ ?_⟩
  · obtain ⟨m, hm, g, rfl⟩ := hN.exists_node x
    beta_reduce
    rw [← hr, hsm, hdir' hm, hdir' hm, hsm]
  · beta_reduce
    rw [hdir' hm, hdir' le_rfl]
    exact ⟨hr' g, rfl⟩

omit hsm hT hS in
/-- The next node on the way to the root. -/
lemma IsNodes.exists_up (root : X → V) : ∃ (up : X → V ⊕ X) (lv : X → ℕ),
    (∀ m ≤ n, ∀ g, lv (node m g) = m) ∧ (∀ m < n, ∀ g, up (node m g) = .inr (node (m + 1) g)) ∧
      ∀ g, up (node n g) = .inl (root (node n g)) := by
  classical
  choose lv hlv dir hdir using hN.exists_node
  have h1 {m : ℕ} (hm : m ≤ n) (g : A) := (hN.node_iff _ _ _ _ (hlv _) hm).mp (hdir (node m g))
  refine ⟨fun x ↦ if lv x < n then .inr (node (lv x + 1) (dir x)) else .inl (root x), lv,
    fun m hm g ↦ (h1 hm g).1, fun m hm g ↦ ?_, fun g ↦ ?_⟩
  · obtain ⟨h2, h3, h4⟩ := h1 hm.le g
    rw [h2] at h3
    simp only [h2, hm, ite_true, Sum.inr.injEq]
    exact (hN.node_iff _ _ _ _ hm hm).mpr
      ⟨rfl, by rw [Function.iterate_succ_apply', h3, Function.iterate_succ_apply'], h4⟩
  · simp only [(h1 le_rfl g).1, lt_irrefl, ite_false]

omit [MulAction F X] hsm hN in
/-- Finitely many directions meet every orbit. -/
lemma IsDirs.exists_finite : ∃ T : Set A, T.Finite ∧ ∀ g, ∃ γ : F, γ • g ∈ T := by
  obtain ⟨S, hS', hS''⟩ := hT.action.exists_finite
  refine ⟨{g | org g ∈ S}, ?_, fun g ↦ ?_⟩
  · refine Set.Finite.of_finite_image (f := fun g ↦ (org g, org (rev g))) ?_
      fun g _ g' _ hg ↦ hS.ext g g' (congrArg Prod.fst hg) (congrArg Prod.snd hg)
    refine (hS'.prod (hS'.biUnion fun x _ ↦ hT.action.finite_ball x 1)).subset ?_
    rintro _ ⟨g, hg, rfl⟩
    exact ⟨hg, Set.mem_biUnion hg (hS.edge g).1.le⟩
  · obtain ⟨γ, hγ⟩ := hS'' (org g)
    exact ⟨γ, by rwa [Set.mem_ofPred_eq, hS.org_smul]⟩

/-- The edges of the folded tree. -/
inductive FoldEdge (d : V → V → ℕ) (W : V → V → ℝ) (rev : A → A) (n : ℕ) (node : ℕ → A → X)
    (root : X → V) : V ⊕ X → V ⊕ X → Prop
  | zero x y : d x y = 1 → W x y = 0 → FoldEdge d W rev n node root (.inl x) (.inl y)
  | up m g : m < n → FoldEdge d W rev n node root (.inr (node m g)) (.inr (node (m + 1) g))
  | top g : FoldEdge d W rev n node root (.inr (node n g)) (.inl (root (node n g)))
  | tip g : FoldEdge d W rev n node root (.inr (node 0 g)) (.inr (node 0 (rev g)))

/-- The folded tree. -/
theorem IsNodes.exists_tree (he : IsEdgeCount F d e) (heW : ∀ x y, e x y = 0 ↔ W x y = 0)
    (hV : Nonempty V) {root : X → V} (hroot : ∀ (γ : F) x, root (γ • x) = γ • root x)
    (hroot' : ∀ m ≤ n, ∀ g, W (root (node m g)) (org g) = 0 ∧ root (node m g) = root (node n g)) :
    ∃ δ : V ⊕ X → V ⊕ X → ℕ, IsTreeDist δ ∧ IsTreeAction F δ ∧
      ∀ a b, δ a b = 1 ↔ FoldEdge d W rev n node root a b ∨ FoldEdge d W rev n node root b a := by
  obtain ⟨up, lv, hlv, hup, hup'⟩ := hN.exists_up root
  have hstar : IsStar d e org rev up root (fun x ↦ n - lv x) (node 0) :=
    { rev_rev := hS.rev_rev
      edge g := ⟨(hS.edge g).1, fun h ↦ (hS.edge g).2 ((heW _ _).mp h)⟩
      exists_dir x y h1 h2 := hS.exists_dir x y h1 fun h ↦ h2 ((heW _ _).mpr h)
      ext := hS.ext
      root_inl x v hx := by
        obtain ⟨m, hm, g, rfl⟩ := hN.exists_node x
        rcases hm.eq_or_lt with rfl | hm
        · exact Sum.inl.inj ((hup' g).symm.trans hx)
        · rw [hup m hm] at hx; cases hx
      root_inr x y hx := by
        obtain ⟨m, hm, g, rfl⟩ := hN.exists_node x
        rcases hm.eq_or_lt with rfl | hm
        · rw [hup'] at hx; cases hx
        · obtain rfl := Sum.inr.inj ((hup m hm g).symm.trans hx)
          rw [(hroot' _ hm g).2, (hroot' _ hm.le g).2, hlv _ hm, hlv _ hm.le]
          exact ⟨rfl, by omega⟩
      tip g := (heW _ _).mpr (by rw [hT.symm]; exact (hroot' 0 (Nat.zero_le n) g).1) }
  obtain ⟨δ, hδ, hδ'⟩ := hstar.exists_isTreeDist hT.dist he.comm (he.triangle hT.dist) he.add hV
  have hadj (a b : V ⊕ X) :
      δ a b = 1 ↔ FoldEdge d W rev n node root a b ∨ FoldEdge d W rev n node root b a := by
    rw [hδ']
    constructor
    · intro hab
      have key (x : X) : FoldEdge d W rev n node root (.inr x) (up x) := by
        obtain ⟨m, hm, g, rfl⟩ := hN.exists_node x
        rcases hm.eq_or_lt with rfl | hm
        · rw [hup']; exact .top g
        · rw [hup m hm]; exact .up m g hm
      cases hab with
      | zero x y h1 h2 => exact .inl (.zero x y h1 ((heW _ _).mp h2))
      | up x => exact .inl (key x)
      | down x => exact .inr (key x)
      | tip g => exact .inl (.tip g)
    · have key (a b : V ⊕ X) (hab : FoldEdge d W rev n node root a b) :
          StarAdj d e rev up (node 0) a b := by
        cases hab with
        | zero x y h1 h2 => exact .zero x y h1 ((heW _ _).mpr h2)
        | up m g hm => rw [← hup m hm]; exact .up _
        | top g => rw [← hup']; exact .up _
        | tip g => exact .tip g
      rintro (hab | hab)
      · exact key a b hab
      · exact (key b a hab).symm hS.rev_rev hT.dist.comm he.comm
  have hsmul (γ : F) (a b : V ⊕ X) (hab : FoldEdge d W rev n node root a b) :
      FoldEdge d W rev n node root (γ • a) (γ • b) := by
    cases hab with
    | zero x y h1 h2 => exact .zero _ _ ((hT.action.dist_smul γ x y).trans h1) (by rwa [hT.inv])
    | up m g hm =>
      simp only [Sum.smul_inr, hsm]
      exact .up m _ hm
    | top g =>
      simp only [Sum.smul_inr, Sum.smul_inl, ← hroot, hsm]
      exact .top _
    | tip g =>
      simp only [Sum.smul_inr, hsm, ← hS.rev_smul]
      exact .tip _
  obtain ⟨T, hTf, hT'⟩ := hS.exists_finite hT
  obtain ⟨S, hSf, hS'⟩ := hT.action.exists_finite
  let R : Set ((V ⊕ X) × (V ⊕ X)) :=
    ((fun p : V × V ↦ (.inl p.1, .inl p.2)) '' (S ×ˢ ⋃ x ∈ S, {y | d x y ≤ 1})) ∪
    ((fun p : ℕ × A ↦ (.inr (node p.1 p.2), .inr (node (p.1 + 1) p.2))) '' (Set.Iio n ×ˢ T)) ∪
    ((fun g ↦ (.inr (node n g), .inl (root (node n g)))) '' T) ∪
    ((fun g ↦ (.inr (node 0 g), .inr (node 0 (rev g)))) '' T)
  have hR : R.Finite :=
    (((hSf.prod (hSf.biUnion fun x _ ↦ hT.action.finite_ball x 1)).image _).union
    (((Set.finite_Iio n).prod hTf).image _)).union (hTf.image _) |>.union (hTf.image _)
  have hR' (a b : V ⊕ X) (hab : FoldEdge d W rev n node root a b) :
      ∃ γ : F, (γ • a, γ • b) ∈ R := by
    cases hab with
    | zero x y h1 h2 =>
      obtain ⟨γ, hγ⟩ := hS' x
      exact ⟨γ, .inl (.inl (.inl ⟨(γ • x, γ • y), ⟨hγ, Set.mem_biUnion hγ
        ((hT.action.dist_smul γ x y).trans h1).le⟩, rfl⟩))⟩
    | up m g hm =>
      obtain ⟨γ, hγ⟩ := hT' g
      exact ⟨γ, .inl (.inl (.inr ⟨(m, γ • g), ⟨hm, hγ⟩, by simp only [Sum.smul_inr, hsm]⟩))⟩
    | top g =>
      obtain ⟨γ, hγ⟩ := hT' g
      exact ⟨γ, .inl (.inr ⟨γ • g, hγ, by simp only [Sum.smul_inr, Sum.smul_inl, ← hroot, hsm]⟩)⟩
    | tip g =>
      obtain ⟨γ, hγ⟩ := hT' g
      exact ⟨γ, .inr ⟨γ • g, hγ, by simp only [Sum.smul_inr, hsm, hS.rev_smul]⟩⟩
  refine ⟨δ, hδ, isTreeAction_of_finite hδ (fun γ a b hab ↦ ?_) (fun γ a ha ↦ ?_)
    ⟨Sum.inl '' S ∪ (fun p : ℕ × A ↦ .inr (node p.1 p.2)) '' (Set.Iic n ×ˢ T),
      (hSf.image _).union (((Set.finite_Iic n).prod hTf).image _), fun a ↦ ?_⟩
    (hR.union (hR.image Prod.swap)) (fun a b hab ↦ ?_), hadj⟩
  · rw [hadj] at hab ⊢
    exact hab.imp (hsmul γ _ _) (hsmul γ _ _)
  · cases a with
    | inl x => exact hT.action.free γ x (Sum.inl.inj ha)
    | inr x => exact hN.free hS hT hsm γ x (Sum.inr.inj ha)
  · cases a with
    | inl x =>
      obtain ⟨γ, hγ⟩ := hS' x
      exact ⟨γ, .inl ⟨_, hγ, rfl⟩⟩
    | inr x =>
      obtain ⟨m, hm, g, rfl⟩ := hN.exists_node x
      obtain ⟨γ, hγ⟩ := hT' g
      exact ⟨γ, .inr ⟨(m, γ • g), ⟨hm, hγ⟩, by simp only [Sum.smul_inr, hsm]⟩⟩
  · rw [hadj] at hab
    rcases hab with hab | hab
    · obtain ⟨γ, hγ⟩ := hR' a b hab
      exact ⟨γ, .inl hγ⟩
    · obtain ⟨γ, hγ⟩ := hR' b a hab
      exact ⟨γ, .inr ⟨_, hγ, rfl⟩⟩

end Gersten.Brinkmann
