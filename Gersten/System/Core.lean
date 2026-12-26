module

public import Gersten.System.Basic
public import Gersten.StronglyInert
import TauCeti.Combinatorics.Graph.Stallings.Basis
import TauCeti.Combinatorics.Graph.Stallings.Coset.Finiteness

/-!
# Natural vertices of a core graph

The based core of the coset graph of a finitely generated subgroup `K` is a finite graph with
fundamental group `K`. Counting its edges bounds the number of vertices of degree at least three.
-/

public section

open TauCeti StallingsGraph Subgroup
open scoped Pointwise

namespace Gersten

variable {ι : Type*} [DecidableEq ι] {K : Subgroup (FreeGroup ι)}

/-- The coset graph has a path from any coset that spells any given reduced word. -/
private lemma exists_path_word (q r : FreeGroup ι ⧸ K) (g : FreeGroup ι)
    (h : cosetStep K q g = r) :
    ∃ p : (cosetGraph K).graph.Path q r, (cosetGraph K).word p = g.toWord := by
  subst h
  obtain ⟨p, hp⟩ := cosetGraph_exists_path_read K q g
  obtain ⟨p', hp', h⟩ := (cosetGraph K).exists_reduced_path_read_eq p
  exact ⟨p', by rw [← (cosetGraph_isFolded K).toWord_read_eq_word _ p' hp', h, hp]⟩

omit [DecidableEq ι] in
private lemma mem_coreDarts_of_word (S : StallingsGraph ι) {e : S.graph.E}
    (p : S.graph.Path S.base (S.graph.src e)) (q : S.graph.Path (S.graph.tgt e) S.base)
    (h : FreeGroup.IsReduced (S.word p ++ [S.label e] ++ S.word q)) :
    e ∈ S.graph.coreDarts S.base := by
  refine (SerreGraph.mem_coreDarts_iff ..).mpr ⟨(p.cons (S.graph.dart e)).comp q,
    S.isReduced_of_isReduced_word _ ?_, ?_⟩
  · simpa using h
  · simp

/-- If elements of `K` lie in the direction `a` and in another direction from `x`, then the edge
at `x` in the direction `a` belongs to the core. -/
private lemma mem_coreDarts {x k k' : FreeGroup ι} {a : Letter ι} (hk : k ∈ K) (hk' : k' ∈ K)
    (h : dir x k = some a) (h' : dir x k' ≠ some a) :
    (((x⁻¹ : FreeGroup ι) : FreeGroup ι ⧸ K), a) ∈
      (cosetGraph K).graph.coreDarts (cosetGraph K).base := by
  -- The geodesic from `k'` to `k` passes through this edge, and it closes up in the quotient.
  have hword : (k'⁻¹ * k).toWord = (k'⁻¹ * x).toWord ++ [a] ++ ((x * gen a)⁻¹ * k).toWord := by
    have h1 := len_add_len_of_dir_ne (x := k') (y := k) (z := x) (by rwa [h])
    have h2 := len_eq_of_dir_eq h
    have h3 : k'⁻¹ * k = k'⁻¹ * x * gen a * ((x * gen a)⁻¹ * k) := by group
    refine List.Sublist.eq_of_length ?_ ?_
    · conv_lhs => rw [h3]
      refine (FreeGroup.toWord_mul_sublist _ _).trans (.append_right ?_ _)
      simpa [gen] using FreeGroup.toWord_mul_sublist (k'⁻¹ * x) (gen a)
    · simp only [len, FreeGroup.norm] at h1 h2
      simp only [List.length_append, List.length_singleton]
      omega
  obtain ⟨p, hp⟩ := exists_path_word (K := K) (QuotientGroup.mk 1) (QuotientGroup.mk x⁻¹)
    (k'⁻¹ * x) (by rw [cosetStep_mk, QuotientGroup.eq]; simpa using hk')
  obtain ⟨q, hq⟩ := exists_path_word (K := K) (cosetStep K (QuotientGroup.mk x⁻¹) (gen a))
    (QuotientGroup.mk 1) ((x * gen a)⁻¹ * k)
    (by rw [cosetStep_mk, cosetStep_mk, QuotientGroup.eq]; simpa [mul_assoc] using hk)
  exact mem_coreDarts_of_word (cosetGraph K) (e := (QuotientGroup.mk x⁻¹, a)) p q
    (hp ▸ hq ▸ hword ▸ FreeGroup.isReduced_toWord)

variable [Finite ι]

/-- The edges of the core at a vertex `x` where the hull of `K` branches. -/
private lemma three_le_ncard {x : FreeGroup ι}
    (hx : 3 ≤ (branches (MulAut.conj x⁻¹ • K)).ncard) :
    3 ≤ {a | (((x⁻¹ : FreeGroup ι) : FreeGroup ι ⧸ K), a) ∈
      (cosetGraph K).graph.coreDarts (cosetGraph K).base}.ncard := by
  have key {a} (ha : a ∈ branches (MulAut.conj x⁻¹ • K)) : ∃ k ∈ K, dir x k = some a := by
    obtain ⟨ξ, hξ, h⟩ := ha
    obtain ⟨ξ, hξK, rfl⟩ := (Flow.limitSet_conj x⁻¹ K).subset hξ
    obtain ⟨k, hk, h'⟩ := Flow.mem_closure_ofVertex.mp hξK.2 {x} (Set.finite_singleton x)
    exact ⟨k, hk, by rw [h' x rfl, ← h]; simp⟩
  refine hx.trans (Set.ncard_le_ncard fun a ha ↦ ?_)
  obtain ⟨b, hb, hab⟩ := Set.exists_ne_of_one_lt_ncard (lt_of_lt_of_le (by simp) hx) a
  obtain ⟨k, hk, h⟩ := key ha
  obtain ⟨k', hk', h'⟩ := key hb
  exact mem_coreDarts hk hk' h (by simpa [h'] using hab)

omit [DecidableEq ι] [Finite ι] in
/-- The edges of a finite graph are counted by an orientation, and also by their starting points. -/
private lemma two_mul_card_orientation (Γ : SerreGraph) [Fintype Γ.V] [Finite Γ.E] {O : Set Γ.E}
    (hO : Γ.IsOrientation O) : 2 * Nat.card O = ∑ v, Nat.card {e // Γ.src e = v} := by
  have h : Γ.rev '' O = Oᶜ := by
    ext e
    simp only [Set.mem_image, Set.mem_compl_iff]
    exact ⟨by rintro ⟨e, he, rfl⟩; exact ((Γ.isOrientation_iff O).mp hO e).mp he,
      fun he ↦ ⟨Γ.rev e, (hO.mem_rev_iff Γ e).mpr he, Γ.rev_rev e⟩⟩
  rw [← Nat.card_sigma, Nat.card_congr (Equiv.sigmaFiberEquiv Γ.src), ← Set.ncard_add_ncard_compl O,
    ← h, Set.ncard_image_of_injective _ Γ.rev_injective, Nat.card_coe_set_eq, two_mul]

/-- The bound on natural vertices when `1` is one of them. -/
private lemma card_le_of_one_mem (hK : K.FG) (T : Finset (FreeGroup ι))
    (hT : ∀ x ∈ T, 3 ≤ (branches (MulAut.conj x⁻¹ • K)).ncard) (h1 : 1 ∈ T)
    (hinj : ∀ x ∈ T, ∀ y ∈ T, x * y⁻¹ ∈ K → x = y) :
    T.card ≤ 2 * reducedRank K := by
  classical
  have hE := (subgroupGraph_finite_dart_iff_fg K).mpr hK
  rw [subgroupGraph_def] at hE
  have : Finite ((cosetGraph K).graph.core (cosetGraph K).base).E := hE
  set S := (cosetGraph K).core
  have hV : Finite S.graph.V :=
    inferInstanceAs (Finite ((cosetGraph K).graph.core (cosetGraph K).base).V)
  let _ := Fintype.ofFinite S.graph.V
  let deg (v : S.graph.V) := Nat.card {e // S.graph.src e = v}
  have hdeg {x} (hx : x ∈ T) : ∃ v : S.graph.V, v.1 = (x⁻¹ : FreeGroup ι) ∧ 3 ≤ deg v := by
    have h := three_le_ncard (hT x hx)
    obtain ⟨a, ha⟩ := Set.nonempty_of_ncard_ne_zero (three_pos.trans_le h).ne'
    refine ⟨⟨(x⁻¹ : FreeGroup ι), (SerreGraph.mem_coreVertices_iff ..).mpr (.inr ⟨_, ha, rfl⟩)⟩,
      rfl, h.trans ?_⟩
    rw [← Nat.card_coe_set_eq]
    refine Nat.card_le_card_of_injective (fun a ↦ ⟨⟨_, a.2⟩, rfl⟩) fun a b hab ↦ ?_
    exact Subtype.ext (congrArg (fun e ↦ e.1.1.2) hab)
  have hbase : 3 ≤ deg S.base := by
    obtain ⟨v, hv, h⟩ := hdeg h1
    obtain rfl : v = S.base := Subtype.ext (hv.trans (by rw [inv_one]; rfl))
    exact h
  have h2 (v : S.graph.V) : 2 ≤ deg v := by
    by_cases hv : v = S.base
    · exact hv ▸ (by omega)
    · have := (cosetGraph K).core_isCore.two_le_degree hv
      rw [SerreGraph.degree_def, ← Set.Finite.cast_ncard_eq (Set.toFinite _)] at this
      exact_mod_cast this
  have hcard : T.card ≤ (Finset.univ.filter fun v ↦ 3 ≤ deg v).card := by
    rw [← Finset.card_image_of_injOn (s := T)
      (f := fun x ↦ ((x⁻¹ : FreeGroup ι) : FreeGroup ι ⧸ K))]
    · refine (Finset.card_le_card (t := (Finset.univ.filter fun v ↦ 3 ≤ deg v).image Subtype.val)
        fun q hq ↦ ?_).trans Finset.card_image_le
      obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp hq
      obtain ⟨v, hv, h⟩ := hdeg hx
      exact Finset.mem_image.mpr ⟨v, Finset.mem_filter.mpr ⟨Finset.mem_univ v, h⟩, hv⟩
    · intro x hx y hy hxy
      exact hinj x hx y hy (by simpa using QuotientGroup.eq.mp hxy)
  have hsum : 2 * Fintype.card S.graph.V + T.card ≤ ∑ v, deg v := by
    calc _ ≤ ∑ v, (2 + if 3 ≤ deg v then 1 else 0) := by
          rw [Finset.sum_add_distrib, ← Finset.card_filter]
          simpa [mul_comm] using hcard
      _ ≤ _ := Finset.sum_le_sum fun v _ ↦ by
          have := h2 v
          split_ifs <;> omega
  have hS : S.subgroup S.base = K := (cosetGraph K).core_subgroup.trans (cosetGraph_subgroup K)
  have hfg : Group.FG (S.subgroup S.base) := by rwa [hS, Group.fg_iff_subgroup_fg]
  have hrank := S.rank_subgroup_add_card S.base (cosetGraph_isFolded K).core
    S.isOrientation_setOf_label_snd (cosetGraph K).core_isCore.connected
  have : _ = ∑ v, deg v := two_mul_card_orientation S.graph S.isOrientation_setOf_label_snd
  rw [Nat.card_eq_fintype_card] at hrank
  rw [← reducedRank_congr (MulEquiv.subgroupCongr hS), reducedRank, dite_eq_left hfg]
  omega

/-- The natural vertices of the core graph of a finitely generated subgroup `K` are the cosets
`K * x` such that the hull of `K` branches at `x`. Their number is at most twice the reduced
rank. -/
theorem card_le_two_mul_reducedRank {K : Subgroup (FreeGroup ι)} (hK : K.FG)
    (T : Finset (FreeGroup ι)) (hT : ∀ x ∈ T, 3 ≤ (branches (MulAut.conj x⁻¹ • K)).ncard)
    (hinj : ∀ x ∈ T, ∀ y ∈ T, x * y⁻¹ ∈ K → x = y) : T.card ≤ 2 * reducedRank K := by
  -- Move a natural vertex to `1`, so that the based core has no vertex of degree one.
  obtain rfl | ⟨z, hz⟩ := T.eq_empty_or_nonempty
  · simp
  let e := Subgroup.equivSMul (MulAut.conj z⁻¹) K
  have h := card_le_of_one_mem ((isMulFG_congr e).mp hK) (T.image (z⁻¹ * ·)) ?_
    (Finset.mem_image.mpr ⟨z, hz, by simp⟩) ?_
  · rwa [Finset.card_image_of_injective _ (mul_right_injective _), ← reducedRank_congr e] at h
  · simp only [Finset.forall_mem_image]
    intro x hx
    rw [smul_smul, ← map_mul]
    simpa using hT x hx
  · simp only [Finset.forall_mem_image]
    intro x hx y hy h
    rw [hinj x hx y hy]
    simpa [Subgroup.mem_pointwise_smul_iff_inv_smul_mem, mul_assoc] using h

end Gersten
