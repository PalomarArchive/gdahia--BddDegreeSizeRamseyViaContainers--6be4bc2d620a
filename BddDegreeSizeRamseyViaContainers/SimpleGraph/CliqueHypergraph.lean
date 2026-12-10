/-
Copyright (c) 2026 Gabriel Dahia. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Gabriel Dahia
-/
module

public import HypergraphContainers.Hypergraph.Weight
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Combinatorics.SimpleGraph.Clique
import BddDegreeSizeRamseyViaContainers.SimpleGraph.MapCount
import HypergraphRemovalLemma.SimpleGraph
import Mathlib.Data.Nat.Choose.Cast
import Mathlib.Data.Set.Card.Arithmetic
import Mathlib.Tactic.Lemma
import Mathlib.Tactic.TypeStar

/-!
# The hypergraph of cliques

The `d`-cliques of the complete graph on `V` form a hypergraph on `Sym2 V`. Its vertices are the
edges of the complete graph on `V`, its edges are the edge sets of the copies of the complete graph
on `Fin d`, and its independent sets are the edge sets of the graphs without `d`-cliques.

Let `N = Fintype.card V`, `0 < A` and `d ^ d * A ≤ p * N ^ (2 / (d + 1))`. If the `d`-cliques of a
graph `C` on `V` are covered by a hypergraph `G` on the edges of `C` with
`G.weight p ≤ p * C.edgeSet.ncard`, all of whose edges have at least two elements, then `C` has at
most `N ^ (d - 2) * C.edgeSet.ncard / A` labeled copies of the complete graph on `Fin d`. Indeed, an
edge set `f` with `1 ≤ k` edges spanning `u ≤ d` vertices satisfies
`2 * (k - 1) ≤ (d + 1) * (u - 2)`, so at most `d ^ d * N ^ (d - u)`, which is at most
`d ^ d * N ^ (d - 2) / N ^ (2 * (k - 1) / (d + 1))`, of the copies contain `f`.

## Main definitions

* `SimpleGraph.cliqueHypergraph V d`: the hypergraph of the `d`-cliques of the complete graph on
  `V`.

## Main statements

* `SimpleGraph.isUniform_cliqueHypergraph`: the edges of `cliqueHypergraph V d` have `d.choose 2`
  elements.
* `SimpleGraph.isIndep_cliqueHypergraph_iff`: the edge set of a graph is independent in
  `cliqueHypergraph V d` if and only if the graph has no `d`-clique.
* `SimpleGraph.labelledCopyCount_mul_le_of_covers`: a graph whose `d`-cliques are covered by a
  hypergraph of small weight has few labeled copies of the complete graph on `Fin d`.
-/

public section

open BddDegreeSizeRamseyViaContainers Finset Function Hypergraph

namespace SimpleGraph

variable {V : Type*} {d : ℕ}

/-- The hypergraph of the `d`-cliques of the complete graph on `V`: its vertices are the edges of
the complete graph on `V`, and its edges are the edge sets of the copies of the complete graph on
`Fin d`. -/
@[expose]
def cliqueHypergraph (V : Type*) (d : ℕ) : Hypergraph (Sym2 V) where
  vertexSet := (⊤ : SimpleGraph V).edgeSet
  edgeSet := Set.range fun φ : Fin d ↪ V ↦ ((⊤ : SimpleGraph (Fin d)).map φ).edgeSet
  subset_vertexSet_of_mem_edgeSet' := by
    rintro _ ⟨φ, rfl⟩
    exact edgeSet_subset_edgeSet.2 le_top

@[simp]
private lemma vertexSet_cliqueHypergraph :
    V(cliqueHypergraph V d) = (⊤ : SimpleGraph V).edgeSet := rfl

lemma ncard_vertexSet_cliqueHypergraph [Fintype V] :
    V(cliqueHypergraph V d).ncard = (Fintype.card V).choose 2 := by
  classical
  rw [vertexSet_cliqueHypergraph, ← coe_edgeFinset, Set.ncard_coe_finset,
    card_edgeFinset_top_eq_card_choose_two]

/-- The edges of `cliqueHypergraph V d` have `d.choose 2` elements. -/
lemma isUniform_cliqueHypergraph : (cliqueHypergraph V d).IsUniform (d.choose 2) := by
  classical
  rintro _ ⟨φ, rfl⟩
  beta_reduce
  rw [edgeSet_map, Set.ncard_image_of_injective _ φ.sym2Map.injective, ← coe_edgeFinset,
    Set.ncard_coe_finset, card_edgeFinset_top_eq_card_choose_two, Fintype.card_fin]

/-- The edge set of a graph `G` is independent in `cliqueHypergraph V d` if and only if `G` has no
`d`-clique. -/
lemma isIndep_cliqueHypergraph_iff {G : SimpleGraph V} :
    (cliqueHypergraph V d).IsIndep G.edgeSet ↔ G.CliqueFree d := by
  rw [← not_iff_not, not_cliqueFree_iff_top_isContained, isContained_iff_exists_le_comap]
  simp [IsIndep, cliqueHypergraph, map_le_iff_le_comap]

/-- The edges of the copy of the complete graph on `Fin d` given by `φ` join vertices in the range
of `φ`. -/
private lemma edgeSet_map_subset_sym2_range (φ : Fin d ↪ V) :
    ((⊤ : SimpleGraph (Fin d)).map φ).edgeSet ⊆ (Set.range φ).sym2 := by
  rw [edgeSet_map]
  rintro _ ⟨e, -, rfl⟩
  induction e with | h a b
  simp

/-- A graph `C` whose `d`-cliques are covered by `G` has at most as many labeled copies of the
complete graph on `Fin d` as there are pairs of an edge `f` of `G` and a map `φ : Fin d → V` whose
range spans `f`. -/
private lemma labelledCopyCount_le_finsum_of_covers [Fintype V] {C : SimpleGraph V}
    {G : Hypergraph (Sym2 V)} (hcov : G.Covers ((cliqueHypergraph V d).induce C.edgeSet)) :
    C.labelledCopyCount (completeGraph (Fin d)) ≤
      ∑ᶠ f ∈ E(G), {φ : Fin d → V | f ⊆ (Set.range φ).sym2}.ncard := by
  rw [labelledCopyCount_eq_ncard]
  grw [← Set.Finite.ncard_biUnion_le (Set.toFinite E(G))]
  refine Set.ncard_le_ncard ?_ (Set.toFinite _)
  rintro φ ⟨hφ, hinj⟩
  obtain ⟨f, hf, hfe⟩ := hcov _ (mem_edgeSet_induce.2
    ⟨⟨⟨φ, hinj⟩, rfl⟩, edgeSet_subset_edgeSet.2 (map_le_of_le_comap fun _ _ h ↦ isHom_iff.1 hφ h)⟩)
  exact Set.mem_biUnion hf (hfe.trans (edgeSet_map_subset_sym2_range _))

/-- A set of `k` non-diagonal edges whose vertices lie in `U` satisfies `k ≤ #U.choose 2`. -/
private lemma ncard_le_choose_two_of_subset_sym2 {f : Set (Sym2 V)} {U : Finset V}
    (hf : ∀ e ∈ f, ¬e.IsDiag) (hfU : f ⊆ (U : Set V).sym2) : f.ncard ≤ (#U).choose 2 := by
  classical
  rw [← Sym2.card_image_offDiag, ← Set.ncard_coe_finset]
  refine Set.ncard_le_ncard ?_ (Finset.finite_toSet _)
  intro e he
  induction e with | h a b
  obtain ⟨ha, hb⟩ := Set.mk_mem_sym2_iff.1 (hfU he)
  exact mem_image_of_mem _ (mem_offDiag.2 ⟨ha, hb, fun h ↦ hf _ he (by simpa using h)⟩)

/-- The `2`-density of a graph with `k ≥ 1` edges on `2 ≤ u ≤ d` vertices is at most that of the
complete graph on `d` vertices: `2 / (d + 1) * (k - 1) ≤ u - 2`. -/
private lemma two_div_mul_sub_one_le_sub_two {k u : ℕ} (hk : k ≤ u.choose 2) (hk₀ : 1 ≤ k)
    (hu₂ : 2 ≤ u) (hu : u ≤ d) : (2 / (d + 1) : ℝ) * ↑(k - 1) ≤ ↑(u - 2) := by
  have hk' : (k : ℝ) ≤ u.choose 2 := by exact_mod_cast hk
  rw [Nat.cast_choose_two] at hk'
  push_cast [hk₀, hu₂]
  rw [div_mul_eq_mul_div, div_le_iff₀ (by positivity)]
  nlinarith [mul_nonneg (sub_nonneg.2 (by exact_mod_cast hu₂ : (2 : ℝ) ≤ u))
    (sub_nonneg.2 (by exact_mod_cast hu : (u : ℝ) ≤ d))]

/-- A set `f` of `1 ≤ k` non-diagonal edges is spanned by the range of at most
`d ^ d * N ^ (d - 2) / N ^ (2 * (k - 1) / (d + 1))` maps `Fin d → V`, where `N = Fintype.card V`. -/
private lemma ncard_setOf_subset_sym2_range_mul_le [Fintype V] {f : Set (Sym2 V)}
    (hf : ∀ e ∈ f, ¬e.IsDiag) (hf₀ : f.Nonempty) :
    {φ : Fin d → V | f ⊆ (Set.range φ).sym2}.ncard *
        ((Fintype.card V : ℝ) ^ (2 / (d + 1) : ℝ)) ^ (f.ncard - 1) ≤
      d ^ d * Fintype.card V ^ (d - 2) := by
  classical
  set U : Finset V := univ.filter fun v ↦ ∃ e ∈ f, v ∈ e
  have hsub : {φ : Fin d → V | f ⊆ (Set.range φ).sym2} ⊆ {φ | ↑U ⊆ Set.range φ} := by
    intro φ hφ v hv
    obtain ⟨-, e, he, hve⟩ := mem_filter.1 hv
    exact Set.mem_sym2_iff_subset.1 (hφ he) hve
  grw [Set.ncard_le_ncard hsub (Set.toFinite _)]
  obtain hdU | hUd := lt_or_ge d #U
  · rw [Set.eq_empty_of_forall_notMem (s := {φ : Fin d → V | ↑U ⊆ Set.range φ}) fun φ hφ ↦
      (card_le_of_coe_subset_range hφ).not_gt hdU, Set.ncard_empty, Nat.cast_zero, zero_mul]
    positivity
  have hk := ncard_le_choose_two_of_subset_sym2 (U := U) hf fun e he ↦
    Set.mem_sym2_iff_subset.2 fun v hv ↦ mem_coe.2 (mem_filter.2 ⟨mem_univ v, e, he, hv⟩)
  have hU : 2 ≤ #U := by
    by_contra! h
    grind [Nat.choose_eq_zero_of_lt h, (Set.ncard_pos (Set.toFinite f)).2 hf₀]
  grw [ncard_setOf_subset_range_le, ← Real.rpow_mul_natCast (by positivity),
    Real.rpow_le_rpow_of_exponent_le (Nat.one_le_cast.2 (by grind [card_le_univ U]))
      (two_div_mul_sub_one_le_sub_two hk ((Set.ncard_pos (Set.toFinite f)).2 hf₀) hU hUd),
    Real.rpow_natCast]
  push_cast
  grw [pow_le_pow_right₀ (by exact_mod_cast (by grind : 1 ≤ d)) hUd, mul_assoc, ← pow_add,
    (by grind : d - #U + (#U - 2) = d - 2)]

/-- If `0 < A` and `d ^ d * A ≤ p * Fintype.card V ^ (2 / (d + 1))`, then `0 < p`. -/
private lemma pos_of_pow_self_mul_le [Fintype V] {A : ℕ} {p : ℝ} (hA : 0 < A)
    (hp : d ^ d * A ≤ p * Fintype.card V ^ (2 / (d + 1) : ℝ)) : 0 < p :=
  pos_of_mul_pos_left
    ((by exact_mod_cast Nat.mul_pos Nat.pow_self_pos hA : (0 : ℝ) < d ^ d * A).trans_le hp)
    (by positivity)

/-- If `d ^ d * A ≤ p * N ^ (2 / (d + 1))`, where `N = Fintype.card V`, then a set `f` of `2 ≤ k`
non-diagonal edges is spanned by the range of at most `N ^ (d - 2) * p ^ (k - 1) / A` maps
`Fin d → V`. -/
private lemma ncard_setOf_subset_sym2_range_mul_mul_le [Fintype V] {f : Set (Sym2 V)} {A : ℕ}
    {p : ℝ} (hA : 0 < A) (hp : d ^ d * A ≤ p * Fintype.card V ^ (2 / (d + 1) : ℝ))
    (hf : ∀ e ∈ f, ¬e.IsDiag) (hf₂ : 2 ≤ f.ncard) :
    {φ : Fin d → V | f ⊆ (Set.range φ).sym2}.ncard * A * p ≤
      Fintype.card V ^ (d - 2) * p ^ f.ncard := by
  have hp₀ := pos_of_pow_self_mul_le hA hp
  rw [← pow_sub_one_mul (by grind : f.ncard ≠ 0) p, ← mul_assoc]
  refine mul_le_mul_of_nonneg_right ?_ hp₀.le
  refine le_of_mul_le_mul_left ?_ (by exact_mod_cast Nat.pow_self_pos : (0 : ℝ) < d ^ d)
  calc (d : ℝ) ^ d * ({φ : Fin d → V | f ⊆ (Set.range φ).sym2}.ncard * A)
      = {φ : Fin d → V | f ⊆ (Set.range φ).sym2}.ncard * (d ^ d * A) := by ring
    _ ≤ {φ : Fin d → V | f ⊆ (Set.range φ).sym2}.ncard *
          (p * Fintype.card V ^ (2 / (d + 1) : ℝ)) ^ (f.ncard - 1) := by
      grw [hp, ← le_self_pow₀ ((by exact_mod_cast Nat.mul_pos Nat.pow_self_pos hA :
        (1 : ℝ) ≤ d ^ d * A).trans hp) (by grind : f.ncard - 1 ≠ 0)]
    _ = {φ : Fin d → V | f ⊆ (Set.range φ).sym2}.ncard *
          ((Fintype.card V : ℝ) ^ (2 / (d + 1) : ℝ)) ^ (f.ncard - 1) * p ^ (f.ncard - 1) := by
      ring
    _ ≤ d ^ d * Fintype.card V ^ (d - 2) * p ^ (f.ncard - 1) := by
      grw [ncard_setOf_subset_sym2_range_mul_le hf (Set.nonempty_of_ncard_ne_zero (by grind))]
    _ = d ^ d * (Fintype.card V ^ (d - 2) * p ^ (f.ncard - 1)) := by ring

/-- Let `N = Fintype.card V`, `0 < A` and `d ^ d * A ≤ p * N ^ (2 / (d + 1))`. If the `d`-cliques of
a graph `C` on `V` are covered by a hypergraph `G` on the edges of `C` with
`G.weight p ≤ p * C.edgeSet.ncard`, all of whose edges have at least two elements, then `C` has at
most `N ^ (d - 2) * C.edgeSet.ncard / A` labeled copies of the complete graph on `Fin d`. -/
lemma labelledCopyCount_mul_le_of_covers [Fintype V] {C : SimpleGraph V}
    {G : Hypergraph (Sym2 V)} {A : ℕ} {p : ℝ} (hA : 0 < A)
    (hp : d ^ d * A ≤ p * Fintype.card V ^ (2 / (d + 1) : ℝ)) (hG : ∀ f ∈ E(G), 2 ≤ f.ncard)
    (hGC : V(G) ⊆ C.edgeSet) (hcov : G.Covers ((cliqueHypergraph V d).induce C.edgeSet))
    (hw : G.weight p ≤ p * C.edgeSet.ncard) :
    C.labelledCopyCount (completeGraph (Fin d)) * A ≤
      Fintype.card V ^ (d - 2) * C.edgeSet.ncard := by
  have hE := Set.toFinite E(G)
  have hp₀ := pos_of_pow_self_mul_le hA hp
  rw [← Nat.cast_le (α := ℝ), ← mul_le_mul_iff_of_pos_right hp₀]
  push_cast
  calc (C.labelledCopyCount (completeGraph (Fin d)) : ℝ) * A * p
      ≤ ∑ f ∈ hE.toFinset, ({φ : Fin d → V | f ⊆ (Set.range φ).sym2}.ncard : ℝ) * A * p := by
        grw [labelledCopyCount_le_finsum_of_covers hcov, finsum_mem_eq_finite_toFinset_sum _ hE]
        push_cast
        rw [sum_mul, sum_mul]
    _ ≤ ∑ f ∈ hE.toFinset, (Fintype.card V : ℝ) ^ (d - 2) * p ^ f.ncard := by
      apply sum_le_sum
      intro f hf
      rw [Set.Finite.mem_toFinset] at hf
      exact ncard_setOf_subset_sym2_range_mul_mul_le hA hp
        (fun e he ↦ not_isDiag_of_mem_edgeSet _ (hGC (subset_vertexSet_of_mem_edgeSet hf he)))
        (hG f hf)
    _ = Fintype.card V ^ (d - 2) * G.weight p := by
      rw [← mul_sum, ← finsum_mem_eq_finite_toFinset_sum _ hE, weight]
    _ ≤ Fintype.card V ^ (d - 2) * C.edgeSet.ncard * p := by
      grw [hw, mul_comm p, ← mul_assoc]

end SimpleGraph
