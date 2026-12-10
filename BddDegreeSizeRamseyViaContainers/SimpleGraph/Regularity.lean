/-
Copyright (c) 2026 Gabriel Dahia. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Gabriel Dahia
-/
module

public import Mathlib.Combinatorics.SimpleGraph.Finite
public import Mathlib.Combinatorics.SimpleGraph.Regularity.Uniform
public import Mathlib.Basic.Real.Basic
import Mathlib.Combinatorics.SimpleGraph.DegreeSum
import Mathlib.Data.Finset.CastCard
import Mathlib.Tactic.Lemma
import Mathlib.Tactic.Linarith.Frontend
import Mathlib.Tactic.TypeStar

/-!
# Uniform pairs and the reduced graph

This file defines the reduced graph on the parts of a partition and collects three facts about
uniform pairs and the reduced graph used to embed graphs of bounded degree.

## Main definitions

* `SimpleGraph.reducedGraph G P ε δ`: the graph on the parts of `P` whose edges are the `ε`-uniform
  pairs of density at least `δ`.
* `SimpleGraph.regularityReducedHom`: the homomorphism from Mathlib's reduced graph
  `G.regularityReduced P ε δ` on the vertices to `G.reducedGraph P ε δ` that sends each vertex to
  its part.

## Main statements

* `SimpleGraph.card_edgeFinset_sub_card_edgeFinset_regularityReduced_lt`: passing to the reduced
  graph along an `ε`-uniform equipartition into at least `4 / η` parts removes fewer than
  `(4 * ε + η / 2 + 4 * δ) * card α ^ 2 / 2` edges.
* `SimpleGraph.card_filter_card_filter_adj_lt_lt`: in an `ε`-uniform pair `(s, t)` of density at
  least `2 * δ`, fewer than `#s * ε` vertices of `s` have fewer than `δ * #B` neighbors in a set
  `B ⊆ t` of at least `#t * ε` vertices.
-/

public section

open Finset Fintype

namespace SimpleGraph

variable {α : Type*} [DecidableEq α] {A : Finset α} {P : Finpartition A} {G : SimpleGraph α}
  [DecidableRel G.Adj] {ε δ η : ℝ}

omit [DecidableEq α] in
/-- The reduced graph of `G` on the parts of `P`: two distinct parts are adjacent when they form an
`ε`-uniform pair of density at least `δ`. -/
@[expose, simps]
def reducedGraph (G : SimpleGraph α) [DecidableRel G.Adj] (P : Finpartition A) (ε δ : ℝ) :
    SimpleGraph P.parts where
  Adj U W := U ≠ W ∧ G.IsUniform ε U W ∧ δ ≤ G.edgeDensity U W
  symm := ⟨fun _ _ ⟨h, hu, hd⟩ ↦ ⟨h.symm, hu.symm, by rwa [edgeDensity_comm]⟩⟩
  loopless := ⟨fun _ ⟨h, _⟩ ↦ h rfl⟩

/-- The pairs of vertices that are adjacent in `G` but not in the reduced graph lie in a non-uniform
pair, in a part, or in a sparse pair. -/
private lemma filter_adj_and_not_adj_regularityReduced_subset :
    (A ×ˢ A).filter (fun (x, y) ↦ G.Adj x y ∧ ¬(G.regularityReduced P ε δ).Adj x y) ⊆
      (P.nonUniforms G ε).biUnion (fun (U, V) ↦ U ×ˢ V) ∪ P.parts.biUnion offDiag ∪
        (P.sparsePairs G δ).biUnion fun (U, V) ↦ G.interedges U V := by
  rintro ⟨x, y⟩
  simp only [mem_filter, regularityReduced_adj, not_and, not_exists, not_le, mem_biUnion,
    mem_union, mem_product, Prod.exists, mem_offDiag, and_imp, or_assoc, and_assoc,
    P.mk_mem_nonUniforms, Finpartition.mk_mem_sparsePairs, mem_interedges_iff]
  intro hx hy h h'
  replace h' := h' h
  obtain ⟨U, hU, hx⟩ := P.exists_mem hx
  obtain ⟨V, hV, hy⟩ := P.exists_mem hy
  obtain rfl | hUV := eq_or_ne U V
  · exact Or.inr (Or.inl ⟨U, hU, hx, hy, G.ne_of_adj h⟩)
  by_cases h₂ : G.IsUniform ε U V
  · exact Or.inr <| Or.inr ⟨U, V, hU, hV, hUV, h' _ hU _ hV hx hy hUV h₂, hx, hy, h⟩
  · exact Or.inl ⟨U, V, hU, hV, hUV, h₂, hx, hy⟩

omit [DecidableEq α] in
/-- The number of pairs between `s` and `t` that are adjacent in `G` is the sum over `s` of the
numbers of neighbors in `t`. -/
private lemma card_interedges_eq_sum (s t : Finset α) :
    #(G.interedges s t) = ∑ x ∈ s, #{v ∈ t | G.Adj x v} := by
  simp only [interedges_def, card_filter, sum_product]

variable [Fintype α] {P : Finpartition (univ : Finset α)}

omit [DecidableRel G.Adj] in
/-- Sending each vertex to its part is a homomorphism from Mathlib's reduced graph
`G.regularityReduced P ε δ` on the vertices to the reduced graph `G.reducedGraph P ε δ` on the
parts. -/
def regularityReducedHom (G : SimpleGraph α) [DecidableRel G.Adj]
    (P : Finpartition (univ : Finset α)) (ε δ : ℝ) :
    G.regularityReduced P ε δ →g G.reducedGraph P ε δ where
  toFun x := ⟨P.part x, P.part_mem.2 (mem_univ x)⟩
  map_rel' {x y} h := by
    obtain ⟨-, S, hS, T, hT, hxS, hyT, hST, huni, hden⟩ := h
    simpa [P.part_eq_of_mem hS hxS, P.part_eq_of_mem hT hyT] using ⟨hST, huni, hden⟩

/-- Passing to the reduced graph `G.regularityReduced P ε δ` along an `ε`-uniform equipartition `P`
into at least `4 / η` parts removes fewer than `(4 * ε + η / 2 + 4 * δ) * card α ^ 2 / 2` edges. -/
lemma card_edgeFinset_sub_card_edgeFinset_regularityReduced_lt [Nonempty α] (hε : 0 < ε)
    (hδ : 0 ≤ δ) (hη : 0 < η) (hP : P.IsEquipartition) (hPε : P.IsUniform G ε)
    (hPη : 4 / η ≤ #P.parts) :
    2 * (#G.edgeFinset - #(G.regularityReduced P ε δ).edgeFinset : ℝ) <
      (4 * ε + η / 2 + 4 * δ) * card α ^ 2 := by
  let A := (P.nonUniforms G ε).biUnion fun (U, V) ↦ U ×ˢ V
  let B := P.parts.biUnion offDiag
  let C := (P.sparsePairs G δ).biUnion fun (U, V) ↦ G.interedges U V
  calc
    _ = (#((univ ×ˢ univ).filter fun (x, y) ↦
          G.Adj x y ∧ ¬(G.regularityReduced P ε δ).Adj x y) : ℝ) := by
      rw [univ_product_univ, mul_sub, filter_and_not, cast_card_sdiff]
      · norm_cast
        rw [two_mul_card_edgeFinset, two_mul_card_edgeFinset]
      · gcongr with xy _
        intro hxy
        exact regularityReduced_le hxy
    _ ≤ #(A ∪ B ∪ C) := by grw [filter_adj_and_not_adj_regularityReduced_subset]
    _ ≤ #A + #B + #C := by norm_cast; grw [card_union_le, card_union_le]
    _ < 4 * ε * card α ^ 2 + η / 2 * card α ^ 2 + 4 * δ * card α ^ 2 := by
      rw [← card_univ]
      linarith [hP.sum_nonUniforms_lt univ_nonempty hε hPε, hP.card_biUnion_offDiag_le hη hPη,
        hP.card_interedges_sparsePairs_le (G := G) hδ]
    _ = _ := by ring

omit [DecidableEq α] [Fintype α] in
/-- Both sides of a pair of positive density are nonempty. -/
private lemma nonempty_and_nonempty_of_edgeDensity_pos {s t : Finset α}
    (h : (0 : ℝ) < G.edgeDensity s t) : s.Nonempty ∧ t.Nonempty := by
  obtain rfl | hs := s.eq_empty_or_nonempty
  · simp at h
  obtain rfl | ht := t.eq_empty_or_nonempty
  · simp at h
  exact ⟨hs, ht⟩

omit [DecidableEq α] [Fintype α] in
/-- If each vertex of a nonempty set `D` has fewer than `δ * #B` neighbors in a nonempty set `B`,
then the density of the pair `(D, B)` is less than `δ`. -/
private lemma edgeDensity_lt_of_forall_card_filter_adj_lt {D B : Finset α} (hD : D.Nonempty)
    (hB : B.Nonempty) (h : ∀ x ∈ D, #{v ∈ B | G.Adj x v} < δ * #B) : G.edgeDensity D B < δ := by
  rw [edgeDensity_def]
  push_cast
  rw [div_lt_iff₀ (by positivity), card_interedges_eq_sum, Nat.cast_sum]
  grw [sum_lt_sum_of_nonempty hD h, sum_const, nsmul_eq_mul]
  linarith

omit [DecidableEq α] [Fintype α] in
/-- In an `ε`-uniform pair `(s, t)` of density at least `2 * δ` with `ε ≤ δ`, fewer than
`#s * ε` vertices of `s` have fewer than `δ * #B` neighbors in a set `B ⊆ t` of at least
`#t * ε` vertices. -/
lemma card_filter_card_filter_adj_lt_lt {s t B : Finset α} (hst : G.IsUniform ε s t)
    (hd : 2 * δ ≤ G.edgeDensity s t) (hδ : 0 < δ) (hεδ : ε ≤ δ) (hB : B ⊆ t)
    (hBt : #t * ε ≤ #B) : #{x ∈ s | #{v ∈ B | G.Adj x v} < δ * #B} < #s * ε := by
  by_contra! h
  have hε := hst.pos
  obtain ⟨hs, ht⟩ := nonempty_and_nonempty_of_edgeDensity_pos (G := G) (by linarith)
  have hD : (0 : ℝ) < #{x ∈ s | #{v ∈ B | G.Adj x v} < δ * #B} := by grw [← h]; positivity
  have hB₀ : (0 : ℝ) < #B := by grw [← hBt]; positivity
  obtain ⟨hlow, -⟩ := abs_lt.1 (hst (filter_subset _ s) hB h hBt)
  linarith [edgeDensity_lt_of_forall_card_filter_adj_lt (G := G) (δ := δ)
    (card_pos.1 (mod_cast hD)) (card_pos.1 (mod_cast hB₀)) (by simp +contextual)]

end SimpleGraph
