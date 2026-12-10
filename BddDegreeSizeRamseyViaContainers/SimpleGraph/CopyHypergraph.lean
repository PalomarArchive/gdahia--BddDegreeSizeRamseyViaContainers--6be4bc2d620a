/-
Copyright (c) 2026 Gabriel Dahia. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Gabriel Dahia
-/
module

public import HypergraphContainers.Hypergraph.Basic
public import Mathlib.Combinatorics.SimpleGraph.Copy
import Mathlib.Tactic.Lemma
import Mathlib.Tactic.TypeStar

/-!
# The hypergraph of copies of a graph

The copies of a graph `H` in the complete graph on `V` form a hypergraph on `Sym2 V`. Its vertices
are the edges of the complete graph on `V`, its edges are the edge sets of the copies of `H`, and
its independent sets are the edge sets of the graphs without a copy of `H`.

## Main definitions

* `SimpleGraph.copyHypergraph H V`: the hypergraph of the copies of `H` in the complete graph on
  `V`.

## Main statements

* `SimpleGraph.edgeSet_fromEdgeSet_eq_of_subset`: a set of edges of a graph is the edge set of
  the graph it spans.
* `SimpleGraph.ncard_vertexSet_copyHypergraph`: `copyHypergraph H V` has `N.choose 2` vertices,
  where `N = |V|`.
* `SimpleGraph.isIndep_copyHypergraph_iff`: the edge set of a graph is independent in
  `copyHypergraph H V` if and only if the graph has no copy of `H`.
* `SimpleGraph.mem_edgeSet_induce_copyHypergraph`: the edge set of a copy of `H` in `X` is an edge
  of the subhypergraph of `copyHypergraph H V` induced by the edges of `X`.
-/

public section

open Hypergraph

namespace SimpleGraph

variable {U V : Type*} {H : SimpleGraph U}

/-- A set of edges of a graph is the edge set of the graph it spans. -/
lemma edgeSet_fromEdgeSet_eq_of_subset {G : SimpleGraph V} {s : Set (Sym2 V)}
    (hs : s ⊆ G.edgeSet) : (fromEdgeSet s).edgeSet = s := by
  rw [edgeSet_fromEdgeSet, sdiff_eq_left]
  exact G.disjoint_edgeSet_diagSet.mono_left hs

/-- The hypergraph of the copies of `H` in the complete graph on `V`: its vertices are the edges of
the complete graph on `V`, and its edges are the edge sets of the copies of `H`. -/
@[expose]
def copyHypergraph (H : SimpleGraph U) (V : Type*) : Hypergraph (Sym2 V) where
  vertexSet := (⊤ : SimpleGraph V).edgeSet
  edgeSet := Set.range fun f : U ↪ V ↦ (H.map f).edgeSet
  subset_vertexSet_of_mem_edgeSet' := by
    rintro _ ⟨f, rfl⟩
    exact edgeSet_subset_edgeSet.2 le_top

@[simp]
private lemma vertexSet_copyHypergraph :
    V(copyHypergraph H V) = (⊤ : SimpleGraph V).edgeSet := rfl

/-- The hypergraph `copyHypergraph H V` has `N.choose 2` vertices, where `N = |V|`. -/
lemma ncard_vertexSet_copyHypergraph [Fintype V] :
    V(copyHypergraph H V).ncard = (Fintype.card V).choose 2 := by
  classical
  rw [vertexSet_copyHypergraph, ← coe_edgeFinset, Set.ncard_coe_finset,
    card_edgeFinset_top_eq_card_choose_two]

/-- The edge set of a graph `G` is independent in `copyHypergraph H V` if and only if `G` has no
copy of `H`. -/
lemma isIndep_copyHypergraph_iff {G : SimpleGraph V} :
    (copyHypergraph H V).IsIndep G.edgeSet ↔ H.Free G := by
  rw [← not_iff_not, not_not, isContained_iff_exists_le_comap]
  simp [IsIndep, copyHypergraph, map_le_iff_le_comap]

/-- The edge set of a copy of `H` in `X` is an edge of the subhypergraph of `copyHypergraph H V`
induced by the edges of `X`. -/
lemma mem_edgeSet_induce_copyHypergraph {X : SimpleGraph V} (f : H.Copy X) :
    (H.map f).edgeSet ∈ E((copyHypergraph H V).induce X.edgeSet) :=
  ⟨⟨f.toEmbedding, rfl⟩, edgeSet_subset_edgeSet.2 (map_le_of_le_comap f.toHom.le_comap)⟩

end SimpleGraph
