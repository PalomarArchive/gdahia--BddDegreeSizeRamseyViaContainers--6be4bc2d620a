/-
Copyright (c) 2026 Gabriel Dahia. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Gabriel Dahia
-/
module

public import Mathlib.Combinatorics.SimpleGraph.Basic
import Mathlib.Algebra.Order.Field.Basic
import Mathlib.Combinatorics.SimpleGraph.Finite
import Mathlib.Tactic.Lemma
import Mathlib.Tactic.Positivity.Finset
import Mathlib.Tactic.TypeStar

/-!
# Counting graphs with few edges

## Main statements

* `SimpleGraph.ncard_setOf_ncard_edgeSet_le_le`: there are at most `(N ^ 2 + 1) ^ m` graphs with
  at most `m` edges on `N` vertices.
-/

public section

namespace SimpleGraph

variable {V : Type*} [Fintype V]

/-- There are at most `(N ^ 2 + 1) ^ m` graphs with at most `m` edges on `N` vertices. -/
lemma ncard_setOf_ncard_edgeSet_le_le (m : ℕ) :
    {G : SimpleGraph V | G.edgeSet.ncard ≤ m}.ncard ≤ (Fintype.card V ^ 2 + 1) ^ m := by
  classical
  have hsub : {G : SimpleGraph V | G.edgeSet.ncard ≤ m} ⊆
      Set.range fun g : Fin m → Option (Sym2 V) ↦ fromEdgeSet {e | some e ∈ Set.range g} := by
    intro G (hG : G.edgeSet.ncard ≤ m)
    rw [← coe_edgeFinset, Set.ncard_coe_finset] at hG
    refine ⟨fun i ↦ G.edgeFinset.toList[(i : ℕ)]?, ?_⟩
    have : {e | some e ∈ Set.range fun i : Fin m ↦ G.edgeFinset.toList[(i : ℕ)]?} =
        G.edgeSet := by
      ext e
      rw [← mem_edgeFinset, ← Finset.mem_toList, List.mem_iff_getElem?]
      constructor
      · rintro ⟨i, h⟩
        exact ⟨i, h⟩
      · rintro ⟨n, hn⟩
        exact ⟨⟨n, by grind [List.getElem?_eq_some_iff, Finset.length_toList]⟩, hn⟩
    dsimp only
    rw [this, fromEdgeSet_edgeSet]
  grw [Set.ncard_le_ncard hsub, ← Set.image_univ, Set.ncard_image_le, Set.ncard_univ,
    Nat.card_eq_fintype_card, Fintype.card_fun, Fintype.card_option, Fintype.card_fin,
    Fintype.card_le_of_surjective _ Sym2.mk_surjective, Fintype.card_prod, sq]

end SimpleGraph
