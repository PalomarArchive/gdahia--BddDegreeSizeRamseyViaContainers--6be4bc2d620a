/-
Copyright (c) 2026 Gabriel Dahia. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Gabriel Dahia
-/
module

public import Mathlib.Combinatorics.SimpleGraph.Finite
public import Mathlib.Basic.Real.Basic
import Mathlib.Data.Rat.Cast.Order
import Mathlib.Tactic.Lemma
import Mathlib.Tactic.NormNum.Abs
import Mathlib.Tactic.NormNum.DivMod
import Mathlib.Tactic.NormNum.OfScientific
import Mathlib.Tactic.NormNum.Pow
import Mathlib.Tactic.TypeStar

/-!
# The maximum 2-density

The maximum 2-density `m₂(G)` of a graph `G` on at least three vertices is the largest value of
`(e(G[s]) - 1) / (#s - 2)` over the sets `s` of at least three vertices, where `e(G[s])` is the
number of edges of `G` inside `s`.

## Main definitions

* `SimpleGraph.m₂Density G hV`: the maximum 2-density of `G`.

## Main statements

* `SimpleGraph.m₂Density_le_iff`: `m₂(G) ≤ θ` if and only if every set `s` of at least three
  vertices spans at most `θ * (#s - 2) + 1` edges.
* `SimpleGraph.nonempty_hom_top_of_degree_le`: a graph of maximum degree at most `Δ` has a
  homomorphism to the complete graph on `Fin (Δ + 1)`.
-/

@[expose] public section

open Finset

namespace SimpleGraph

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- The maximum 2-density of a graph on at least three vertices: the largest value of
`(e(G[s]) - 1) / (#s - 2)` over the sets `s` of at least three vertices. -/
def m₂Density (G : SimpleGraph V) [DecidableRel G.Adj] (hV : 3 ≤ Fintype.card V) : ℚ :=
  ({s | 3 ≤ #s} : Finset (Finset V)).sup' ⟨univ, by simpa⟩
    fun s ↦ ((#{e ∈ s.sym2 | e ∈ G.edgeSet} : ℚ) - 1) / ((#s : ℚ) - 2)

end SimpleGraph

end

public section

open Finset

namespace SimpleGraph

variable {V : Type*} [Fintype V] [DecidableEq V]

omit [DecidableEq V] in
/-- `m₂(G) ≤ θ` if and only if every set `s` of at least three vertices spans at most
`θ * (#s - 2) + 1` edges. -/
lemma m₂Density_le_iff {G : SimpleGraph V} [DecidableRel G.Adj] (hV : 3 ≤ Fintype.card V)
    {θ : ℝ} :
    G.m₂Density hV ≤ θ ↔
      ∀ s : Finset V, 3 ≤ #s → #{e ∈ s.sym2 | e ∈ G.edgeSet} ≤ θ * (#s - 2) + 1 := by
  rw [m₂Density]
  generalize_proofs H
  rw [apply_sup'_eq_sup'_comp _ _ Rat.cast_mono.map_sup, sup'_le_iff]
  simp only [mem_filter, mem_univ, true_and, Function.comp_apply]
  refine forall₂_congr ?_
  intro s hs
  push_cast
  rw [div_le_iff₀ (sub_pos.2 (by exact_mod_cast hs)), sub_le_iff_le_add]

omit [DecidableEq V] in
/-- Greedy coloring: a graph of maximum degree at most `Δ` has a coloring with `Δ + 1` colors that
is proper on any given finite set `s`. -/
private lemma exists_forall_adj_ne_of_degree_le {G : SimpleGraph V} [DecidableRel G.Adj] {Δ : ℕ}
    (hG : ∀ x, G.degree x ≤ Δ) (s : Finset V) :
    ∃ c : V → Fin (Δ + 1), ∀ x ∈ s, ∀ y ∈ s, G.Adj x y → c x ≠ c y := by
  classical
  induction s using Finset.induction_on with
  | empty => exact ⟨fun _ ↦ 0, by simp⟩
  | insert a s ha ih =>
    obtain ⟨c, hc⟩ := ih
    obtain ⟨i, -, hi⟩ := exists_mem_notMem_of_card_lt_card (s := (G.neighborFinset a).image c)
      (t := univ) (card_image_le.trans_lt (by simpa [Nat.lt_add_one_iff] using hG a))
    refine ⟨Function.update c a i, ?_⟩
    grind [Function.update_apply, Adj.symm, mem_neighborFinset]

omit [DecidableEq V] in
/-- A graph of maximum degree at most `Δ` has a homomorphism to the complete graph on
`Fin (Δ + 1)`, that is, a proper coloring with `Δ + 1` colors. -/
lemma nonempty_hom_top_of_degree_le {G : SimpleGraph V} [DecidableRel G.Adj] {Δ : ℕ}
    (hG : ∀ x, G.degree x ≤ Δ) : Nonempty (G →g (⊤ : SimpleGraph (Fin (Δ + 1)))) := by
  obtain ⟨c, hc⟩ := exists_forall_adj_ne_of_degree_le hG univ
  exact ⟨⟨c, fun h ↦ by simpa using hc _ (mem_univ _) _ (mem_univ _) h⟩⟩

end SimpleGraph
