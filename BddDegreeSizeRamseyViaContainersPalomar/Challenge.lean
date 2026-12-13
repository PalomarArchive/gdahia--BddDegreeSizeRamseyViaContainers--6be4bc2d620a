/-
Copyright (c) 2026 Gabriel Dahia. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Gabriel Dahia
-/
module

public import Mathlib.Combinatorics.SimpleGraph.Coloring.EdgeLabeling
public import Mathlib.Combinatorics.SimpleGraph.Copy
public import Mathlib.Computability.Ackermann
public import Mathlib.Probability.Combinatorics.BinomialRandomGraph.Defs
public import Mathlib.Tactic.TypeStar

/-!
# Size-Ramsey numbers and partition universality for graphs of bounded degree

The `t`-color size-Ramsey number of a graph `H` is the least number of edges of a graph `G` such
that every coloring of the edges of `G` with `t` colors has a color class that contains a copy of
`H`. This file states the main results of "Size-Ramsey for bounded-degree graphs via containers"
and the lower bound for Conlon's conjecture, which follows from the random Ramsey theorem of Rödl
and Ruciński:

* the upper bound `C Δ t * n ^ (2 - 2 * (Δ - 1) / (Δ ^ 2 + Δ - 4)) * log n ^ 3` for the `t`-color
  size-Ramsey numbers of the graphs on `n` vertices with maximum degree at most `Δ ≥ 3`;
* Conlon's conjecture: if `N ≥ C Δ t * n` and `p ≥ C Δ t * N ^ (-2 / (Δ + 2))`, then the binomial
  random graph `G(N, p)` is, with probability at least `1 - exp (-p * n ^ 2 / C Δ t)`, partition
  universal for the graphs on `n` vertices with maximum degree at most `Δ`;
* the same for the graphs with maximum 2-density at most `θ`, for any `θ ≥ 1`, if
  `p ≥ C Δ t * N ^ (-1 / θ) * log N ^ 3`;
* the lower bound for Conlon's conjecture: if `n ≥ Δ + 1` and `p ≤ c Δ * N ^ (-2 / (Δ + 2))`, then
  `G(N, p)` is partition universal for these graphs with probability at most
  `N ^ (-1 / (Δ + 2)) / c Δ`.

A coloring of the edges of `G` with `t` colors is a `SimpleGraph.EdgeLabeling G (Fin t)`, its color
classes are the graphs `χ.labelGraph i`, a copy of `H` in `G` is `H ⊑ G`, and `G(V, p)` is the law
`SimpleGraph.binomialRandom V p` of the binomial random graph on `V` with edge probability `p`.
The constants are `C Δ t = ack (2 * Δ + 128) (Δ + t)` and `c Δ = 1 / ack 64 Δ`, where `ack` is the
Ackermann function.

The proofs are in `Solution.lean`.
-/

@[expose] public section

open Real unitInterval Finset
open scoped SimpleGraph

/-- The maximum 2-density of a graph on at least three vertices: the largest value of
`(e(G[s]) - 1) / (#s - 2)` over the sets `s` of at least three vertices. -/
def SimpleGraph.m₂Density {V : Type*} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (hV : 3 ≤ Fintype.card V) : ℚ :=
  ({s | 3 ≤ #s} : Finset (Finset V)).sup' ⟨univ, by simpa⟩
    fun s ↦ ((#{e ∈ s.sym2 | e ∈ G.edgeSet} : ℚ) - 1) / ((#s : ℚ) - 2)

namespace BddDegreeSizeRamseyViaContainers

/-- The constant `C Δ t = ack (2 * Δ + 128) (Δ + t)` of Theorems 1.1, 1.2 and 1.3 for maximum
degree `Δ` and `t` colors. -/
def C (Δ t : ℕ) : ℕ := ack (2 * Δ + 128) (Δ + t)

/-- The constant `c Δ = 1 / ack 64 Δ` of the lower bound for the threshold of partition
universality for maximum degree `Δ`. -/
noncomputable def c (Δ : ℕ) : ℝ := 1 / ack 64 Δ

/-- **Size-Ramsey numbers of graphs of bounded degree** (Theorem 1.1). For `Δ ≥ 3` and `t ≥ 2`,
the `t`-color size-Ramsey number of a graph `H` on `Fin n` with maximum degree at most `Δ` is at
most `C Δ t * n ^ (2 - 2 * (Δ - 1) / (Δ ^ 2 + Δ - 4)) * log n ^ 3`: some graph `G` with at most
this many edges has the property that every coloring of its edges with `t` colors has a color class
that contains a copy of `H`. -/
theorem multicolour_sizeRamsey_bdd_deg_le' {Δ t n : ℕ} (hΔ : 3 ≤ Δ) (ht : 2 ≤ t)
    (H : SimpleGraph (Fin n)) [DecidableRel H.Adj] (hH : H.maxDegree ≤ Δ) :
    ∃ (N : ℕ) (G : SimpleGraph (Fin N)), G.edgeSet.ncard ≤
        C Δ t * n ^ (2 - 2 * (Δ - 1) / (Δ ^ 2 + Δ - 4) : ℝ) * log n ^ 3 ∧
      ∀ χ : G.EdgeLabeling (Fin t), ∃ i, H ⊑ χ.labelGraph i := by
  sorry

/-- **Conlon's conjecture** (Theorem 1.2). Let `Δ ≥ 2`, `t ≥ 2` and `n : ℕ`. If `N ≥ C Δ t * n`
and `p ≥ C Δ t * N ^ (-2 / (Δ + 2))`, then, with probability at least
`1 - exp (-p * n ^ 2 / C Δ t)`, every coloring of the edges of the binomial random graph
`G(Fin N, p)` with `t` colors has a color class that contains a copy of every graph on `Fin n` with
maximum degree at most `Δ`. -/
theorem bin_random_graph_bdd_deg_partition_univ_thr_le' {Δ t n N : ℕ} (hΔ : 2 ≤ Δ) (ht : 2 ≤ t)
    (hN : C Δ t * n ≤ N) {p : I} (hp : (C Δ t : ℝ) * N ^ (-2 / (Δ + 2) : ℝ) ≤ p) :
    1 - exp (-p * n ^ 2 / C Δ t) ≤ (G(Fin N, p)).real {G | ∀ χ : G.EdgeLabeling (Fin t),
      ∃ i, ∀ (H : SimpleGraph (Fin n)) [DecidableRel H.Adj],
        H.maxDegree ≤ Δ → H ⊑ χ.labelGraph i} := by
  sorry

/-- **Extended Rödl–Ruciński** (Theorem 1.3). Let `Δ ≥ 2`, `t ≥ 2`, `θ ≥ 1` and `n ≥ 3`. If
`N ≥ C Δ t * n` and `p ≥ C Δ t * N ^ (-1 / θ) * log N ^ 3`, then, with probability at least
`1 - exp (-p * n ^ 2 / C Δ t)`, every coloring of the edges of the binomial random graph
`G(Fin N, p)` with `t` colors has a color class that contains a copy of every graph on `Fin n` with
maximum degree at most `Δ` and maximum 2-density at most `θ`. -/
theorem bin_random_graph_m₂_dens_bdd_deg_partition_univ_thr_le' {Δ t n N : ℕ} {θ : ℝ}
    (hΔ : 2 ≤ Δ) (ht : 2 ≤ t) (hn : 3 ≤ n) (hθ : 1 ≤ θ) (hN : C Δ t * n ≤ N) {p : I}
    (hp : C Δ t * N ^ (-1 / θ) * log N ^ 3 ≤ p) :
    1 - exp (-p * n ^ 2 / C Δ t) ≤ (G(Fin N, p)).real
      {G | ∀ χ : G.EdgeLabeling (Fin t), ∃ i, ∀ (H : SimpleGraph (Fin n)) [DecidableRel H.Adj],
        H.maxDegree ≤ Δ ∧ H.m₂Density (by simpa) ≤ θ → H ⊑ χ.labelGraph i} := by
  sorry

/-- **The lower bound for Conlon's conjecture.** Let `Δ ≥ 2`, `t ≥ 2` and `n ≥ Δ + 1`. If
`p ≤ c Δ * N ^ (-2 / (Δ + 2))`, then, with probability at most `N ^ (-1 / (Δ + 2)) / c Δ`, every
coloring of the edges of the binomial random graph `G(Fin N, p)` with `t` colors has a color class
that contains a copy of every graph on `Fin n` with maximum degree at most `Δ`. -/
theorem le_bin_random_graph_bdd_deg_partition_univ_thr' {Δ t n N : ℕ} (hΔ : 2 ≤ Δ) (ht : 2 ≤ t)
    (hn : Δ + 1 ≤ n) {p : I} (hp : p ≤ c Δ * N ^ (-2 / (Δ + 2) : ℝ)) :
    (G(Fin N, p)).real {G | ∀ χ : G.EdgeLabeling (Fin t), ∃ i, ∀ (H : SimpleGraph (Fin n))
      [DecidableRel H.Adj], H.maxDegree ≤ Δ → H ⊑ χ.labelGraph i} ≤
      N ^ (-1 / (Δ + 2) : ℝ) / c Δ := by
  sorry

end BddDegreeSizeRamseyViaContainers
