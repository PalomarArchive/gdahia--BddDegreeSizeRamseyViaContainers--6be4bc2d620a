/-
Copyright (c) 2026 Gabriel Dahia. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Gabriel Dahia
-/
module

public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Combinatorics.SimpleGraph.Coloring.EdgeLabeling
public import Mathlib.Combinatorics.SimpleGraph.Copy
public import Mathlib.Probability.Combinatorics.BinomialRandomGraph.Defs

/-!
# Size-Ramsey numbers and partition universality for graphs of bounded degree

The `t`-color size-Ramsey number of a graph `H` is the least number of edges of a graph `G` such
that every coloring of the edges of `G` with `t` colors has a color class that contains a copy of
`H`. This file states the upper bound
`C₁ Δ t * n ^ (2 - 2 * (Δ - 1) / (Δ ^ 2 + Δ - 4)) * log n ^ 3` for the `t`-color size-Ramsey
numbers of the graphs on `n` vertices with maximum degree at most `Δ`, and Conlon's conjecture: for
`n ≥ n₀ Δ t`, the binomial random graph on `N = ⌈C₂ Δ t * n⌉₊` vertices with edge probability
`p ≥ C₂ Δ t * N ^ (-2 / (Δ + 2))` is, with probability at least `1 - exp (-c Δ t * p * n ^ 2)`,
partition universal for these graphs.

A coloring of the edges of `G` with `t` colors is a `SimpleGraph.EdgeLabeling G (Fin t)`, its color
classes are the graphs `χ.labelGraph i`, a copy of `H` in `G` is `H ⊑ G`, and `G(V, p)` is the law
`SimpleGraph.binomialRandom V p` of the binomial random graph on `V` with edge probability `p`.

The proofs are in `Solution.lean`.
-/

@[expose] public section

open Real unitInterval Finset
open scoped SimpleGraph

def SimpleGraph.m₂Density {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (hV : 3 ≤ Fintype.card V) : ℚ :=
  ({s | 3 ≤ #s} : Finset (Finset V)).sup' ⟨univ, by simpa⟩
    fun s ↦ ((#{e ∈ s.sym2 | e ∈ G.edgeSet} : ℚ) - 1) / ((#s : ℚ) - 2)

namespace BoundedDegreeSizeRamseyAndUniversality

/-- The constant of the bound on the `t`-color size-Ramsey numbers of graphs with maximum degree
at most `Δ`. -/
noncomputable def C₁ (Δ t : ℕ) : ℝ :=
  sorry

/-- The constant `C` of Conlon's conjecture for maximum degree `Δ` and `t` colors. -/
noncomputable def C₂ (Δ t : ℕ) : ℝ :=
  sorry

/-- The constant `c` in the failure probability `exp(-c Δ t * p * n ^ 2)`. -/
noncomputable def c (Δ t : ℕ) : ℝ :=
  sorry

/-- **Size-Ramsey numbers of graphs of bounded degree.** For `Δ ≥ 2` and `t ≥ 2`, the `t`-color
size-Ramsey number of a graph `H` on `Fin n` with maximum degree at most `Δ` is at most
`C₁ Δ t * n ^ (2 - 2 * (Δ - 1) / (Δ ^ 2 + Δ - 4)) * log n ^ 3`: some graph `G` with at most this
many edges has the property that every coloring of its edges with `t` colors has a color class
that contains a copy of `H`. -/
theorem multicolour_sizeRamsey_bdd_deg_le {Δ t n : ℕ} (hΔ : 2 ≤ Δ) (ht : 2 ≤ t)
    (H : SimpleGraph (Fin n)) [DecidableRel H.Adj] (hH : H.maxDegree ≤ Δ) :
    ∃ (N : ℕ) (G : SimpleGraph (Fin N)), G.edgeSet.ncard ≤
        C₁ Δ t * n ^ (2 - 2 * (Δ - 1) / (Δ ^ 2 + Δ - 4) : ℝ) * log n ^ 3 ∧
      ∀ χ : G.EdgeLabeling (Fin t), ∃ i, H ⊑ χ.labelGraph i := by
  sorry

/-- **Conlon's conjecture** Let `Δ ≥ 2`, `t ≥ 2` and `n : ℕ`. If `N ≥ ⌈C₂ Δ t * n⌉₊` and
`p ≥ C₂ Δ t * N ^ (-2 / (Δ + 2))`, then, with probability at least `1 - exp (-c Δ t * p * n ^ 2)`,
every coloring of the edges of the binomial random graph `G(Fin N, p)` with `t` colors has a color
class that contains a copy of every graph on `Fin n` with maximum degree at most `Δ`. -/
theorem bin_random_graph_bdd_deg_partition_univ_thr_le {Δ t n N : ℕ} (hΔ : 2 ≤ Δ) (ht : 2 ≤ t)
    (hN : ⌈C₂ Δ t * n⌉₊ ≤ N) {p : I} (hp : C₂ Δ t * N ^ (-2 / (Δ + 2) : ℝ) ≤ p) :
    1 - exp (-c Δ t * p * n ^ 2) ≤ (G(Fin N, p)).real {G | ∀ χ : G.EdgeLabeling (Fin t),
      ∃ i, ∀ (H : SimpleGraph (Fin n)) [DecidableRel H.Adj],
        H.maxDegree ≤ Δ → H ⊑ χ.labelGraph i} := by
  sorry

/-- **Extended Rödl–Ruciński** Let `Δ ≥ 2`, `t ≥ 2`, `θ ≥ 1` and `n ≥ 3`. If `N ≥ ⌈C₂ Δ t * n⌉₊` and
`p ≥ C₂ Δ t * N ^ (-1 / θ) * log N ^ 3`, then, with probability at least
`1 - exp (-c Δ t * p * n ^ 2)`, every coloring of the edges of the binomial random graph
`G(Fin N, p)` with `t` colors has a color class that contains a copy of every graph on `Fin n` with
maximum degree at most `Δ` and m₂ density at most `θ`. -/
theorem bin_random_graph_m₂_dens_bdd_deg_partition_univ_thr_le {Δ t n N : ℕ} {θ : ℝ} (hΔ : 2 ≤ Δ)
    (ht : 2 ≤ t) (hn : 3 ≤ n) (hθ : 1 ≤ θ) (hN : ⌈C₂ Δ t * n⌉₊ ≤ N) {p : I}
    (hp : C₂ Δ t * N ^ (-1 / θ) * log N ^ 3 ≤ p) :
    1 - exp (-c Δ t * p * n ^ 2) ≤ (G(Fin N, p)).real
      {G | ∀ χ : G.EdgeLabeling (Fin t), ∃ i, ∀ (H : SimpleGraph (Fin n)) [DecidableRel H.Adj],
        H.maxDegree ≤ Δ ∧ H.m₂Density (by simpa) ≤ θ → H ⊑ χ.labelGraph i} := by
  sorry

end BoundedDegreeSizeRamseyAndUniversality
