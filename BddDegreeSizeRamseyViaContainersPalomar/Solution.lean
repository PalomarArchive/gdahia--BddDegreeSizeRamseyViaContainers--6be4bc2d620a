/-
Copyright (c) 2026 Gabriel Dahia. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Gabriel Dahia
-/
module -- shake: keep-all

public import Mathlib.Combinatorics.SimpleGraph.Coloring.EdgeLabeling
public import Mathlib.Combinatorics.SimpleGraph.Copy
public import Mathlib.Probability.Combinatorics.BinomialRandomGraph.Defs
public import Mathlib.Tactic.TypeStar
public import BddDegreeSizeRamseyViaContainers.Basic
public import BddDegreeSizeRamseyViaContainers.SimpleGraph.TwoDensity
import BddDegreeSizeRamseyViaContainers.BinomialRandomGraph
import BddDegreeSizeRamseyViaContainers.SizeRamsey

/-!
# Size-Ramsey numbers and partition universality for graphs of bounded degree

The statements of `Challenge.lean`, each proved by the library theorem with the same name without
the prime. The constants `C₁`, `C₂` and `c` are those of
`BddDegreeSizeRamseyViaContainers.Basic`, and `SimpleGraph.m₂Density` is that of
`BddDegreeSizeRamseyViaContainers.SimpleGraph.TwoDensity`.
-/

public section

open Real unitInterval
open scoped SimpleGraph

namespace BddDegreeSizeRamseyViaContainers

/-- **Size-Ramsey numbers of graphs of bounded degree** (Theorem 1.1). For `Δ ≥ 3` and `t ≥ 2`,
the `t`-color size-Ramsey number of a graph `H` on `Fin n` with maximum degree at most `Δ` is at
most `C₁ Δ t * n ^ (2 - 2 * (Δ - 1) / (Δ ^ 2 + Δ - 4)) * log n ^ 3`: some graph `G` with at most
this many edges has the property that every coloring of its edges with `t` colors has a color class
that contains a copy of `H`. -/
theorem multicolour_sizeRamsey_bdd_deg_le' {Δ t n : ℕ} (hΔ : 3 ≤ Δ) (ht : 2 ≤ t)
    (H : SimpleGraph (Fin n)) [DecidableRel H.Adj] (hH : H.maxDegree ≤ Δ) :
    ∃ (N : ℕ) (G : SimpleGraph (Fin N)), G.edgeSet.ncard ≤
        C₁ Δ t * n ^ (2 - 2 * (Δ - 1) / (Δ ^ 2 + Δ - 4) : ℝ) * log n ^ 3 ∧
      ∀ χ : G.EdgeLabeling (Fin t), ∃ i, H ⊑ χ.labelGraph i :=
  multicolour_sizeRamsey_bdd_deg_le hΔ ht H hH

/-- **Conlon's conjecture** (Theorem 1.2). Let `Δ ≥ 2`, `t ≥ 2` and `n : ℕ`. If
`N ≥ ⌈C₂ Δ t * n⌉₊` and `p ≥ C₂ Δ t * N ^ (-2 / (Δ + 2))`, then, with probability at least
`1 - exp (-c Δ t * p * n ^ 2)`, every coloring of the edges of the binomial random graph
`G(Fin N, p)` with `t` colors has a color class that contains a copy of every graph on `Fin n` with
maximum degree at most `Δ`. -/
theorem bin_random_graph_bdd_deg_partition_univ_thr_le' {Δ t n N : ℕ} (hΔ : 2 ≤ Δ) (ht : 2 ≤ t)
    (hN : ⌈C₂ Δ t * n⌉₊ ≤ N) {p : I} (hp : C₂ Δ t * N ^ (-2 / (Δ + 2) : ℝ) ≤ p) :
    1 - exp (-c Δ t * p * n ^ 2) ≤ (G(Fin N, p)).real {G | ∀ χ : G.EdgeLabeling (Fin t),
      ∃ i, ∀ (H : SimpleGraph (Fin n)) [DecidableRel H.Adj],
        H.maxDegree ≤ Δ → H ⊑ χ.labelGraph i} :=
  bin_random_graph_bdd_deg_partition_univ_thr_le hΔ ht hN hp

/-- **Extended Rödl–Ruciński** (Theorem 1.3). Let `Δ ≥ 2`, `t ≥ 2`, `θ ≥ 1` and `n ≥ 3`. If
`N ≥ ⌈C₂ Δ t * n⌉₊` and `p ≥ C₂ Δ t * N ^ (-1 / θ) * log N ^ 3`, then, with probability at least
`1 - exp (-c Δ t * p * n ^ 2)`, every coloring of the edges of the binomial random graph
`G(Fin N, p)` with `t` colors has a color class that contains a copy of every graph on `Fin n` with
maximum degree at most `Δ` and maximum 2-density at most `θ`. -/
theorem bin_random_graph_m₂_dens_bdd_deg_partition_univ_thr_le' {Δ t n N : ℕ} {θ : ℝ}
    (hΔ : 2 ≤ Δ) (ht : 2 ≤ t) (hn : 3 ≤ n) (hθ : 1 ≤ θ) (hN : ⌈C₂ Δ t * n⌉₊ ≤ N) {p : I}
    (hp : C₂ Δ t * N ^ (-1 / θ) * log N ^ 3 ≤ p) :
    1 - exp (-c Δ t * p * n ^ 2) ≤ (G(Fin N, p)).real
      {G | ∀ χ : G.EdgeLabeling (Fin t), ∃ i, ∀ (H : SimpleGraph (Fin n)) [DecidableRel H.Adj],
        H.maxDegree ≤ Δ ∧ H.m₂Density (by simpa) ≤ θ → H ⊑ χ.labelGraph i} :=
  bin_random_graph_m₂_dens_bdd_deg_partition_univ_thr_le hΔ ht hn hθ hN hp

end BddDegreeSizeRamseyViaContainers
