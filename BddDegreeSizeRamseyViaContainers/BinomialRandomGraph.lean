/-
Copyright (c) 2026 Gabriel Dahia. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Gabriel Dahia
-/
module

public import Mathlib.Combinatorics.SimpleGraph.Coloring.EdgeLabeling
public import Mathlib.Combinatorics.SimpleGraph.Copy
public import Mathlib.Probability.Combinatorics.BinomialRandomGraph.Defs
public import BddDegreeSizeRamseyViaContainers.Basic
public import BddDegreeSizeRamseyViaContainers.SimpleGraph.TwoDensity
import BddDegreeSizeRamseyViaContainers.BinomialRandomGraph.TwoDensity
import BddDegreeSizeRamseyViaContainers.BinomialRandomGraph.Universality
import Mathlib.Tactic.Lemma

/-!
# Partition universality of sparse binomial random graphs

A graph `G` is `t`-partition universal for a family of graphs if every coloring of the edges of
`G` with `t` colors has a color class that contains a copy of every graph of the family. The law of
the binomial random graph on `V` with edge probability `p` is `G(V, p)`, that is
`SimpleGraph.binomialRandom V p`.

The constants `C₂` and `c` of the statements are defined in
`BddDegreeSizeRamseyViaContainers.Basic`.

## Main statements

* `BddDegreeSizeRamseyViaContainers.bin_random_graph_bdd_deg_partition_univ_thr_le`: Theorem 1.2
  of the paper, Conlon's conjecture. If `N ≥ ⌈C₂ Δ t * n⌉₊` and `p ≥ C₂ Δ t * N ^ (-2 / (Δ + 2))`,
  then `G(Fin N, p)` is `t`-partition universal for the graphs on `Fin n` with maximum degree at
  most `Δ` with probability at least `1 - exp (-c Δ t * p * n ^ 2)`.
* `BddDegreeSizeRamseyViaContainers.bin_random_graph_m₂_dens_bdd_deg_partition_univ_thr_le`:
  Theorem 1.3 of the paper. If `N ≥ ⌈C₂ Δ t * n⌉₊` and `p ≥ C₂ Δ t * N ^ (-1 / θ) * log N ^ 3`,
  then `G(Fin N, p)` is `t`-partition universal for the graphs on `Fin n` with maximum degree at
  most `Δ` and maximum 2-density at most `θ` with probability at least
  `1 - exp (-c Δ t * p * n ^ 2)`.
-/

public section

open Real unitInterval
open scoped SimpleGraph

namespace BddDegreeSizeRamseyViaContainers

/-- If `c ≤ c'`, then `1 - exp (-c * p * n ^ 2) ≤ 1 - exp (-c' * p * n ^ 2)`. -/
private lemma one_sub_exp_le_one_sub_exp {c' : ℝ} {p : I} {n : ℕ} (h : c Δ t ≤ c') :
    1 - exp (-c Δ t * p * n ^ 2) ≤ 1 - exp (-c' * p * n ^ 2) := by
  have := nonneg p
  gcongr

/-- **Conlon's conjecture** (Theorem 1.2). Let `Δ ≥ 2`, `t ≥ 2` and `n : ℕ`. If
`N ≥ ⌈C₂ Δ t * n⌉₊` and `p ≥ C₂ Δ t * N ^ (-2 / (Δ + 2))`, then, with probability at least
`1 - exp (-c Δ t * p * n ^ 2)`, every coloring of the edges of the binomial random graph
`G(Fin N, p)` with `t` colors has a color class that contains a copy of every graph on `Fin n` with
maximum degree at most `Δ`. -/
theorem bin_random_graph_bdd_deg_partition_univ_thr_le {Δ t n N : ℕ} (hΔ : 2 ≤ Δ) (ht : 2 ≤ t)
    (hN : ⌈C₂ Δ t * n⌉₊ ≤ N) {p : I} (hp : C₂ Δ t * N ^ (-2 / (Δ + 2) : ℝ) ≤ p) :
    1 - exp (-c Δ t * p * n ^ 2) ≤ (G(Fin N, p)).real {G | ∀ χ : G.EdgeLabeling (Fin t),
      ∃ i, ∀ (H : SimpleGraph (Fin n)) [DecidableRel H.Adj],
        H.maxDegree ≤ Δ → H ⊑ χ.labelGraph i} := by
  grw [one_sub_exp_le_one_sub_exp (min_le_left _ _)]
  apply SimpleGraph.one_sub_exp_le_binomialRandom_real_of_maxDegree_le hΔ ht
  · grw [← hN, C₂, ← le_max_left]
  · grw [← hp, C₂, ← le_max_left]

/-- **Extended Rödl–Ruciński** (Theorem 1.3). Let `Δ ≥ 2`, `t ≥ 2`, `θ ≥ 1` and `n ≥ 3`. If
`N ≥ ⌈C₂ Δ t * n⌉₊` and `p ≥ C₂ Δ t * N ^ (-1 / θ) * log N ^ 3`, then, with probability at least
`1 - exp (-c Δ t * p * n ^ 2)`, every coloring of the edges of the binomial random graph
`G(Fin N, p)` with `t` colors has a color class that contains a copy of every graph on `Fin n` with
maximum degree at most `Δ` and maximum 2-density at most `θ`. -/
theorem bin_random_graph_m₂_dens_bdd_deg_partition_univ_thr_le {Δ t n N : ℕ} {θ : ℝ}
    (hΔ : 2 ≤ Δ) (ht : 2 ≤ t) (hn : 3 ≤ n) (hθ : 1 ≤ θ) (hN : ⌈C₂ Δ t * n⌉₊ ≤ N) {p : I}
    (hp : C₂ Δ t * N ^ (-1 / θ) * log N ^ 3 ≤ p) :
    1 - exp (-c Δ t * p * n ^ 2) ≤ (G(Fin N, p)).real
      {G | ∀ χ : G.EdgeLabeling (Fin t), ∃ i, ∀ (H : SimpleGraph (Fin n)) [DecidableRel H.Adj],
        H.maxDegree ≤ Δ ∧ H.m₂Density (by simpa) ≤ θ → H ⊑ χ.labelGraph i} := by
  grw [one_sub_exp_le_one_sub_exp (min_le_right _ _)]
  apply SimpleGraph.one_sub_exp_le_binomialRandom_real_of_m₂Density_le hΔ ht hn hθ
  · grw [← hN, C₂, ← le_max_right]
  · grw [← hp, C₂, ← le_max_right]

end BddDegreeSizeRamseyViaContainers
