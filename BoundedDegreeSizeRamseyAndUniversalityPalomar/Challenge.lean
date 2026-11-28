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

The `r`-color size-Ramsey number of a graph `H` is the least number of edges of a graph `G` such
that every coloring of the edges of `G` with `r` colors has a color class that contains a copy of
`H`. This file states the upper bound
`C₁ Δ r * n ^ (2 - 2 * (Δ - 1) / (Δ ^ 2 + Δ - 4)) * log n ^ 3` for the `r`-color size-Ramsey
numbers of the graphs on `n` vertices with maximum degree at most `Δ`, and Conjecture 2.9: for
`n ≥ n₀ Δ r`, the binomial random graph on `N = ⌈C₂ Δ r * n⌉₊` vertices with edge probability
`p ≥ C₂ Δ r * N ^ (-2 / (Δ + 2))` is, with probability at least `1 - exp (-c Δ r * p * n ^ 2)`,
partition universal for these graphs.

A coloring of the edges of `G` with `r` colors is a `SimpleGraph.EdgeLabeling G (Fin r)`, its color
classes are the graphs `χ.labelGraph i`, a copy of `H` in `G` is `H ⊑ G`, and `G(V, p)` is the law
`SimpleGraph.binomialRandom V p` of the binomial random graph on `V` with edge probability `p`.

The proofs are in `Solution.lean`.
-/

@[expose] public section

open Real unitInterval
open scoped SimpleGraph

namespace BoundedDegreeSizeRamseyAndUniversality

/-- The constant of the bound on the `r`-color size-Ramsey numbers of graphs with maximum degree
at most `Δ`. -/
noncomputable def C₁ (Δ r : ℕ) : ℝ :=
  sorry

/-- The constant `C` of Conjecture 2.9 for maximum degree `Δ` and `r` colors. -/
noncomputable def C₂ (Δ r : ℕ) : ℝ :=
  sorry

/-- The constant `c` in the failure probability `exp (-c Δ r * p * n ^ 2)` of Conjecture 2.9. -/
noncomputable def c (Δ r : ℕ) : ℝ :=
  sorry

/-- The number of vertices `n₀` from which on Conjecture 2.9 holds. -/
noncomputable def n₀ (Δ r : ℕ) : ℕ :=
  sorry

/-- **Size-Ramsey numbers of graphs of bounded degree.** For `Δ ≥ 2` and `r ≥ 2`, the `r`-color
size-Ramsey number of a graph `H` on `Fin n` with maximum degree at most `Δ` is at most
`C₁ Δ r * n ^ (2 - 2 * (Δ - 1) / (Δ ^ 2 + Δ - 4)) * log n ^ 3`: some graph `G` with at most this
many edges has the property that every coloring of its edges with `r` colors has a color class
that contains a copy of `H`. -/
theorem exists_ncard_edgeSet_le_forall_edgeLabeling_exists_isContained' {Δ r n : ℕ} (hΔ : 2 ≤ Δ)
    (hr : 2 ≤ r) (H : SimpleGraph (Fin n)) [DecidableRel H.Adj] (hH : H.maxDegree ≤ Δ) :
    ∃ (N : ℕ) (G : SimpleGraph (Fin N)), G.edgeSet.ncard ≤
        C₁ Δ r * (n : ℝ) ^ (2 - 2 * (Δ - 1) / (Δ ^ 2 + Δ - 4) : ℝ) * log n ^ 3 ∧
      ∀ χ : G.EdgeLabeling (Fin r), ∃ i, H ⊑ χ.labelGraph i := by
  sorry

/-- **Conjecture 2.9.** Let `Δ ≥ 2`, `r ≥ 2` and `n ≥ n₀ Δ r`, let `N = ⌈C₂ Δ r * n⌉₊` and let
`p ≥ C₂ Δ r * N ^ (-2 / (Δ + 2))`. Then, with probability at least `1 - exp (-c Δ r * p * n ^ 2)`,
every coloring of the edges of the binomial random graph `G(Fin N, p)` with `r` colors has a color
class that contains a copy of every graph on `Fin n` with maximum degree at most `Δ`. -/
theorem one_sub_exp_le_binomialRandom_real_forall_edgeLabeling_exists_forall_isContained'
    {Δ r n : ℕ} (hΔ : 2 ≤ Δ) (hr : 2 ≤ r) (hn : n₀ Δ r ≤ n) {p : I}
    (hp : C₂ Δ r * (⌈C₂ Δ r * n⌉₊ : ℝ) ^ (-2 / (Δ + 2) : ℝ) ≤ p) :
    1 - exp (-c Δ r * p * n ^ 2) ≤ (G(Fin ⌈C₂ Δ r * n⌉₊, p)).real
      {G | ∀ χ : G.EdgeLabeling (Fin r), ∃ i, ∀ (H : SimpleGraph (Fin n)) [DecidableRel H.Adj],
        H.maxDegree ≤ Δ → H ⊑ χ.labelGraph i} := by
  sorry

end BoundedDegreeSizeRamseyAndUniversality
