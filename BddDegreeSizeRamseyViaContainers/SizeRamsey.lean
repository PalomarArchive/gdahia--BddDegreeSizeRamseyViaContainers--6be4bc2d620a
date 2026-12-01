/-
Copyright (c) 2026 Gabriel Dahia. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Gabriel Dahia
-/
module

public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Combinatorics.SimpleGraph.Coloring.EdgeLabeling
public import Mathlib.Combinatorics.SimpleGraph.Copy

/-!
# Size-Ramsey numbers of graphs of bounded degree

The `r`-color size-Ramsey number of a graph `H` is the least number of edges of a graph `G` such
that every coloring of the edges of `G` with `r` colors has a color class that contains a copy of
`H`. A coloring of the edges of `G` with `r` colors is a `SimpleGraph.EdgeLabeling G (Fin r)`, and
its color classes are the graphs `χ.labelGraph i`.

## Main definitions

* `C₁ Δ r`: the constant of the bound on the size-Ramsey numbers.

## Main statements

* `exists_ncard_edgeSet_le_forall_edgeLabeling_exists_isContained`: for `Δ ≥ 2` and `r ≥ 2`, the
  `r`-color size-Ramsey number of a graph on `n` vertices with maximum degree at most `Δ` is at
  most `C₁ Δ r * n ^ (2 - 2 * (Δ - 1) / (Δ ^ 2 + Δ - 4)) * log n ^ 3`.
-/

public section

open Real
open scoped SimpleGraph

namespace BoundedDegreeSizeRamseyAndUniversality

/-- The constant of the bound on the `r`-color size-Ramsey numbers of graphs with maximum degree
at most `Δ`. -/
noncomputable def C₁ (Δ r : ℕ) : ℝ :=
  sorry

/-- **Size-Ramsey numbers of graphs of bounded degree.** For `Δ ≥ 2` and `r ≥ 2`, the `r`-color
size-Ramsey number of a graph `H` on `Fin n` with maximum degree at most `Δ` is at most
`C₁ Δ r * n ^ (2 - 2 * (Δ - 1) / (Δ ^ 2 + Δ - 4)) * log n ^ 3`: some graph `G` with at most this
many edges has the property that every coloring of its edges with `r` colors has a color class
that contains a copy of `H`. -/
theorem exists_ncard_edgeSet_le_forall_edgeLabeling_exists_isContained {Δ r n : ℕ} (hΔ : 2 ≤ Δ)
    (hr : 2 ≤ r) (H : SimpleGraph (Fin n)) [DecidableRel H.Adj] (hH : H.maxDegree ≤ Δ) :
    ∃ (N : ℕ) (G : SimpleGraph (Fin N)), G.edgeSet.ncard ≤
        C₁ Δ r * (n : ℝ) ^ (2 - 2 * (Δ - 1) / (Δ ^ 2 + Δ - 4) : ℝ) * log n ^ 3 ∧
      ∀ χ : G.EdgeLabeling (Fin r), ∃ i, H ⊑ χ.labelGraph i := by
  sorry

end BoundedDegreeSizeRamseyAndUniversality
