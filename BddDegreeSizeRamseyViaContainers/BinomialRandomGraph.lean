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
# Partition universality of sparse binomial random graphs

A graph `G` is `r`-partition universal for the graphs on `n` vertices with maximum degree at most
`Δ` if every coloring of the edges of `G` with `r` colors has a color class that contains a copy of
every such graph. The law of the binomial random graph on `V` with edge probability `p` is
`G(V, p)`, that is `SimpleGraph.binomialRandom V p`.

## Main definitions

* `C₂ Δ r`: the constant `C` of Conjecture 2.9.
* `c Δ r`: the constant in the failure probability `exp (-c Δ r * p * n ^ 2)`.
* `n₀ Δ r`: the number of vertices from which on Conjecture 2.9 holds.

## Main statements

* `one_sub_exp_le_binomialRandom_real_forall_edgeLabeling_exists_forall_isContained`:
  Conjecture 2.9. For `Δ ≥ 2`, `r ≥ 2` and `n ≥ n₀ Δ r`, with `N = ⌈C₂ Δ r * n⌉₊` and
  `p ≥ C₂ Δ r * N ^ (-2 / (Δ + 2))`, the binomial random graph `G(Fin N, p)` is `r`-partition
  universal for the graphs on `n` vertices with maximum degree at most `Δ` with probability at
  least `1 - exp (-c Δ r * p * n ^ 2)`.
-/

public section

open Real unitInterval
open scoped SimpleGraph

namespace BoundedDegreeSizeRamseyAndUniversality

/-- The constant `C` of Conjecture 2.9 for maximum degree `Δ` and `r` colors. -/
noncomputable def C₂ (Δ r : ℕ) : ℝ :=
  sorry

/-- The constant `c` in the failure probability `exp (-c Δ r * p * n ^ 2)` of Conjecture 2.9. -/
noncomputable def c (Δ r : ℕ) : ℝ :=
  sorry

/-- The number of vertices `n₀` from which on Conjecture 2.9 holds. -/
noncomputable def n₀ (Δ r : ℕ) : ℕ :=
  sorry

/-- **Conjecture 2.9.** Let `Δ ≥ 2`, `r ≥ 2` and `n ≥ n₀ Δ r`, let `N = ⌈C₂ Δ r * n⌉₊` and let
`p ≥ C₂ Δ r * N ^ (-2 / (Δ + 2))`. Then, with probability at least `1 - exp (-c Δ r * p * n ^ 2)`,
every coloring of the edges of the binomial random graph `G(Fin N, p)` with `r` colors has a color
class that contains a copy of every graph on `Fin n` with maximum degree at most `Δ`. -/
theorem one_sub_exp_le_binomialRandom_real_forall_edgeLabeling_exists_forall_isContained
    {Δ r n : ℕ} (hΔ : 2 ≤ Δ) (hr : 2 ≤ r) (hn : n₀ Δ r ≤ n) {p : I}
    (hp : C₂ Δ r * (⌈C₂ Δ r * n⌉₊ : ℝ) ^ (-2 / (Δ + 2) : ℝ) ≤ p) :
    1 - exp (-c Δ r * p * n ^ 2) ≤ (G(Fin ⌈C₂ Δ r * n⌉₊, p)).real
      {G | ∀ χ : G.EdgeLabeling (Fin r), ∃ i, ∀ (H : SimpleGraph (Fin n)) [DecidableRel H.Adj],
        H.maxDegree ≤ Δ → H ⊑ χ.labelGraph i} := by
  sorry

end BoundedDegreeSizeRamseyAndUniversality
