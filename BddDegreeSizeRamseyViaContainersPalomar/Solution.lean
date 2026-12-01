/-
Copyright (c) 2026 Gabriel Dahia. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Gabriel Dahia
-/
module -- shake: keep-all

public import BoundedDegreeSizeRamseyAndUniversality.BinomialRandomGraph
public import BoundedDegreeSizeRamseyAndUniversality.SizeRamsey

/-!
# Size-Ramsey numbers and partition universality for graphs of bounded degree

The statements of `Challenge.lean`, each proved by the library theorem with the same name without
the prime. The constants `C₁`, `C₂`, `c` and `n₀` are those of the library.
-/

public section

open Real unitInterval
open scoped SimpleGraph

namespace BoundedDegreeSizeRamseyAndUniversality

/-- **Size-Ramsey numbers of graphs of bounded degree.** For `Δ ≥ 2` and `r ≥ 2`, the `r`-color
size-Ramsey number of a graph `H` on `Fin n` with maximum degree at most `Δ` is at most
`C₁ Δ r * n ^ (2 - 2 * (Δ - 1) / (Δ ^ 2 + Δ - 4)) * log n ^ 3`: some graph `G` with at most this
many edges has the property that every coloring of its edges with `r` colors has a color class
that contains a copy of `H`. -/
theorem exists_ncard_edgeSet_le_forall_edgeLabeling_exists_isContained' {Δ r n : ℕ} (hΔ : 2 ≤ Δ)
    (hr : 2 ≤ r) (H : SimpleGraph (Fin n)) [DecidableRel H.Adj] (hH : H.maxDegree ≤ Δ) :
    ∃ (N : ℕ) (G : SimpleGraph (Fin N)), G.edgeSet.ncard ≤
        C₁ Δ r * (n : ℝ) ^ (2 - 2 * (Δ - 1) / (Δ ^ 2 + Δ - 4) : ℝ) * log n ^ 3 ∧
      ∀ χ : G.EdgeLabeling (Fin r), ∃ i, H ⊑ χ.labelGraph i :=
  exists_ncard_edgeSet_le_forall_edgeLabeling_exists_isContained hΔ hr H hH

/-- **Conjecture 2.9.** Let `Δ ≥ 2`, `r ≥ 2` and `n ≥ n₀ Δ r`, let `N = ⌈C₂ Δ r * n⌉₊` and let
`p ≥ C₂ Δ r * N ^ (-2 / (Δ + 2))`. Then, with probability at least `1 - exp (-c Δ r * p * n ^ 2)`,
every coloring of the edges of the binomial random graph `G(Fin N, p)` with `r` colors has a color
class that contains a copy of every graph on `Fin n` with maximum degree at most `Δ`. -/
theorem one_sub_exp_le_binomialRandom_real_forall_edgeLabeling_exists_forall_isContained'
    {Δ r n : ℕ} (hΔ : 2 ≤ Δ) (hr : 2 ≤ r) (hn : n₀ Δ r ≤ n) {p : I}
    (hp : C₂ Δ r * (⌈C₂ Δ r * n⌉₊ : ℝ) ^ (-2 / (Δ + 2) : ℝ) ≤ p) :
    1 - exp (-c Δ r * p * n ^ 2) ≤ (G(Fin ⌈C₂ Δ r * n⌉₊, p)).real
      {G | ∀ χ : G.EdgeLabeling (Fin r), ∃ i, ∀ (H : SimpleGraph (Fin n)) [DecidableRel H.Adj],
        H.maxDegree ≤ Δ → H ⊑ χ.labelGraph i} :=
  one_sub_exp_le_binomialRandom_real_forall_edgeLabeling_exists_forall_isContained hΔ hr hn hp

end BoundedDegreeSizeRamseyAndUniversality
