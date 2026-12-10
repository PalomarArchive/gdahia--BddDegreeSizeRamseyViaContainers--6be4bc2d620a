/-
Copyright (c) 2026 Gabriel Dahia. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Gabriel Dahia
-/
module

public import Mathlib.Combinatorics.SimpleGraph.Coloring.EdgeLabeling
public import Mathlib.Combinatorics.SimpleGraph.Copy
public import Mathlib.Combinatorics.SimpleGraph.Regularity.Bound
public import Mathlib.Computability.Ackermann
public import Mathlib.Probability.Combinatorics.BinomialRandomGraph.Defs
public import Mathlib.Tactic.TypeStar

/-!
# Size-Ramsey numbers and partition universality for graphs of bounded degree

The `t`-color size-Ramsey number of a graph `H` is the least number of edges of a graph `G` such
that every coloring of the edges of `G` with `t` colors has a color class that contains a copy of
`H`. This file states the main results of "Size-Ramsey for bounded-degree graphs via containers":

* the upper bound `C₁ Δ t * n ^ (2 - 2 * (Δ - 1) / (Δ ^ 2 + Δ - 4)) * log n ^ 3` for the `t`-color
  size-Ramsey numbers of the graphs on `n` vertices with maximum degree at most `Δ ≥ 3`;
* Conlon's conjecture: if `N ≥ C₂ Δ t * n` and `p ≥ C₂ Δ t * N ^ (-2 / (Δ + 2))`, then the binomial
  random graph `G(N, p)` is, with probability at least `1 - exp (-c Δ t * p * n ^ 2)`, partition
  universal for the graphs on `n` vertices with maximum degree at most `Δ`;
* the same for the graphs with maximum 2-density at most `θ` if `p ≥ C₂ Δ t * N ^ (-1 / θ) *
  log N ^ 3`.

A coloring of the edges of `G` with `t` colors is a `SimpleGraph.EdgeLabeling G (Fin t)`, its color
classes are the graphs `χ.labelGraph i`, a copy of `H` in `G` is `H ⊑ G`, and `G(V, p)` is the law
`SimpleGraph.binomialRandom V p` of the binomial random graph on `V` with edge probability `p`.
The constants `C₁`, `C₂` and `c`, and the constants they are built from, are defined verbatim and
in the same order as in `BddDegreeSizeRamseyViaContainers.Basic`.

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

/-- The upper bound `(t + 1) ^ ((t + 1) * k)` on the `t`-color Ramsey number of the `k`-clique. -/
def ramseyBound (t k : ℕ) : ℕ := (t + 1) ^ ((t + 1) * k)

namespace AvoidingEmbedding

/-- The proportion `β = (δ / 8) ^ (Δ + 1)` of the vertices of a part kept at each step of the
embedding. -/
noncomputable def beta (δ : ℝ) (Δ : ℕ) : ℝ := (δ / 8) ^ (Δ + 1)

/-- The regularity parameter `ε = β ^ 2 / (16 * Δ)` of the embedding. -/
noncomputable def epsilon (δ : ℝ) (Δ : ℕ) : ℝ := beta δ Δ ^ 2 / (16 * Δ)

end AvoidingEmbedding

namespace Supersaturation

/-- The density `δ = min α 1 / 16` of the pairs of parts in the reduced graph. -/
noncomputable def delta (α : ℝ) : ℝ := min α 1 / 16

/-- The regularity parameter `ε`, given by the embedding lemma for `Δ` and `δ`. -/
noncomputable def epsilon (Δ : ℕ) (α : ℝ) : ℝ := AvoidingEmbedding.epsilon (delta α) Δ

/-- The bound `M` of the regularity lemma on the number of parts, for the parameter `ε` and at
least `⌈1 / ε⌉₊` parts. -/
noncomputable def M (Δ : ℕ) (α : ℝ) : ℕ :=
  SzemerediRegularity.bound (epsilon Δ α) ⌈1 / epsilon Δ α⌉₊

/-- The constant `C = 2 * M / ε` of the supersaturation lemma. -/
noncomputable def C (Δ : ℕ) (α : ℝ) : ℝ := 2 * M Δ α / epsilon Δ α

/-- The constant `2 * max 1 (C Δ α)` of the supersaturation lemma for covers of small weight. -/
noncomputable def CWeight (Δ : ℕ) (α : ℝ) : ℝ := 2 * max 1 (C Δ α)

end Supersaturation

namespace Containers

/-- The constant `C = 2 ^ 17 * CWeight Δ α ^ 3` of the container theorem for graphs of maximum
degree at most `Δ`. -/
noncomputable def C (Δ : ℕ) (α : ℝ) : ℝ := 2 ^ 17 * Supersaturation.CWeight Δ α ^ 3

end Containers

namespace CliqueContainers

/-- The constant `C = 4 * (d.choose 2) ^ 2 * d ^ d * ack (2 * d + 12) (d + ⌈4 / α⌉₊)` of the
container theorem for graphs without a `d`-clique: the fingerprints have at most
`C * N ^ (2 - 2 / (d + 1))` edges. -/
noncomputable def C (d : ℕ) (α : ℝ) : ℝ :=
  4 * d.choose 2 ^ 2 * d ^ d * ack (2 * d + 12) (d + ⌈4 / α⌉₊)

end CliqueContainers

namespace SizeRamsey

/-- The bound `(Δ ^ 2 + Δ - 4) / (2 * (Δ - 1))` on the maximum 2-density of the part of a graph of
maximum degree at most `Δ` outside its small regular components. -/
noncomputable def θ (Δ : ℕ) : ℝ := (Δ ^ 2 + Δ - 4) / (2 * (Δ - 1))

/-- The size of the cliques of the random clique graph. -/
def k (Δ t : ℕ) : ℕ := ramseyBound t (Δ + 2) + 1

/-- The fraction of the edges whose removal makes the containers free of `(Δ + 1)`-cliques. -/
noncomputable def α (Δ t : ℕ) : ℝ := 1 / (64 * t * k Δ t ^ 2)

/-- The constant `C'` in the probability `C' * N ^ (2 - 1 / θ Δ) * log N ^ 3 / N ^ 2` of keeping
each clique. -/
noncomputable def C' (Δ t : ℕ) : ℝ :=
  64 * k Δ t ^ 2 * (t * Containers.C Δ (α Δ t) + 2)

/-- The number of vertices of the random clique graph is `k Δ t * (k Δ t - 1) * K Δ t * n + 1`. -/
noncomputable def K (Δ t : ℕ) : ℕ :=
  ⌈Containers.C Δ (α Δ t)⌉₊ + ⌈((6 * θ Δ) ^ 3 * C' Δ t) ^ (2 * θ Δ)⌉₊ +
    2 ^ 2 ^ (2 ^ 10 * k Δ t ^ 3) + 2 * t + 3

end SizeRamsey

open SizeRamsey in
/-- The constant of the bound on the `t`-color size-Ramsey numbers of graphs with maximum degree
at most `Δ`. -/
noncomputable def C₁ (Δ t : ℕ) : ℝ :=
  3 * k Δ t ^ 2 * C' Δ t * (k Δ t ^ 2 * K Δ t + 1) ^ 2 *
    (2 * log (k Δ t ^ 2 * K Δ t + 1) + 1) ^ 3

namespace Universality

/-- The density gap `δ = 1 / ((ramseyBound t (Δ + 1)).choose 2 + 1)`. -/
noncomputable def δ (Δ t : ℕ) : ℝ := 1 / ((ramseyBound t (Δ + 1)).choose 2 + 1)

/-- The distance `α = δ / (2 * t)` of the containers from having no `(Δ + 1)`-clique. -/
noncomputable def α (Δ t : ℕ) : ℝ := δ Δ t / (2 * t)

/-- The bound `θ = (Δ + 2) / 2 - 1 / Δ` on the 2-density of a graph of maximum degree at most `Δ`
without components that are cliques on `Δ + 1` vertices. -/
noncomputable def θ (Δ : ℕ) : ℝ := (Δ + 2) / 2 - 1 / Δ

/-- The gap `γ = 1 / θ - 2 / (Δ + 2)` between the exponents of the two container theorems. -/
noncomputable def γ (Δ : ℕ) : ℝ := 1 / θ Δ - 2 / (Δ + 2)

/-- The constant `K` of the bound on the logarithm of the number of certificates. -/
noncomputable def K (Δ t : ℕ) : ℝ :=
  t * (2 + 3 * Δ + Containers.C Δ (α Δ t) +
    CliqueContainers.C (Δ + 1) (α Δ t) * log (8 * t / δ Δ t))

/-- The constant `C` of the proof of Theorem 1.2. -/
noncomputable def C (Δ t : ℕ) : ℝ :=
  max (max (Containers.C Δ (α Δ t)) (ramseyBound t (Δ + 1)))
    (max (((6 / γ Δ) ^ 3 / 1) ^ (2 / γ Δ)) (64 * K Δ t / δ Δ t))

/-- The constant `c` of the proof of Theorem 1.2. -/
noncomputable def c (Δ t : ℕ) : ℝ := δ Δ t / 64

end Universality

namespace TwoDensity

/-- The distance of the containers in the proof of Theorem 1.3 from having no `(Δ + 1)`-clique,
as a fraction of the pairs of vertices. -/
noncomputable def α (Δ t : ℕ) : ℝ := 1 / (2 * t * (ramseyBound t (Δ + 1)).choose 2)

/-- The constant `C` of the proof of Theorem 1.3. -/
noncomputable def C (Δ t : ℕ) : ℝ :=
  ramseyBound t (Δ + 1) + Containers.C Δ (α Δ t) +
    16 * (ramseyBound t (Δ + 1)).choose 2 * t * (3 * Δ + Containers.C Δ (α Δ t))

/-- The constant `c` of the proof of Theorem 1.3. -/
noncomputable def c (Δ t : ℕ) : ℝ := 1 / (16 * ((ramseyBound t (Δ + 1)).choose 2 + 1))

end TwoDensity

/-- The constant `C` of Theorems 1.2 and 1.3 for maximum degree `Δ` and `t` colors. -/
noncomputable def C₂ (Δ t : ℕ) : ℝ :=
  max (Universality.C Δ t) (TwoDensity.C Δ t)

/-- The constant `c` in the failure probability `exp (-c Δ t * p * n ^ 2)` of Theorems 1.2
and 1.3. -/
noncomputable def c (Δ t : ℕ) : ℝ :=
  min (Universality.c Δ t) (TwoDensity.c Δ t)

/-- **Size-Ramsey numbers of graphs of bounded degree** (Theorem 1.1). For `Δ ≥ 3` and `t ≥ 2`,
the `t`-color size-Ramsey number of a graph `H` on `Fin n` with maximum degree at most `Δ` is at
most `C₁ Δ t * n ^ (2 - 2 * (Δ - 1) / (Δ ^ 2 + Δ - 4)) * log n ^ 3`: some graph `G` with at most
this many edges has the property that every coloring of its edges with `t` colors has a color class
that contains a copy of `H`. -/
theorem multicolour_sizeRamsey_bdd_deg_le' {Δ t n : ℕ} (hΔ : 3 ≤ Δ) (ht : 2 ≤ t)
    (H : SimpleGraph (Fin n)) [DecidableRel H.Adj] (hH : H.maxDegree ≤ Δ) :
    ∃ (N : ℕ) (G : SimpleGraph (Fin N)), G.edgeSet.ncard ≤
        C₁ Δ t * n ^ (2 - 2 * (Δ - 1) / (Δ ^ 2 + Δ - 4) : ℝ) * log n ^ 3 ∧
      ∀ χ : G.EdgeLabeling (Fin t), ∃ i, H ⊑ χ.labelGraph i := by
  sorry

/-- **Conlon's conjecture** (Theorem 1.2). Let `Δ ≥ 2`, `t ≥ 2` and `n : ℕ`. If
`N ≥ ⌈C₂ Δ t * n⌉₊` and `p ≥ C₂ Δ t * N ^ (-2 / (Δ + 2))`, then, with probability at least
`1 - exp (-c Δ t * p * n ^ 2)`, every coloring of the edges of the binomial random graph
`G(Fin N, p)` with `t` colors has a color class that contains a copy of every graph on `Fin n` with
maximum degree at most `Δ`. -/
theorem bin_random_graph_bdd_deg_partition_univ_thr_le' {Δ t n N : ℕ} (hΔ : 2 ≤ Δ) (ht : 2 ≤ t)
    (hN : ⌈C₂ Δ t * n⌉₊ ≤ N) {p : I} (hp : C₂ Δ t * N ^ (-2 / (Δ + 2) : ℝ) ≤ p) :
    1 - exp (-c Δ t * p * n ^ 2) ≤ (G(Fin N, p)).real {G | ∀ χ : G.EdgeLabeling (Fin t),
      ∃ i, ∀ (H : SimpleGraph (Fin n)) [DecidableRel H.Adj],
        H.maxDegree ≤ Δ → H ⊑ χ.labelGraph i} := by
  sorry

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
        H.maxDegree ≤ Δ ∧ H.m₂Density (by simpa) ≤ θ → H ⊑ χ.labelGraph i} := by
  sorry

end BddDegreeSizeRamseyViaContainers
