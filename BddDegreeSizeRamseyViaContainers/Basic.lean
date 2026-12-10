/-
Copyright (c) 2026 Gabriel Dahia. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Gabriel Dahia
-/
module

public import Mathlib.Combinatorics.SimpleGraph.Regularity.Bound
public import Mathlib.Computability.Ackermann
import Mathlib.Tactic.Lemma

/-!
# The explicit constants

The constants `C₁`, `C₂` and `c` of Theorems 1.1, 1.2 and 1.3 of the paper, and the constants of
the proofs from which they are built. `Challenge.lean` repeats these definitions verbatim and in
the same order, so that the elaborated terms, including their auxiliary proofs of `Nat.AtLeastTwo`
for numerals, are the same in both modules.

## Main definitions

* `BddDegreeSizeRamseyViaContainers.C₁ Δ t`: the constant of the bound on the `t`-color
  size-Ramsey numbers of graphs with maximum degree at most `Δ`.
* `BddDegreeSizeRamseyViaContainers.C₂ Δ t`: the constant `C` of Theorems 1.2 and 1.3.
* `BddDegreeSizeRamseyViaContainers.c Δ t`: the constant `c` in the failure probability
  `exp (-c Δ t * p * n ^ 2)` of Theorems 1.2 and 1.3.
* `BddDegreeSizeRamseyViaContainers.ramseyBound t k`: the upper bound `(t + 1) ^ ((t + 1) * k)` on
  the `t`-color Ramsey number of the `k`-clique.
* `BddDegreeSizeRamseyViaContainers.Containers.C Δ α`: the constant of the container theorem for
  graphs of bounded degree.
* `BddDegreeSizeRamseyViaContainers.CliqueContainers.C d α`: the constant `C` of the container
  theorem for graphs without a `d`-clique.
-/

@[expose] public section

open Real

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

/-- The density gap `δ = 1 / ((ramseyBound t (Δ + 1)).choose 2 + 1)`. A union of `t` graphs that
are close to having no `(Δ + 1)`-clique misses about a `δ` fraction of the pairs of vertices. -/
noncomputable def δ (Δ t : ℕ) : ℝ := 1 / ((ramseyBound t (Δ + 1)).choose 2 + 1)

/-- The distance `α = δ / (2 * t)` of the containers from having no `(Δ + 1)`-clique. -/
noncomputable def α (Δ t : ℕ) : ℝ := δ Δ t / (2 * t)

/-- The bound `θ = (Δ + 2) / 2 - 1 / Δ` on the 2-density of a graph of maximum degree at most `Δ`
without components that are cliques on `Δ + 1` vertices. -/
noncomputable def θ (Δ : ℕ) : ℝ := (Δ + 2) / 2 - 1 / Δ

/-- The gap `γ = 1 / θ - 2 / (Δ + 2)` between the exponents of the two container theorems. -/
noncomputable def γ (Δ : ℕ) : ℝ := 1 / θ Δ - 2 / (Δ + 2)

/-- The constant `K`. The logarithm of the number of certificates is at most
`K * N ^ (2 - 2 / (Δ + 2)) + δ / 8 * p * N.choose 2`. -/
noncomputable def K (Δ t : ℕ) : ℝ :=
  t * (2 + 3 * Δ + Containers.C Δ (α Δ t) +
    CliqueContainers.C (Δ + 1) (α Δ t) * log (8 * t / δ Δ t))

/-- The constant `C` of the proof of Theorem 1.2. -/
noncomputable def C (Δ t : ℕ) : ℝ :=
  max (max (Containers.C Δ (α Δ t)) (ramseyBound t (Δ + 1)))
    (max (((6 / γ Δ) ^ 3 / 1) ^ (2 / γ Δ)) (64 * K Δ t / δ Δ t))

/-- The constant `c` in the failure probability `exp (-c * p * n ^ 2)` of the proof of
Theorem 1.2. -/
noncomputable def c (Δ t : ℕ) : ℝ := δ Δ t / 64

end Universality

namespace TwoDensity

/-- The containers in the proof of Theorem 1.3 become free of `(Δ + 1)`-cliques after removing at
most `α Δ t * N.choose 2` edges. -/
noncomputable def α (Δ t : ℕ) : ℝ := 1 / (2 * t * (ramseyBound t (Δ + 1)).choose 2)

/-- The constant `C` of the proof of Theorem 1.3. -/
noncomputable def C (Δ t : ℕ) : ℝ :=
  ramseyBound t (Δ + 1) + Containers.C Δ (α Δ t) +
    16 * (ramseyBound t (Δ + 1)).choose 2 * t * (3 * Δ + Containers.C Δ (α Δ t))

/-- The constant `c` in the failure probability `exp (-c * p * n ^ 2)` of the proof of
Theorem 1.3. -/
noncomputable def c (Δ t : ℕ) : ℝ := 1 / (16 * ((ramseyBound t (Δ + 1)).choose 2 + 1))

end TwoDensity

/-- The constant `C` of Theorems 1.2 and 1.3 for maximum degree `Δ` and `t` colors. -/
noncomputable def C₂ (Δ t : ℕ) : ℝ :=
  max (Universality.C Δ t) (TwoDensity.C Δ t)

/-- The constant `c` in the failure probability `exp (-c Δ t * p * n ^ 2)` of Theorems 1.2
and 1.3. -/
noncomputable def c (Δ t : ℕ) : ℝ :=
  min (Universality.c Δ t) (TwoDensity.c Δ t)

/-- `0 < Universality.c Δ t`. -/
lemma Universality.c_pos (Δ t : ℕ) : 0 < Universality.c Δ t := by
  unfold Universality.c Universality.δ
  positivity

/-- `0 < TwoDensity.c Δ t`. -/
lemma TwoDensity.c_pos (Δ t : ℕ) : 0 < TwoDensity.c Δ t := by
  unfold TwoDensity.c
  positivity

end BddDegreeSizeRamseyViaContainers
