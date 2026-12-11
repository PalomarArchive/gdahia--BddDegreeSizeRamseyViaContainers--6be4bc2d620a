/-
Copyright (c) 2026 Gabriel Dahia. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Gabriel Dahia
-/
module

public import Mathlib.Combinatorics.SimpleGraph.Regularity.Bound
public import Mathlib.Computability.Ackermann
import BddDegreeSizeRamseyViaContainers.Computability.Ackermann
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Data.Nat.Choose.Bounds
import Mathlib.Tactic.Lemma

/-!
# The explicit constants

The constant `C Δ t = ack (2 * Δ + 128) (Δ + t)` of Theorems 1.1, 1.2 and 1.3 of the paper, the
constants of the proofs, and the bounds of the latter by `C Δ t`. Each constant of a proof is
built from `Δ`, `t`, the bound of the regularity lemma and the Ackermann function by sums,
products, powers, logarithms and ceilings, and
`BddDegreeSizeRamseyViaContainers.Computability.Ackermann` bounds such expressions by a single
value of `ack`.

## Main definitions

* `BddDegreeSizeRamseyViaContainers.C Δ t`: the constant of Theorems 1.1, 1.2 and 1.3.
* `BddDegreeSizeRamseyViaContainers.c Δ = 1 / ack 64 Δ`: the constant of the lower bound for
  the threshold of partition universality, proved in
  `BddDegreeSizeRamseyViaContainers.RandomRamsey.ZeroStatement`.
* `BddDegreeSizeRamseyViaContainers.C₁ Δ t`: the constant of the proof of Theorem 1.1.
* `BddDegreeSizeRamseyViaContainers.Universality.C Δ t`,
  `BddDegreeSizeRamseyViaContainers.TwoDensity.C Δ t`: the constants `C` of the proofs of
  Theorems 1.2 and 1.3, and `Universality.c Δ t`, `TwoDensity.c Δ t` the constants `c` in their
  failure probabilities.
* `BddDegreeSizeRamseyViaContainers.ramseyBound t k`: the upper bound `(t + 1) ^ ((t + 1) * k)` on
  the `t`-color Ramsey number of the `k`-clique.
* `BddDegreeSizeRamseyViaContainers.Containers.C Δ α`: the constant of the container theorem for
  graphs of bounded degree.
* `BddDegreeSizeRamseyViaContainers.CliqueContainers.C d α`: the constant `C` of the container
  theorem for graphs without a `d`-clique.

## Main statements

* `BddDegreeSizeRamseyViaContainers.C₁_le_C`: `C₁ Δ t ≤ C Δ t` for `Δ ≥ 3` and `t ≥ 1`.
* `BddDegreeSizeRamseyViaContainers.Universality.C_le_C`,
  `BddDegreeSizeRamseyViaContainers.TwoDensity.C_le_C`: the constants `C` of the proofs of
  Theorems 1.2 and 1.3 are at most `C Δ t` for `Δ ≥ 2` and `t ≥ 1`.
* `BddDegreeSizeRamseyViaContainers.Universality.one_div_C_le_c`,
  `BddDegreeSizeRamseyViaContainers.TwoDensity.one_div_C_le_c`: the constants `c` of the proofs of
  Theorems 1.2 and 1.3 are at least `1 / C Δ t`.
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
/-- The constant of the proof of Theorem 1.1: the random clique graph has at most
`C₁ Δ t * n ^ (2 - 2 * (Δ - 1) / (Δ ^ 2 + Δ - 4)) * log n ^ 3` edges. -/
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

/-- The constant `C Δ t = ack (2 * Δ + 128) (Δ + t)` of Theorems 1.1, 1.2 and 1.3 for maximum
degree `Δ` and `t` colors. -/
def C (Δ t : ℕ) : ℕ := ack (2 * Δ + 128) (Δ + t)

/-- The constant `c Δ = 1 / ack 64 Δ` of the lower bound for the threshold of partition
universality for maximum degree `Δ`. -/
noncomputable def c (Δ : ℕ) : ℝ := 1 / ack 64 Δ

end BddDegreeSizeRamseyViaContainers

end

public section

namespace BddDegreeSizeRamseyViaContainers

open Real SzemerediRegularity

/-! ### The bound of the regularity lemma -/

/-- `1 / ε = 16 * Δ * (128 * a) ^ (2 * Δ + 2)` for the parameter `ε` of `α = 1 / a`. -/
private lemma Supersaturation.one_div_epsilon {Δ a : ℕ} (ha : 1 ≤ a) :
    1 / epsilon Δ (1 / a) = (16 * Δ * (128 * a) ^ (2 * Δ + 2) : ℕ) := by
  rw [epsilon, AvoidingEmbedding.epsilon, AvoidingEmbedding.beta, delta,
    min_eq_left ((div_le_one (by positivity)).2 (mod_cast ha)),
    (by ring : 1 / (a : ℝ) / 16 / 8 = (128 * (a : ℝ))⁻¹), ← pow_mul, inv_pow, one_div_div,
    div_inv_eq_mul]
  push_cast
  ring

/-- `stepBound x ≤ ack 9 x`. -/
private lemma stepBound_le_ack (x : ℕ) : stepBound x ≤ ack 9 x := by
  have h : (2 : ℝ) ^ x ≤ ack 3 x := mod_cast two_pow_le_ack_three x
  have h₄ : (stepBound x : ℝ) = x * (2 ^ x * 2 ^ x) := by
    rw [coe_stepBound, ← mul_pow]
    norm_num
  exact_mod_cast h₄ ▸ mul_le_ack (Nat.cast_nonneg x) (le_ack_zero (by linarith))
    (mul_le_ack (by positivity) h h)

/-- `S * 16 ^ S ≤ stepBound (stepBound S)`. -/
private lemma mul_sixteen_pow_le (S : ℕ) : S * 16 ^ S ≤ stepBound (stepBound S) := by
  rcases S.eq_zero_or_pos with rfl | hS
  · simp
  have : 4 ≤ 4 ^ S := by simpa using Nat.pow_le_pow_right (by norm_num : 0 < 4) hS
  calc S * 16 ^ S = S * 4 ^ (2 * S) := by rw [pow_mul]; norm_num
    _ ≤ S * 4 ^ S * 4 ^ (S * 4 ^ S) :=
      Nat.mul_le_mul (Nat.le_mul_of_pos_right _ (by positivity))
        (Nat.pow_le_pow_right (by norm_num) (by nlinarith))

/-- `1 ≤ log 4`. -/
private lemma one_le_log_four : 1 ≤ log 4 := by
  rw [le_log_iff_exp_le (by norm_num)]
  linarith [exp_one_lt_three]

/-- `⌊log (100 / ε ^ 5) / log 4⌋₊ ≤ 100 * E ^ 5` for `ε = 1 / E`. -/
private lemma floor_log_div_log_four_le {ε : ℝ} {E : ℕ} (hE : 1 ≤ E) (hε : 1 / ε ^ 5 = E ^ 5) :
    ⌊log (100 / ε ^ 5) / log 4⌋₊ ≤ 100 * E ^ 5 := by
  apply Nat.floor_le_of_le
  rw [div_eq_mul_one_div 100, hε]
  have : (1 : ℝ) ≤ 100 * E ^ 5 := by
    have : (1 : ℝ) ≤ E := mod_cast hE
    nlinarith [one_le_pow₀ (n := 5) this]
  grw [div_le_self (log_nonneg this) one_le_log_four, log_le_self (by positivity)]
  push_cast
  rfl

/-- The bound of the regularity lemma for the parameter `ε = 1 / E` and at least `E` parts is at
most `ack 10 (128 * E ^ 5)`. -/
private lemma bound_le_ack {ε : ℝ} {E : ℕ} (hE : 1 ≤ E) (hε : 1 / ε = E) :
    bound ε E ≤ ack 10 (128 * E ^ 5) := by
  have hε' : 1 / ε ^ 5 = E ^ 5 := by rw [← one_div_pow, hε]
  have hk : ⌊4 / ε ^ 5⌋₊ = 4 * E ^ 5 := by
    rw [div_eq_mul_one_div, hε']
    exact_mod_cast Nat.floor_natCast _
  have hI : initialBound ε E ≤ 8 + E + 100 * E ^ 5 := by
    have := floor_log_div_log_four_le hE hε'
    unfold initialBound
    omega
  calc bound ε E ≤ stepBound^[2 + ⌊4 / ε ^ 5⌋₊] (initialBound ε E) := by
        rw [Function.iterate_add_apply]
        exact mul_sixteen_pow_le _
    _ ≤ ack 10 (initialBound ε E + (2 + ⌊4 / ε ^ 5⌋₊)) := iterate_le_ack stepBound_le_ack _ _
    _ ≤ ack 10 (128 * E ^ 5) := by
        apply ack_mono_right 10
        nlinarith [Nat.one_le_pow 5 E hE, Nat.le_self_pow (by norm_num : 5 ≠ 0) E]

/-! ### The constants of the container theorems -/

/-- `Containers.C Δ (1 / a) = 2 ^ 17 * (4 * M * E) ^ 3`, where `E = 1 / ε`. -/
private lemma Containers.C_eq {Δ a : ℕ} (hΔ : 1 ≤ Δ) (ha : 1 ≤ a) :
    Containers.C Δ (1 / a) = 2 ^ 17 * (4 * Supersaturation.M Δ (1 / a) *
      (16 * Δ * (128 * a) ^ (2 * Δ + 2) : ℕ)) ^ 3 := by
  have hM : (1 : ℝ) ≤ Supersaturation.M Δ (1 / a) := mod_cast bound_pos _ _
  have hE : (1 : ℝ) ≤ (16 * Δ * (128 * a) ^ (2 * Δ + 2) : ℕ) := by
    norm_cast
    exact Nat.one_le_iff_ne_zero.2 (by simp; omega)
  rw [Containers.C, Supersaturation.CWeight, Supersaturation.C,
    div_eq_mul_one_div _ (Supersaturation.epsilon _ _), Supersaturation.one_div_epsilon ha,
    max_eq_right (by nlinarith)]
  ring

/-- If `1 ≤ Δ ≤ n` and `1 ≤ a ≤ ack j n` with `j ≥ 4`, then
`Containers.C Δ (1 / a) ≤ ack (j + 40) n`. -/
private lemma Containers.C_le_ack {Δ a j n : ℕ} (hΔ : 1 ≤ Δ) (hΔn : Δ ≤ n) (ha : 1 ≤ a)
    (hj : 4 ≤ j) (haj : a ≤ ack j n) : Containers.C Δ (1 / a) ≤ ack (j + 40) n := by
  have hn : 1 ≤ n := hΔ.trans hΔn
  have hΔ' : (Δ : ℝ) ≤ ack 0 n := le_ack_zero (mod_cast hΔn.trans n.le_succ)
  have h2Δ : ((2 * Δ + 2 : ℕ) : ℝ) ≤ ack 10 n := by
    push_cast
    exact le_ack_of_le (add_le_ack (mul_le_ack (by norm_num) (le_ack_four hn (by norm_num)) hΔ')
      (le_ack_four hn (by norm_num))) (by omega)
  have hE : ((16 * Δ * (128 * a) ^ (2 * Δ + 2) : ℕ) : ℝ) ≤ ack (j + 14) n := by
    push_cast
    exact le_ack_of_le (mul_le_ack (by positivity)
      (mul_le_ack (by norm_num) (le_ack_four hn (by norm_num)) hΔ')
      (pow_le_ack (by positivity)
        (mul_le_ack (by norm_num) (le_ack_four hn (by norm_num)) (mod_cast haj)) h2Δ)) (by omega)
  set E := 16 * Δ * (128 * a) ^ (2 * Δ + 2)
  have hW : ((128 * E ^ 5 : ℕ) : ℝ) ≤ ack (j + 22) n := by
    push_cast
    exact le_ack_of_le (mul_le_ack (by norm_num) (le_ack_four hn (by norm_num))
      (pow_le_ack (by positivity) hE (k := 5) (le_ack_four hn (by norm_num)))) (by omega)
  have hM : (Supersaturation.M Δ (1 / a) : ℝ) ≤ ack (j + 24) n := by
    have hε := Supersaturation.one_div_epsilon (Δ := Δ) ha
    have hM₀ : Supersaturation.M Δ (1 / a) ≤ ack 10 (128 * E ^ 5) := by
      rw [Supersaturation.M, hε, Nat.ceil_natCast]
      exact bound_le_ack (Nat.one_le_iff_ne_zero.2 (by simp; omega)) hε
    exact_mod_cast hM₀.trans ((ack_le_ack_max_add_two (mod_cast hW)).trans
      (ack_mono_left n (by omega)))
  rw [Containers.C_eq hΔ ha]
  exact le_ack_of_le (mul_le_ack (by norm_num)
    (pow_le_ack (by norm_num) (le_ack_four hn (by norm_num)) (k := 17)
      (le_ack_four hn (by norm_num)))
    (pow_le_ack (by positivity) (mul_le_ack (by positivity)
      (mul_le_ack (by norm_num) (le_ack_four hn (by norm_num)) hM) hE) (k := 3)
      (le_ack_four hn (by norm_num)))) (by omega)

variable {Δ t : ℕ}

/-- If `Δ ≥ 2` and `b ≤ ack j (Δ + t)` with `j ≥ 4`, then
`CliqueContainers.C (Δ + 1) (1 / b) ≤ ack (2 * Δ + j + 20) (Δ + t)`. -/
private lemma CliqueContainers.C_le_ack {b j : ℕ} (hΔ : 2 ≤ Δ) (hj : 4 ≤ j)
    (hb : (b : ℝ) ≤ ack j (Δ + t)) :
    CliqueContainers.C (Δ + 1) (1 / b) ≤ ack (2 * Δ + j + 20) (Δ + t) := by
  have hn : 1 ≤ Δ + t := by omega
  have hd : ((Δ + 1 : ℕ) : ℝ) ≤ ack 0 (Δ + t) := le_ack_zero (by push_cast; linarith)
  have harg : ((Δ + 1 + 4 * b : ℕ) : ℝ) ≤ ack (j + 6) (Δ + t) := by
    push_cast
    exact le_ack_of_le (add_le_ack (by push_cast at hd; exact hd)
      (mul_le_ack (by norm_num) (le_ack_four hn (by norm_num)) hb)) (by omega)
  have hack : (ack (2 * (Δ + 1) + 12) (Δ + 1 + 4 * b) : ℝ) ≤ ack (2 * Δ + j + 16) (Δ + t) :=
    mod_cast (ack_le_ack_max_add_two (mod_cast harg)).trans (ack_mono_left _ (by omega))
  have hc : (((Δ + 1).choose 2 : ℕ) : ℝ) ≤ ack 3 (Δ + t) := by
    grw [(by exact_mod_cast (Nat.choose_le_pow _ 2).trans (by rw [sq]) :
      ((Δ + 1).choose 2 : ℝ) ≤ (Δ + 1 : ℕ) * (Δ + 1 : ℕ))]
    exact le_ack_of_le (mul_le_ack (by positivity) hd hd) (by omega)
  rw [CliqueContainers.C, div_div_eq_mul_div, div_one,
    (by exact_mod_cast Nat.ceil_natCast (4 * b) : ⌈4 * (b : ℝ)⌉₊ = 4 * b)]
  exact le_ack_of_le (mul_le_ack (by positivity) (mul_le_ack (by positivity)
    (mul_le_ack (by norm_num) (le_ack_four hn (by norm_num))
      (pow_le_ack (by positivity) hc (k := 2) (le_ack_four hn (by norm_num))))
    (pow_le_ack (by positivity) hd hd)) hack) (by omega)

/-! ### The Ramsey bound -/

/-- `Δ ≤ ack 0 (Δ + t)`. -/
private lemma le_ack_zero_left : (Δ : ℝ) ≤ ack 0 (Δ + t) :=
  le_ack_zero (by push_cast; linarith [(t.cast_nonneg : (0 : ℝ) ≤ t)])

/-- `t ≤ ack 0 (Δ + t)`. -/
private lemma le_ack_zero_right : (t : ℝ) ≤ ack 0 (Δ + t) :=
  le_ack_zero (by push_cast; linarith [(Δ.cast_nonneg : (0 : ℝ) ≤ Δ)])

/-- `Δ + 2 ≤ ack 1 (Δ + t)`. -/
private lemma add_two_le_ack_one : (Δ + 2 : ℝ) ≤ ack 1 (Δ + t) := by
  rw [ack_one]
  push_cast
  linarith [(t.cast_nonneg : (0 : ℝ) ≤ t)]

/-- `2 * t ≤ ack 7 (Δ + t)`. -/
private lemma two_mul_le_ack (hn : 1 ≤ Δ + t) : (2 * t : ℝ) ≤ ack 7 (Δ + t) :=
  le_ack_of_le (mul_le_ack (by norm_num) (le_ack_four hn (by norm_num)) le_ack_zero_right)
    (by omega)

/-- `ramseyBound t k ≤ ack 9 (Δ + t)` for `k ≤ Δ + 2`. -/
private lemma ramseyBound_le_ack {k : ℕ} (hk : k ≤ Δ + 2) :
    (ramseyBound t k : ℝ) ≤ ack 9 (Δ + t) := by
  have ht : (t + 1 : ℝ) ≤ ack 0 (Δ + t) :=
    le_ack_zero (by push_cast; linarith [(Δ.cast_nonneg : (0 : ℝ) ≤ Δ)])
  have : (((t + 1) * k : ℕ) : ℝ) ≤ ack 4 (Δ + t) := by
    push_cast
    exact le_ack_of_le (mul_le_ack (by positivity) ht
      (add_two_le_ack_one.trans' (mod_cast by omega))) (by omega)
  rw [ramseyBound]
  push_cast
  exact le_ack_of_le (pow_le_ack (by positivity) ht this) (by omega)

/-- `(ramseyBound t k).choose 2 ≤ ack 12 (Δ + t)` for `k ≤ Δ + 2`. -/
private lemma choose_two_le_ack {k : ℕ} (hk : k ≤ Δ + 2) :
    ((ramseyBound t k).choose 2 : ℝ) ≤ ack 12 (Δ + t) := by
  have := ramseyBound_le_ack (t := t) hk
  grw [(by exact_mod_cast (Nat.choose_le_pow _ 2).trans (by rw [sq]) :
    ((ramseyBound t k).choose 2 : ℝ) ≤ ramseyBound t k * ramseyBound t k)]
  exact le_ack_of_le (mul_le_ack (by positivity) this this) (by omega)

/-- `(ramseyBound t (Δ + 1)).choose 2 + 1 ≤ ack 15 (Δ + t)`. -/
private lemma choose_two_add_one_le_ack (hn : 1 ≤ Δ + t) :
    ((ramseyBound t (Δ + 1)).choose 2 + 1 : ℝ) ≤ ack 15 (Δ + t) :=
  le_ack_of_le (add_le_ack (choose_two_le_ack (by omega)) (le_ack_four hn (by norm_num)))
    (by omega)

/-- `1 ≤ (ramseyBound t (Δ + 1)).choose 2` for `t ≥ 1`. -/
private lemma one_le_choose_two_ramseyBound (ht : 1 ≤ t) :
    1 ≤ (ramseyBound t (Δ + 1)).choose 2 :=
  Nat.choose_pos ((by omega : 2 ≤ t + 1).trans (Nat.le_self_pow (by positivity) _))

/-! ### The constants of Theorems 1.2 and 1.3 -/

namespace Universality

/-- `α Δ t = 1 / (2 * t * ((ramseyBound t (Δ + 1)).choose 2 + 1))`. -/
private lemma α_eq : α Δ t = 1 / (2 * t * ((ramseyBound t (Δ + 1)).choose 2 + 1) : ℕ) := by
  rw [α, δ, div_div]
  push_cast
  ring

/-- `δ Δ t = 1 / ((ramseyBound t (Δ + 1)).choose 2 + 1)` with the cast outside. -/
private lemma δ_eq : δ Δ t = 1 / ((ramseyBound t (Δ + 1)).choose 2 + 1 : ℕ) := by
  rw [δ]
  push_cast
  rfl

/-- `1 / γ Δ = (Δ ^ 2 + 2 * Δ - 2) * (Δ + 2) / 4` for `Δ ≥ 1`. -/
private lemma one_div_γ (hΔ : 1 ≤ Δ) : 1 / γ Δ = (Δ ^ 2 + 2 * Δ - 2) * (Δ + 2) / 4 := by
  have hΔ' : (1 : ℝ) ≤ Δ := mod_cast hΔ
  have h₁ : (Δ ^ 2 + 2 * Δ - 2 : ℝ) ≠ 0 := by nlinarith
  have hθ : θ Δ = (Δ ^ 2 + 2 * Δ - 2) / (2 * Δ) := by
    rw [θ]
    field_simp
  rw [γ, hθ, one_div_div, div_sub_div _ _ h₁ (by positivity), one_div_div]
  congr 1
  ring

/-- `((6 / γ) ^ 3 / 1) ^ (2 / γ) ≤ ack 22 (Δ + t)` for `Δ ≥ 2`. -/
private lemma rpow_two_div_γ_le_ack (hΔ : 2 ≤ Δ) :
    ((6 / γ Δ) ^ 3 / 1) ^ (2 / γ Δ) ≤ ack 22 (Δ + t) := by
  have hn : 1 ≤ Δ + t := by omega
  have hγ := one_div_γ (by omega : 1 ≤ Δ)
  have hΔ' : (2 : ℝ) ≤ Δ := mod_cast hΔ
  have h₁ : 1 ≤ 6 / γ Δ := by
    rw [div_eq_mul_one_div, hγ]
    nlinarith
  have h₆ : 6 / γ Δ ≤ 2 * (Δ + 2) ^ 3 := by
    rw [div_eq_mul_one_div, hγ]
    nlinarith
  have h₂ : 2 / γ Δ ≤ (Δ + 2) ^ 3 := by
    rw [div_eq_mul_one_div, hγ]
    nlinarith
  have hΔ₃ : ((Δ : ℝ) + 2) ^ 3 ≤ ack 9 (Δ + t) :=
    le_ack_of_le (pow_le_ack (by positivity) add_two_le_ack_one (k := 3)
      (le_ack_four hn (by norm_num))) (by omega)
  rw [div_one]
  exact le_ack_of_le (rpow_le_ack (one_le_pow₀ h₁) (pow_le_ack (by linarith)
    (h₆.trans (mul_le_ack (by norm_num) (le_ack_four hn (by norm_num)) hΔ₃)) (k := 3)
    (le_ack_four hn (by norm_num))) (h₂.trans hΔ₃)) (by omega)

/-- `Universality.C Δ t ≤ ack (2 * Δ + 80) (Δ + t)`. -/
private lemma C_le_ack (hΔ : 2 ≤ Δ) (ht : 1 ≤ t) : C Δ t ≤ ack (2 * Δ + 80) (Δ + t) := by
  have hn : 1 ≤ Δ + t := by omega
  have hb : ((2 * t * ((ramseyBound t (Δ + 1)).choose 2 + 1) : ℕ) : ℝ) ≤ ack 18 (Δ + t) := by
    push_cast
    exact le_ack_of_le (mul_le_ack (by positivity) (two_mul_le_ack hn)
      (choose_two_add_one_le_ack hn)) (by omega)
  have hCont : Containers.C Δ (α Δ t) ≤ ack 58 (Δ + t) := by
    rw [α_eq]
    exact Containers.C_le_ack (by omega) (by omega)
      (one_le_mul_of_one_le_of_one_le (by omega) (by omega)) (by norm_num) (mod_cast hb)
  have hClique : CliqueContainers.C (Δ + 1) (α Δ t) ≤ ack (2 * Δ + 38) (Δ + t) := by
    rw [α_eq]
    exact CliqueContainers.C_le_ack hΔ (by norm_num) hb
  have hlog : log (8 * t / δ Δ t) ≤ ack 18 (Δ + t) := by
    rw [δ_eq, div_div_eq_mul_div, div_one]
    grw [log_le_self (by positivity)]
    push_cast
    exact le_ack_of_le (mul_le_ack (by positivity)
      (mul_le_ack (by norm_num) (le_ack_four hn (by norm_num)) le_ack_zero_right)
      (choose_two_add_one_le_ack hn)) (by omega)
  have hK : K Δ t ≤ ack (2 * Δ + 70) (Δ + t) := by
    rw [K]
    exact le_ack_of_le (mul_le_ack (by positivity) le_ack_zero_right
      (add_le_ack (add_le_ack (add_le_ack (le_ack_four hn (by norm_num))
        (mul_le_ack (by norm_num) (le_ack_four hn (by norm_num)) le_ack_zero_left)) hCont)
        (mul_le_ack (by unfold CliqueContainers.C; positivity) hClique hlog))) (by omega)
  rw [C]
  refine max_le (max_le (le_ack_of_le hCont (by omega))
    (le_ack_of_le (ramseyBound_le_ack (by omega)) (by omega)))
    (max_le (le_ack_of_le (rpow_two_div_γ_le_ack hΔ) (by omega)) ?_)
  rw [δ_eq, div_div_eq_mul_div, div_one]
  push_cast
  rw [mul_assoc, mul_comm (K Δ t)]
  exact le_ack_of_le (mul_le_ack (by norm_num) (le_ack_four hn (by norm_num))
    (mul_le_ack (by positivity) (choose_two_add_one_le_ack hn) hK)) (by omega)

/-- The constant of the proof of Theorem 1.2 is at most `C Δ t`: `Universality.C Δ t ≤ C Δ t`
for `Δ ≥ 2` and `t ≥ 1`. -/
lemma C_le_C (hΔ : 2 ≤ Δ) (ht : 1 ≤ t) : C Δ t ≤ BddDegreeSizeRamseyViaContainers.C Δ t :=
  le_ack_of_le (C_le_ack hΔ ht) (by omega)

/-- `1 / C Δ t ≤ Universality.c Δ t`. -/
lemma one_div_C_le_c (ht : 1 ≤ t) : 1 / BddDegreeSizeRamseyViaContainers.C Δ t ≤ c Δ t := by
  rw [c, δ, div_div, one_div_le_one_div (mod_cast ack_pos _ _) (by positivity)]
  exact le_ack_of_le (mul_le_ack (by positivity) (choose_two_add_one_le_ack (by omega))
    (le_ack_four (by omega) (by norm_num))) (by omega)

end Universality

namespace TwoDensity

/-- `TwoDensity.C Δ t ≤ ack 80 (Δ + t)`. -/
private lemma C_le_ack (hΔ : 2 ≤ Δ) (ht : 1 ≤ t) : C Δ t ≤ ack 80 (Δ + t) := by
  have hn : 1 ≤ Δ + t := by omega
  have hR := choose_two_le_ack (t := t) (by omega : Δ + 1 ≤ Δ + 2)
  have hCont : Containers.C Δ (α Δ t) ≤ ack 55 (Δ + t) := by
    rw [α, (by push_cast; rfl : (2 * t * (ramseyBound t (Δ + 1)).choose 2 : ℝ) =
      (2 * t * (ramseyBound t (Δ + 1)).choose 2 : ℕ))]
    refine Containers.C_le_ack (j := 15) (by omega) (by omega)
      (one_le_mul_of_one_le_of_one_le (by omega) (one_le_choose_two_ramseyBound ht))
      (by norm_num) ?_
    exact_mod_cast le_ack_of_le (m' := 15) (mul_le_ack (by positivity) (two_mul_le_ack hn) hR)
      (by omega)
  rw [C]
  exact le_ack_of_le (add_le_ack (add_le_ack (ramseyBound_le_ack (by omega)) hCont)
    (mul_le_ack (by positivity) (mul_le_ack (by positivity)
      (mul_le_ack (by norm_num) (le_ack_four hn (by norm_num)) hR) le_ack_zero_right)
      (add_le_ack (mul_le_ack (by norm_num) (le_ack_four hn (by norm_num)) le_ack_zero_left)
        hCont))) (by omega)

/-- The constant of the proof of Theorem 1.3 is at most `C Δ t`: `TwoDensity.C Δ t ≤ C Δ t` for
`Δ ≥ 2` and `t ≥ 1`. -/
lemma C_le_C (hΔ : 2 ≤ Δ) (ht : 1 ≤ t) : C Δ t ≤ BddDegreeSizeRamseyViaContainers.C Δ t :=
  le_ack_of_le (C_le_ack hΔ ht) (by omega)

/-- `1 / C Δ t ≤ TwoDensity.c Δ t`. -/
lemma one_div_C_le_c (ht : 1 ≤ t) : 1 / BddDegreeSizeRamseyViaContainers.C Δ t ≤ c Δ t := by
  rw [c, one_div_le_one_div (mod_cast ack_pos _ _) (by positivity)]
  exact le_ack_of_le (mul_le_ack (by norm_num) (le_ack_four (by omega) (by norm_num))
    (choose_two_add_one_le_ack (by omega))) (by omega)

end TwoDensity

/-! ### The constant of Theorem 1.1 -/

namespace SizeRamsey

/-- `θ Δ ≤ Δ` for `Δ ≥ 3`. -/
private lemma θ_le (hΔ : 3 ≤ Δ) : θ Δ ≤ Δ := by
  have : (3 : ℝ) ≤ Δ := mod_cast hΔ
  rw [θ, div_le_iff₀ (by linarith)]
  nlinarith

/-- `1 ≤ θ Δ` for `Δ ≥ 3`. -/
private lemma one_le_θ (hΔ : 3 ≤ Δ) : 1 ≤ θ Δ := by
  have : (3 : ℝ) ≤ Δ := mod_cast hΔ
  rw [θ, le_div_iff₀ (by linarith)]
  nlinarith

/-- `k Δ t ≤ ack 12 (Δ + t)`. -/
private lemma k_le_ack (hn : 1 ≤ Δ + t) : (k Δ t : ℝ) ≤ ack 12 (Δ + t) := by
  rw [k]
  push_cast
  exact le_ack_of_le (add_le_ack (ramseyBound_le_ack le_rfl) (le_ack_four hn (by norm_num)))
    (by omega)

/-- `Containers.C Δ (α Δ t) ≤ ack 60 (Δ + t)`. -/
private lemma containers_C_le_ack (hΔ : 3 ≤ Δ) (ht : 1 ≤ t) :
    Containers.C Δ (α Δ t) ≤ ack 60 (Δ + t) := by
  have hn : 1 ≤ Δ + t := by omega
  rw [α, (by push_cast; rfl : (64 * t * k Δ t ^ 2 : ℝ) = (64 * t * k Δ t ^ 2 : ℕ))]
  refine Containers.C_le_ack (j := 20) (by omega) (by omega)
    (one_le_mul_of_one_le_of_one_le (by omega) (Nat.one_le_pow _ _ (by simp [k])))
    (by norm_num) ?_
  have : (64 * t * k Δ t ^ 2 : ℝ) ≤ ack 20 (Δ + t) := le_ack_of_le (mul_le_ack (by positivity)
    (mul_le_ack (by norm_num) (le_ack_four hn (by norm_num)) le_ack_zero_right)
    (pow_le_ack (by positivity) (k_le_ack hn) (k := 2) (le_ack_four hn (by norm_num)))) (by omega)
  exact_mod_cast this

/-- `1 ≤ C' Δ t`. -/
private lemma one_le_C' : 1 ≤ C' Δ t := by
  have hk : (1 : ℝ) ≤ k Δ t := mod_cast Nat.le_add_left _ _
  have hC : 0 ≤ Containers.C Δ (α Δ t) := by
    unfold Containers.C Supersaturation.CWeight
    positivity
  rw [C']
  nlinarith [one_le_pow₀ (n := 2) hk, mul_nonneg (t.cast_nonneg : (0 : ℝ) ≤ t) hC]

/-- `C' Δ t ≤ ack 70 (Δ + t)`. -/
private lemma C'_le_ack (hΔ : 3 ≤ Δ) (ht : 1 ≤ t) : C' Δ t ≤ ack 70 (Δ + t) := by
  have hn : 1 ≤ Δ + t := by omega
  rw [C']
  exact le_ack_of_le (mul_le_ack (by positivity)
    (mul_le_ack (by norm_num) (le_ack_four hn (by norm_num))
      (pow_le_ack (by positivity) (k_le_ack hn) (k := 2) (le_ack_four hn (by norm_num))))
    (add_le_ack (mul_le_ack (by positivity) le_ack_zero_right (containers_C_le_ack hΔ ht))
      (le_ack_four hn (by norm_num)))) (by omega)

/-- `K Δ t ≤ ack 90 (Δ + t)`. -/
private lemma K_le_ack (hΔ : 3 ≤ Δ) (ht : 1 ≤ t) : (K Δ t : ℝ) ≤ ack 90 (Δ + t) := by
  have hn : 1 ≤ Δ + t := by omega
  have hθ₁ : 0 ≤ 6 * θ Δ := by linarith [one_le_θ hΔ]
  have hθ : (2 * θ Δ : ℝ) ≤ ack 7 (Δ + t) := le_ack_of_le (mul_le_ack (by norm_num)
    (le_ack_four hn (by norm_num)) ((θ_le hΔ).trans le_ack_zero_left)) (by omega)
  have hX : ((6 * θ Δ) ^ 3 * C' Δ t) ^ (2 * θ Δ) ≤ ack 78 (Δ + t) :=
    le_ack_of_le (rpow_le_ack (one_le_mul_of_one_le_of_one_le
      (one_le_pow₀ (by linarith [one_le_θ hΔ])) one_le_C') (mul_le_ack (pow_nonneg hθ₁ 3)
      (pow_le_ack hθ₁ (mul_le_ack (by norm_num)
        (le_ack_four hn (by norm_num)) ((θ_le hΔ).trans le_ack_zero_left)) (k := 3)
        (le_ack_four hn (by norm_num))) (C'_le_ack hΔ ht)) hθ) (by omega)
  have hk : ((2 ^ 10 * k Δ t ^ 3 : ℕ) : ℝ) ≤ ack 20 (Δ + t) := by
    push_cast
    exact le_ack_of_le (mul_le_ack (by norm_num) (le_ack_four hn (by norm_num))
      (pow_le_ack (by positivity) (k_le_ack hn) (k := 3) (le_ack_four hn (by norm_num))))
      (by omega)
  have hk' : (2 : ℝ) ^ 2 ^ (2 ^ 10 * k Δ t ^ 3) ≤ ack 30 (Δ + t) := by
    have h2 : ((2 ^ (2 ^ 10 * k Δ t ^ 3) : ℕ) : ℝ) ≤ ack 25 (Δ + t) := by
      push_cast
      exact le_ack_of_le (pow_le_ack (by norm_num) (le_ack_four hn (by norm_num)) hk) (by omega)
    exact le_ack_of_le (pow_le_ack (by norm_num) (le_ack_four hn (by norm_num)) h2) (by omega)
  rw [K]
  push_cast
  exact le_ack_of_le (add_le_ack (add_le_ack (add_le_ack (add_le_ack
    (ceil_le_ack (containers_C_le_ack hΔ ht)) (ceil_le_ack hX)) hk')
    (mul_le_ack (by norm_num) (le_ack_four hn (by norm_num)) le_ack_zero_right))
    (le_ack_four hn (by norm_num))) (by omega)

end SizeRamsey

open SizeRamsey in
/-- `C₁ Δ t ≤ ack 110 (Δ + t)`. -/
private lemma C₁_le_ack (hΔ : 3 ≤ Δ) (ht : 1 ≤ t) : C₁ Δ t ≤ ack 110 (Δ + t) := by
  have hn : 1 ≤ Δ + t := by omega
  have hC' := one_le_C' (Δ := Δ) (t := t)
  have hk2 : (k Δ t : ℝ) ^ 2 ≤ ack 17 (Δ + t) :=
    le_ack_of_le (pow_le_ack (by positivity) (k_le_ack hn) (k := 2)
      (le_ack_four hn (by norm_num))) (by omega)
  have hA : (k Δ t : ℝ) ^ 2 * K Δ t + 1 ≤ ack 96 (Δ + t) :=
    le_ack_of_le (add_le_ack (mul_le_ack (by positivity) hk2 (K_le_ack hΔ ht))
      (le_ack_four hn (by norm_num))) (by omega)
  have hlog : 0 ≤ log ((k Δ t : ℝ) ^ 2 * K Δ t + 1) := log_nonneg (by
    nlinarith [sq_nonneg (k Δ t : ℝ), (K Δ t).cast_nonneg (α := ℝ)])
  rw [C₁]
  exact le_ack_of_le (mul_le_ack (mul_nonneg (mul_nonneg (by positivity) (by linarith))
      (by positivity))
    (mul_le_ack (mul_nonneg (by positivity) (by linarith))
      (mul_le_ack (by positivity) (mul_le_ack (by norm_num) (le_ack_four hn (by norm_num)) hk2)
        (C'_le_ack hΔ ht))
      (pow_le_ack (by positivity) hA (k := 2) (le_ack_four hn (by norm_num))))
    (pow_le_ack (by linarith)
      (add_le_ack (mul_le_ack (by norm_num) (le_ack_four hn (by norm_num))
        ((log_le_self (by positivity)).trans hA)) (le_ack_four hn (by norm_num))) (k := 3)
      (le_ack_four hn (by norm_num)))) (by omega)

/-- The constant of the proof of Theorem 1.1 is at most `C Δ t`: `C₁ Δ t ≤ C Δ t` for `Δ ≥ 3`
and `t ≥ 1`. -/
lemma C₁_le_C (hΔ : 3 ≤ Δ) (ht : 1 ≤ t) : C₁ Δ t ≤ C Δ t :=
  le_ack_of_le (C₁_le_ack hΔ ht) (by omega)

end BddDegreeSizeRamseyViaContainers
