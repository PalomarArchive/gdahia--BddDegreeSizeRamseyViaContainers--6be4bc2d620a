/-
Copyright (c) 2026 Gabriel Dahia. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Gabriel Dahia
-/
module

public import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Tactic.Lemma

/-!
# Explicit comparisons of logarithms, powers and binomial sums

## Main statements

* `BddDegreeSizeRamseyViaContainers.log_pow_three_le_mul_rpow`: `log x ^ 3 ≤ ε * x ^ γ` for
  `x ≥ ((6 / γ) ^ 3 / ε) ^ (2 / γ)`.
* `BddDegreeSizeRamseyViaContainers.sum_range_choose_mul_pow_le`:
  `∑ s ≤ m, M.choose s * x ^ s ≤ exp (m * log (1 / l) + l * x * M)` for `0 < l ≤ 1`.
-/

public section

open Finset Real

namespace BddDegreeSizeRamseyViaContainers

/-- `log x ^ 3 ≤ ε * x ^ γ` for every `x ≥ ((6 / γ) ^ 3 / ε) ^ (2 / γ)`. -/
lemma log_pow_three_le_mul_rpow {γ ε x : ℝ} (hγ : 0 < γ) (hε : 0 < ε)
    (hx : ((6 / γ) ^ 3 / ε) ^ (2 / γ) ≤ x) : log x ^ 3 ≤ ε * x ^ γ := by
  have hK : 0 < (6 / γ) ^ 3 / ε := by positivity
  have hx₀ : 0 < x := (rpow_pos_of_pos hK _).trans_le hx
  have hKx : (6 / γ) ^ 3 ≤ ε * x ^ (γ / 2) := by
    rw [← div_le_iff₀' hε]
    calc (6 / γ) ^ 3 / ε = (((6 / γ) ^ 3 / ε) ^ (2 / γ)) ^ (γ / 2) := by
          rw [← rpow_mul hK.le, div_mul_div_comm, mul_comm, div_self (by positivity), rpow_one]
      _ ≤ x ^ (γ / 2) := by gcongr
  rcases le_total (log x) 0 with h | h
  · exact ((Odd.pow_nonpos_iff (by grind)).2 h).trans (by positivity)
  calc log x ^ 3 ≤ (x ^ (γ / 6) / (γ / 6)) ^ 3 := by
        grw [log_le_rpow_div hx₀.le (by positivity : 0 < γ / 6)]
    _ = (6 / γ) ^ 3 * x ^ (γ / 2) := by
        rw [div_pow, ← rpow_natCast (x ^ _), ← rpow_mul hx₀.le]
        ring_nf
    _ ≤ ε * x ^ (γ / 2) * x ^ (γ / 2) := by gcongr
    _ = ε * x ^ γ := by rw [mul_assoc, ← rpow_add hx₀]; ring_nf

/-- A partial sum of the binomial expansion of `(1 + y) ^ M` with `0 ≤ y` is at most
`(1 + y) ^ M`. -/
private lemma sum_range_choose_mul_pow_le_one_add_pow (M m : ℕ) {y : ℝ} (hy : 0 ≤ y) :
    ∑ s ∈ range (m + 1), M.choose s * y ^ s ≤ (1 + y) ^ M := by
  calc ∑ s ∈ range (m + 1), M.choose s * y ^ s
      ≤ ∑ s ∈ range (max m M + 1), M.choose s * y ^ s := by gcongr; grind
    _ = ∑ s ∈ range (M + 1), M.choose s * y ^ s := by
        symm
        apply sum_subset (range_subset_range.2 (by grind))
        intro s _ hs
        simp [Nat.choose_eq_zero_of_lt (by simpa using hs : M < s)]
    _ = (1 + y) ^ M := by rw [add_comm (1 : ℝ), add_pow]; simp [mul_comm]

/-- The sum of the first `m + 1` terms of the binomial expansion of `(1 + x) ^ M` is at most
`exp (m * log (1 / l) + l * x * M)` for every `0 < l ≤ 1`. -/
lemma sum_range_choose_mul_pow_le (M m : ℕ) {x l : ℝ} (hx : 0 ≤ x) (hl₀ : 0 < l)
    (hl₁ : l ≤ 1) :
    ∑ s ∈ range (m + 1), M.choose s * x ^ s ≤ exp (m * log (1 / l) + l * x * M) := by
  calc ∑ s ∈ range (m + 1), M.choose s * x ^ s
      ≤ ∑ s ∈ range (m + 1), (1 / l) ^ m * (M.choose s * (l * x) ^ s) := by
        apply sum_le_sum
        intro s hs
        calc M.choose s * x ^ s = (1 / l) ^ s * (M.choose s * (l * x) ^ s) := by
              rw [mul_left_comm, ← mul_pow, ← mul_assoc, one_div_mul_cancel hl₀.ne', one_mul]
          _ ≤ (1 / l) ^ m * (M.choose s * (l * x) ^ s) := by
              gcongr
              · exact one_le_one_div hl₀ hl₁
              · grind
    _ ≤ (1 / l) ^ m * (1 + l * x) ^ M := by
        grw [← mul_sum, sum_range_choose_mul_pow_le_one_add_pow M m (mul_nonneg hl₀.le hx)]
    _ ≤ (1 / l) ^ m * exp (l * x) ^ M := by gcongr; linarith [add_one_le_exp (l * x)]
    _ = exp (m * log (1 / l) + l * x * M) := by
        rw [exp_add, exp_natCast_mul, exp_log (by positivity), mul_comm _ (M : ℝ),
          exp_natCast_mul]

end BddDegreeSizeRamseyViaContainers
