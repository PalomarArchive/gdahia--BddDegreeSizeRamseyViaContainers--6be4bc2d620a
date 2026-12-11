/-
Copyright (c) 2026 Gabriel Dahia. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Gabriel Dahia
-/
module

public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Computability.Ackermann
import Mathlib.Tactic.Lemma

/-!
# Bounds by the Ackermann function

For a fixed `n`, the real numbers at most `ack m n` for some `m` are closed under sums, products,
powers and applications of `ack`, at the cost of increasing `m` by a constant. These facts bound
an explicit expression built from such operations by a single value of `ack`.

## Main statements

* `BddDegreeSizeRamseyViaContainers.iterate_le_ack`: if `f x ≤ ack m x` for every `x`, then
  `f^[k] x ≤ ack (m + 1) (x + k)`.
* `BddDegreeSizeRamseyViaContainers.add_le_ack`, `BddDegreeSizeRamseyViaContainers.mul_le_ack`:
  if `x ≤ ack m₁ n` and `y ≤ ack m₂ n`, then `x + y` and, for `x ≥ 0`, `x * y` are at most
  `ack (max m₁ m₂ + 3) n`.
* `BddDegreeSizeRamseyViaContainers.pow_le_ack`, `BddDegreeSizeRamseyViaContainers.rpow_le_ack`:
  under the same hypotheses, `x ^ k` and `x ^ y` are at most `ack (max m₁ m₂ + 5) n`.
-/

public section

open Real

namespace BddDegreeSizeRamseyViaContainers

variable {m m' m₁ m₂ n : ℕ} {x y : ℝ}

/-- `2 ^ k ≤ ack 3 k`. -/
lemma two_pow_le_ack_three (k : ℕ) : 2 ^ k ≤ ack 3 k := by
  grind [ack_three, pow_succ, Nat.one_le_two_pow]

/-- If `f x ≤ ack m x` for every `x`, then `f^[k] x ≤ ack (m + 1) (x + k)`. -/
lemma iterate_le_ack {f : ℕ → ℕ} (hf : ∀ x, f x ≤ ack m x) (k x : ℕ) :
    f^[k] x ≤ ack (m + 1) (x + k) := by
  induction k with
  | zero => exact (lt_ack_right _ _).le
  | succ k ih =>
    rw [Function.iterate_succ_apply', ← add_assoc, ack_succ_succ]
    exact (hf _).trans (ack_mono_right m ih)

/-- If `a ≤ ack m₂ n`, then `ack m₁ a ≤ ack (max m₁ m₂ + 2) n`. -/
lemma ack_le_ack_max_add_two {a : ℕ} (ha : a ≤ ack m₂ n) : ack m₁ a ≤ ack (max m₁ m₂ + 2) n :=
  (ack_mono_right m₁ ha).trans (ack_ack_lt_ack_max_add_two m₁ m₂ n).le

/-- `x ≤ ack m n` stays true when `m` increases. -/
lemma le_ack_of_le (hx : x ≤ ack m n) (hm : m ≤ m') : x ≤ ack m' n :=
  hx.trans (mod_cast ack_mono_left n hm)

/-- `x ≤ ack 0 n` for `x ≤ n + 1`. -/
lemma le_ack_zero (hx : x ≤ n + 1) : x ≤ ack 0 n := by
  simpa using hx

/-- `x ≤ ack 4 n` for `x ≤ 65533` and `n ≥ 1`. -/
lemma le_ack_four (hn : 1 ≤ n) (hx : x ≤ 65533) : x ≤ ack 4 n := by
  have h₁ : ack 4 1 = ack 3 (ack 4 0) := ack_succ_succ 3 0
  have h₀ : ack 4 0 = ack 3 1 := ack_succ_zero 3
  rw [h₀, ack_three, ack_three] at h₁
  grw [hx]
  exact_mod_cast h₁ ▸ ack_mono_right 4 hn

private lemma le_ack_max_left (hx : x ≤ ack m₁ n) : x ≤ ack (max m₁ m₂) n :=
  le_ack_of_le hx (le_max_left _ _)

private lemma le_ack_max_right (hy : y ≤ ack m₂ n) : y ≤ ack (max m₁ m₂) n :=
  le_ack_of_le hy (le_max_right _ _)

private lemma add_one_sq_le_ack (m n : ℕ) : ((ack m n : ℝ) + 1) ^ 2 ≤ ack (m + 3) n := by
  exact_mod_cast ack_add_one_sq_lt_ack_add_three m n

/-- If `x ≤ ack m₁ n` and `y ≤ ack m₂ n`, then `x + y ≤ ack (max m₁ m₂ + 3) n`. -/
lemma add_le_ack (hx : x ≤ ack m₁ n) (hy : y ≤ ack m₂ n) : x + y ≤ ack (max m₁ m₂ + 3) n := by
  nlinarith [le_ack_max_left (m₂ := m₂) hx, le_ack_max_right (m₁ := m₁) hy,
    add_one_sq_le_ack (max m₁ m₂) n]

/-- If `0 ≤ x ≤ ack m₁ n` and `y ≤ ack m₂ n`, then `x * y ≤ ack (max m₁ m₂ + 3) n`. -/
lemma mul_le_ack (hx₀ : 0 ≤ x) (hx : x ≤ ack m₁ n) (hy : y ≤ ack m₂ n) :
    x * y ≤ ack (max m₁ m₂ + 3) n := by
  nlinarith [le_ack_max_left (m₂ := m₂) hx, le_ack_max_right (m₁ := m₁) hy,
    add_one_sq_le_ack (max m₁ m₂) n]

private lemma nat_pow_le_ack {a b : ℕ} (ha : a ≤ ack m₁ n) (hb : b ≤ ack m₂ n) :
    a ^ b ≤ ack (max m₁ m₂ + 5) n := by
  have hab : (a * b : ℝ) ≤ ack (max m₁ m₂ + 3) n := mul_le_ack (by positivity)
    (mod_cast ha) (mod_cast hb)
  calc a ^ b ≤ 2 ^ (a * b) := by
        rw [pow_mul]
        exact Nat.pow_le_pow_left Nat.lt_two_pow_self.le b
    _ ≤ ack 3 (a * b) := two_pow_le_ack_three _
    _ ≤ ack (max 3 (max m₁ m₂ + 3) + 2) n := ack_le_ack_max_add_two (mod_cast hab)
    _ = ack (max m₁ m₂ + 5) n := by rw [max_eq_right (by grind)]

/-- If `0 ≤ x ≤ ack m₁ n` and `k ≤ ack m₂ n`, then `x ^ k ≤ ack (max m₁ m₂ + 5) n`. -/
lemma pow_le_ack {k : ℕ} (hx₀ : 0 ≤ x) (hx : x ≤ ack m₁ n) (hk : (k : ℝ) ≤ ack m₂ n) :
    x ^ k ≤ ack (max m₁ m₂ + 5) n := by
  grw [hx]
  exact_mod_cast nat_pow_le_ack le_rfl (mod_cast hk)

/-- If `x ≤ ack m n`, then `⌈x⌉₊ ≤ ack m n`. -/
lemma ceil_le_ack (hx : x ≤ ack m n) : (⌈x⌉₊ : ℝ) ≤ ack m n :=
  mod_cast Nat.ceil_le.2 hx

/-- If `1 ≤ x ≤ ack m₁ n` and `y ≤ ack m₂ n`, then `x ^ y ≤ ack (max m₁ m₂ + 5) n`. -/
lemma rpow_le_ack (hx₁ : 1 ≤ x) (hx : x ≤ ack m₁ n) (hy : y ≤ ack m₂ n) :
    x ^ y ≤ ack (max m₁ m₂ + 5) n := by
  grw [rpow_le_rpow_of_exponent_le hx₁ (Nat.le_ceil y), rpow_natCast]
  exact pow_le_ack (by linarith) hx (ceil_le_ack hy)

end BddDegreeSizeRamseyViaContainers
