/-
Copyright (c) 2026 Gabriel Dahia. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Gabriel Dahia
-/
module

public import BddDegreeSizeRamseyViaContainers.Basic
public import Mathlib.Combinatorics.SimpleGraph.Coloring.EdgeLabeling
public import Mathlib.Combinatorics.SimpleGraph.Copy
public import Mathlib.Probability.Combinatorics.BinomialRandomGraph.Defs
import BddDegreeSizeRamseyViaContainers.Analysis.Log
import BddDegreeSizeRamseyViaContainers.Container.BoundedDegree
import BddDegreeSizeRamseyViaContainers.Container.CliqueFree
import BddDegreeSizeRamseyViaContainers.Probability.Binomial
import BddDegreeSizeRamseyViaContainers.SimpleGraph.Count
import BddDegreeSizeRamseyViaContainers.SimpleGraph.Decomposition
import BddDegreeSizeRamseyViaContainers.SimpleGraph.Ramsey
import BddDegreeSizeRamseyViaContainers.SimpleGraph.TwoDensity
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Combinatorics.SimpleGraph.DegreeSum
import Mathlib.Data.Nat.Choose.Cast
import Mathlib.Data.Set.Card.Arithmetic
import Mathlib.Tactic.Lemma
import Mathlib.Tactic.TypeStar

/-!
# The threshold for partition universality

This file proves Theorem 1.2 of the paper (Conlon's conjecture). If `N ≥ C * n` and
`p ≥ C * N ^ (-2 / (Δ + 2))`, then with probability at least `1 - exp (-c * p * n ^ 2)` every
coloring of the edges of `G(N, p)` with `t` colors has a color class that contains every graph on
`n` vertices with maximum degree at most `Δ`.

The proof follows Section 5 of the paper. If a coloring has no universal color, then every color
class `G i` misses some graph `H i`. By Lemma 5.2, either `G i` lies in a container of the part of
`H i` outside its components that are cliques on `Δ + 1` vertices, or `G i` has no `(Δ + 1)`-clique
on a set `U` of all but `n` vertices. In the second case `G i` contains a fingerprint `S` and lies
in `Y S ⊔ outside U`, where `Y S` is a container for graphs without `(Δ + 1)`-cliques. A union
bound over these certificates completes the proof.

The constants `Universality.C` and `Universality.c` of the statement are defined in
`BddDegreeSizeRamseyViaContainers.Basic`.

## Main statements

* `SimpleGraph.one_sub_exp_le_binomialRandom_real_of_maxDegree_le`: Theorem 1.2 of the paper.
-/

public section

open Finset Real unitInterval
open scoped SimpleGraph

namespace BddDegreeSizeRamseyViaContainers.Universality

private lemma δ_pos (Δ t : ℕ) : 0 < δ Δ t := by
  unfold δ
  positivity

private lemma δ_le_one (Δ t : ℕ) : δ Δ t ≤ 1 := by
  unfold δ
  rw [div_le_one (by positivity)]
  simp

private lemma three_le_ramseyBound (Δ : ℕ) {t : ℕ} (ht : 2 ≤ t) : 3 ≤ ramseyBound t (Δ + 1) :=
  (by grind : 3 ≤ t + 1).trans (Nat.le_self_pow (by positivity) _)

private lemma δ_le (Δ : ℕ) {t : ℕ} (ht : 2 ≤ t) :
    δ Δ t ≤ 1 / (ramseyBound t (Δ + 1)).choose 2 := by
  unfold δ
  gcongr
  · exact_mod_cast Nat.choose_pos (by grind [three_le_ramseyBound Δ ht])
  · linarith

private lemma α_pos (Δ : ℕ) {t : ℕ} (ht : 2 ≤ t) : 0 < α Δ t :=
  div_pos (δ_pos Δ t) (by positivity)

private lemma natCast_mul_α (Δ : ℕ) {t : ℕ} (ht : 2 ≤ t) : t * α Δ t = δ Δ t / 2 := by
  unfold α
  field_simp

private lemma one_le_θ {Δ : ℕ} (hΔ : 2 ≤ Δ) : 1 ≤ θ Δ := by
  have h : (2 : ℝ) ≤ Δ := mod_cast hΔ
  unfold θ
  linarith [one_div_le_one_div_of_le two_pos h]

private lemma one_le_two_sub_one_div_θ {Δ : ℕ} (hΔ : 2 ≤ Δ) : 1 ≤ 2 - 1 / θ Δ := by
  linarith [div_le_one_of_le₀ (one_le_θ hΔ) (zero_le_one.trans (one_le_θ hΔ))]

private lemma one_le_two_sub_two_div (Δ : ℕ) : 1 ≤ (2 - 2 / (Δ + 2) : ℝ) := by
  linarith [div_le_one_of_le₀ (by simp : (2 : ℝ) ≤ Δ + 2) (by positivity)]

private lemma γ_pos {Δ : ℕ} (hΔ : 2 ≤ Δ) : 0 < γ Δ := by
  have hθ : θ Δ < (Δ + 2) / 2 :=
    sub_lt_self _ (one_div_pos.2 (by exact_mod_cast (by grind : 0 < Δ)))
  unfold γ
  rw [sub_pos, ← one_div_div ((Δ : ℝ) + 2) 2]
  exact one_div_lt_one_div_of_lt (by linarith [one_le_θ hΔ]) hθ

private lemma δ_div_le_one (Δ : ℕ) {t : ℕ} (ht : 2 ≤ t) : δ Δ t / (8 * t) ≤ 1 := by
  rw [div_le_one (by positivity)]
  linarith [δ_le_one Δ t, (Nat.ofNat_le_cast.2 ht : (2 : ℝ) ≤ t)]

private lemma log_nonneg_eight_mul_div_δ (Δ : ℕ) {t : ℕ} (ht : 2 ≤ t) :
    0 ≤ log (8 * t / δ Δ t) := by
  apply log_nonneg
  rw [le_div_iff₀ (δ_pos Δ t)]
  linarith [δ_le_one Δ t, (Nat.ofNat_le_cast.2 ht : (2 : ℝ) ≤ t)]

private lemma two_mul_le_K {Δ t : ℕ} (hΔ : 2 ≤ Δ) (ht : 2 ≤ t) : 2 * t ≤ K Δ t := by
  rw [K, mul_comm]
  gcongr
  linarith [Containers.one_le_C Δ (α Δ t), (by positivity : (0 : ℝ) ≤ 3 * Δ),
    mul_nonneg (CliqueContainers.C_pos (d := Δ + 1) (by grind) (α Δ t)).le
      (log_nonneg_eight_mul_div_δ Δ ht)]

private lemma le_C (Δ t : ℕ) :
    Containers.C Δ (α Δ t) ≤ C Δ t ∧ ramseyBound t (Δ + 1) ≤ C Δ t ∧
      ((6 / γ Δ) ^ 3 / 1) ^ (2 / γ Δ) ≤ C Δ t ∧ 64 * K Δ t / δ Δ t ≤ C Δ t := by
  simp [C]

private lemma one_le_C (Δ t : ℕ) : 1 ≤ C Δ t := by
  obtain ⟨h, -⟩ := le_C Δ t
  exact (Containers.one_le_C Δ (α Δ t)).trans h

private lemma sixty_four_mul_K_le (Δ t : ℕ) : 64 * K Δ t ≤ C Δ t * δ Δ t := by
  obtain ⟨-, -, -, h⟩ := le_C Δ t
  exact (div_le_iff₀ (δ_pos Δ t)).1 h

private lemma le_of_C_mul_le {Δ t n N : ℕ} (hN : C Δ t * n ≤ N) : n ≤ N :=
  mod_cast (le_mul_of_one_le_left (Nat.cast_nonneg n) (one_le_C Δ t)).trans hN

private lemma C_le_of_C_mul_le {Δ t n N : ℕ} (hn : 1 ≤ n) (hN : C Δ t * n ≤ N) : C Δ t ≤ N :=
  (le_mul_of_one_le_right (zero_le_one.trans (one_le_C Δ t)) (mod_cast hn)).trans hN

private lemma ramseyBound_le_of_C_le {Δ t N : ℕ} (hN : C Δ t ≤ N) : ramseyBound t (Δ + 1) ≤ N := by
  obtain ⟨-, h, -⟩ := le_C Δ t
  exact_mod_cast h.trans hN

private lemma three_le_of_C_mul_le {Δ t n N : ℕ} (ht : 2 ≤ t) (hn : 1 ≤ n)
    (hN : C Δ t * n ≤ N) : 3 ≤ N :=
  (three_le_ramseyBound Δ ht).trans (ramseyBound_le_of_C_le (C_le_of_C_mul_le hn hN))

/-- `exp a + exp b ≤ exp (1 + a + b)` for `a, b ≥ 0`. -/
private lemma exp_add_exp_le {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) :
    exp a + exp b ≤ exp (1 + a + b) := by
  rw [exp_add, exp_add]
  nlinarith [add_one_le_exp 1, one_le_exp ha, one_le_exp hb, mul_pos (exp_pos a) (exp_pos b),
    mul_nonneg (sub_nonneg.2 (one_le_exp ha)) (sub_nonneg.2 (one_le_exp hb))]

/-- If `A ≤ exp a` and `B ≤ exp b` with `a, b ≥ 0`, then
`(A + B) ^ t * exp (-D) ≤ exp (t * (1 + a + b) - D)`. -/
private lemma add_pow_mul_exp_le {A B a b D x : ℝ} {t : ℕ} (hA₀ : 0 ≤ A) (hB₀ : 0 ≤ B)
    (hA : A ≤ exp a) (hB : B ≤ exp b) (ha : 0 ≤ a) (hb : 0 ≤ b) (h : t * (1 + a + b) - D ≤ x) :
    (A + B) ^ t * exp (-D) ≤ exp x := by
  grw [hA, hB, exp_add_exp_le ha hb, ← exp_natCast_mul, ← exp_add, ← h]
  exact le_of_eq (by ring_nf)

/-- `log x ^ 3 * x ^ (2 - 1 / θ) ≤ x ^ (2 - 2 / (Δ + 2))` for large `x`. -/
private lemma rpow_mul_log_pow_three_le {Δ : ℕ} (hΔ : 2 ≤ Δ) {x : ℝ}
    (hx : ((6 / γ Δ) ^ 3 / 1) ^ (2 / γ Δ) ≤ x) (hx₀ : 0 < x) :
    x ^ (2 - 1 / θ Δ) * log x ^ 3 ≤ x ^ (2 - 2 / (Δ + 2) : ℝ) := by
  grw [log_pow_three_le_mul_rpow (γ_pos hΔ) one_pos hx, one_mul, ← rpow_add hx₀, γ]
  exact le_of_eq (by ring_nf)

/-- `n * log (n ^ 2 + 1) ≤ 3 * N ^ (2 - 1 / θ) * log N ^ 3` for `n ≤ N` and `3 ≤ N`. -/
private lemma mul_log_le {Δ n N : ℕ} (hΔ : 2 ≤ Δ) (hnN : n ≤ N) (hN : 3 ≤ N) :
    n * log (n ^ 2 + 1) ≤ 3 * (N ^ (2 - 1 / θ Δ) * log N ^ 3) := by
  have hN' : (3 : ℝ) ≤ N := mod_cast hN
  have hlog : 1 ≤ log N := by
    rw [le_log_iff_exp_le (by positivity)]
    linarith [exp_one_lt_three]
  calc n * log (n ^ 2 + 1) ≤ N * log (N ^ 3) := by
        gcongr
        · exact log_nonneg (le_add_of_nonneg_left (by positivity))
        · nlinarith [pow_le_pow_left₀ (Nat.cast_nonneg n) (mod_cast hnN : (n : ℝ) ≤ N) 2,
            mul_le_mul_of_nonneg_right hN' (sq_nonneg (N : ℝ))]
    _ = 3 * (N * log N) := by
        rw [log_pow]
        ring
    _ ≤ 3 * (N ^ (2 - 1 / θ Δ) * log N ^ 3) := by
        gcongr
        · exact self_le_rpow_of_one_le (by linarith) (one_le_two_sub_one_div_θ hΔ)
        · exact le_self_pow₀ hlog (by norm_num)

/-- The bound `(n ^ 2 + 1) ^ (Δ * n) * exp (C * N ^ (2 - 1 / θ) * log N ^ 3)` on the number of
containers is at most `exp ((3 * Δ + C) * N ^ (2 - 2 / (Δ + 2)))` for `n ≤ N` and large `N`. -/
private lemma pow_mul_exp_le_exp {Δ n N : ℕ} {C : ℝ} (hΔ : 2 ≤ Δ) (hC : 0 ≤ C) (hnN : n ≤ N)
    (hN : 3 ≤ N) (hN₀ : ((6 / γ Δ) ^ 3 / 1) ^ (2 / γ Δ) ≤ N) :
    (n ^ 2 + 1) ^ (Δ * n) * exp (C * N ^ (2 - 1 / θ Δ) * log N ^ 3) ≤
      exp ((3 * Δ + C) * N ^ (2 - 2 / (Δ + 2) : ℝ)) := by
  rw [← exp_log (by positivity : (0 : ℝ) < (n ^ 2 + 1) ^ (Δ * n)), ← exp_add, exp_le_exp,
    log_pow, Nat.cast_mul, mul_assoc (Δ : ℝ), mul_assoc C]
  grw [mul_log_le hΔ hnN hN, rpow_mul_log_pow_three_le hΔ hN₀ (by positivity)]
  linarith

/-- `2 ^ N * exp x ≤ exp (N + x)`. -/
private lemma two_pow_mul_exp_le (N : ℕ) (x : ℝ) : 2 ^ N * exp x ≤ exp (N + x) := by
  rw [exp_add, ← exp_one_pow]
  gcongr
  exact exp_one_gt_two.le

/-- The logarithm of the number of certificates, times `t`, is at most
`K * N ^ (2 - 2 / (Δ + 2)) + δ / 8 * x`, where `x = p * N.choose 2`. -/
private lemma mul_one_add_add_le (Δ : ℕ) {t N : ℕ} (ht : 2 ≤ t) (hN : 1 ≤ N) (x : ℝ) :
    t * (1 + (3 * Δ + Containers.C Δ (α Δ t)) * N ^ (2 - 2 / (Δ + 2) : ℝ) +
      (N + (CliqueContainers.C (Δ + 1) (α Δ t) * N ^ (2 - 2 / (Δ + 2) : ℝ) *
        log (8 * t / δ Δ t) + δ Δ t / (8 * t) * x))) ≤
      K Δ t * N ^ (2 - 2 / (Δ + 2) : ℝ) + δ Δ t / 8 * x := by
  have ht' : (t : ℝ) ≠ 0 := by positivity
  calc _ = t * (1 + N + (3 * Δ + Containers.C Δ (α Δ t) +
        CliqueContainers.C (Δ + 1) (α Δ t) * log (8 * t / δ Δ t)) *
          N ^ (2 - 2 / (Δ + 2) : ℝ)) + δ Δ t / 8 * x := by
        field_simp
        ring
    _ ≤ t * (N ^ (2 - 2 / (Δ + 2) : ℝ) + N ^ (2 - 2 / (Δ + 2) : ℝ) +
        (3 * Δ + Containers.C Δ (α Δ t) +
          CliqueContainers.C (Δ + 1) (α Δ t) * log (8 * t / δ Δ t)) *
          N ^ (2 - 2 / (Δ + 2) : ℝ)) + δ Δ t / 8 * x := by
        gcongr
        · exact one_le_rpow (mod_cast hN) (by linarith [one_le_two_sub_two_div Δ])
        · exact self_le_rpow_of_one_le (mod_cast hN) (one_le_two_sub_two_div Δ)
    _ = K Δ t * N ^ (2 - 2 / (Δ + 2) : ℝ) + δ Δ t / 8 * x := by
        unfold K
        ring

/-- `N ^ 2 ≤ 4 * N.choose 2` for `N ≥ 2`. -/
private lemma sq_le_four_mul_choose_two {N : ℕ} (hN : 2 ≤ N) : (N ^ 2 : ℝ) ≤ 4 * N.choose 2 := by
  rw [Nat.cast_choose_two ℝ]
  nlinarith [(Nat.ofNat_le_cast.2 hN : (2 : ℝ) ≤ N)]

/-- `C * N ^ (2 - 2 / (Δ + 2)) ≤ 4 * p * N.choose 2` if `C * N ^ (-2 / (Δ + 2)) ≤ p`. -/
private lemma mul_rpow_le_four_mul_choose_two {Δ t N : ℕ} (hN : 2 ≤ N) {p : ℝ} (hp₀ : 0 ≤ p)
    (hp : C Δ t * N ^ (-2 / (Δ + 2) : ℝ) ≤ p) :
    C Δ t * N ^ (2 - 2 / (Δ + 2) : ℝ) ≤ 4 * (p * N.choose 2) := by
  rw [(by ring : (2 - 2 / (Δ + 2) : ℝ) = -2 / (Δ + 2) + 2), rpow_add (by positivity), rpow_two,
    ← mul_assoc]
  grw [hp, sq_le_four_mul_choose_two hN]
  linarith

/-- `t * n * N + δ / 64 * n ^ 2 ≤ 5 * δ / 16 * N.choose 2` if `C * n ≤ N`. -/
private lemma mul_add_le_choose_two {Δ t n N : ℕ} (hΔ : 2 ≤ Δ) (ht : 2 ≤ t) (hn : 1 ≤ n)
    (hN : C Δ t * n ≤ N) : t * n * N + δ Δ t / 64 * n ^ 2 ≤ 5 * δ Δ t / 16 * N.choose 2 := by
  have hδ := δ_pos Δ t
  have hQ := sq_le_four_mul_choose_two (Nat.le_of_succ_le (three_le_of_C_mul_le ht hn hN))
  nlinarith [mul_le_mul_of_nonneg_right
      (by linarith [two_mul_le_K hΔ ht, sixty_four_mul_K_le Δ t] : 128 * (t : ℝ) ≤ C Δ t * δ Δ t)
      (by positivity : (0 : ℝ) ≤ n * N),
    mul_le_mul_of_nonneg_left hN (by positivity : (0 : ℝ) ≤ δ Δ t * N),
    mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (Nat.cast_nonneg n)
      (mod_cast le_of_C_mul_le hN : (n : ℝ) ≤ N) 2) hδ.le,
    mul_le_mul_of_nonneg_left hQ hδ.le]

/-- The final estimate of the proof of Theorem 1.2: the logarithm `K * N ^ (2 - 2 / (Δ + 2)) +
δ / 8 * p * N.choose 2` of the number of certificates is outweighed by the exponent
`p * (δ / 2 * N.choose 2 - t * n * N)` of the probability bound for each of them. -/
private lemma K_mul_rpow_add_sub_le {Δ t n N : ℕ} (hΔ : 2 ≤ Δ) (ht : 2 ≤ t) (hn : 1 ≤ n)
    (hN : C Δ t * n ≤ N) {p : ℝ} (hp₀ : 0 ≤ p) (hp : C Δ t * N ^ (-2 / (Δ + 2) : ℝ) ≤ p) :
    K Δ t * N ^ (2 - 2 / (Δ + 2) : ℝ) + δ Δ t / 8 * (p * N.choose 2) -
      p * (δ Δ t / 2 * N.choose 2 - t * n * N) ≤ -c Δ t * p * n ^ 2 := by
  unfold c
  nlinarith [mul_le_mul_of_nonneg_right (sixty_four_mul_K_le Δ t)
      (rpow_nonneg (Nat.cast_nonneg N) (2 - 2 / (Δ + 2) : ℝ)),
    mul_le_mul_of_nonneg_left (mul_rpow_le_four_mul_choose_two
      (Nat.le_of_succ_le (three_le_of_C_mul_le ht hn hN)) hp₀ hp) (δ_pos Δ t).le,
    mul_le_mul_of_nonneg_left (mul_add_le_choose_two hΔ ht hn hN) hp₀]

/-- The number of certificates times the probability bound for each of them is at most
`exp (-c * p * n ^ 2)`. -/
private lemma add_pow_mul_exp_le_exp {Δ t n N : ℕ} (hΔ : 2 ≤ Δ) (ht : 2 ≤ t) (hn : 1 ≤ n)
    (hN : C Δ t * n ≤ N) {p : ℝ} (hp₀ : 0 ≤ p) (hp : C Δ t * N ^ (-2 / (Δ + 2) : ℝ) ≤ p) :
    ((n ^ 2 + 1) ^ (Δ * n) * exp (Containers.C Δ (α Δ t) * N ^ (2 - 1 / θ Δ) * log N ^ 3) +
      2 ^ N * exp (CliqueContainers.C (Δ + 1) (α Δ t) * N ^ (2 - 2 / (Δ + 2) : ℝ) *
        log (8 * t / δ Δ t) + δ Δ t / (8 * t) * p * N.choose 2)) ^ t *
      exp (-(p * (δ Δ t / 2 * N.choose 2 - t * n * N))) ≤ exp (-c Δ t * p * n ^ 2) := by
  obtain ⟨-, -, hN₀, -⟩ := le_C Δ t
  have h3N := three_le_of_C_mul_le ht hn hN
  have hC := zero_le_one.trans (Containers.one_le_C Δ (α Δ t))
  refine add_pow_mul_exp_le (by positivity) (by positivity)
    (pow_mul_exp_le_exp hΔ hC (le_of_C_mul_le hN) h3N (hN₀.trans (C_le_of_C_mul_le hn hN)))
    (two_pow_mul_exp_le _ _) (by positivity) ?_ ?_
  · have := δ_pos Δ t
    have := CliqueContainers.C_pos (d := Δ + 1) (by grind) (α Δ t)
    have := log_nonneg_eight_mul_div_δ Δ ht
    positivity
  · linarith [mul_one_add_add_le Δ ht (by grind : 1 ≤ N) (p * N.choose 2),
      K_mul_rpow_add_sub_le hΔ ht hn hN hp₀ hp]

end BddDegreeSizeRamseyViaContainers.Universality

namespace SimpleGraph

open BddDegreeSizeRamseyViaContainers hiding C c
open BddDegreeSizeRamseyViaContainers.Universality

variable {V : Type*}

/-- The graph of the pairs of distinct vertices that are not both in `U`. -/
private def outside (U : Finset V) : SimpleGraph V := fromRel fun x _ ↦ x ∉ U

private lemma le_restrict_sup_outside (G : SimpleGraph V) (U : Finset V) :
    G ≤ G.restrict U ⊔ outside U := by
  intro x y h
  simp only [sup_adj, restrict_adj, outside, fromRel_adj, h]
  grind [G.ne_of_adj h]

/-- The number of edges of a union of graphs is at most the sum of their numbers of edges. -/
private lemma ncard_edgeSet_iSup_le_sum {ι : Type*} [Fintype ι] (G : ι → SimpleGraph V) :
    (⨆ i, G i).edgeSet.ncard ≤ ∑ i, (G i).edgeSet.ncard := by
  rw [edgeSet_iSup]
  exact Set.ncard_iUnion_le_of_fintype _

variable [Fintype V]

/-- A graph on `V` has at most `(Fintype.card V).choose 2` edges. -/
private lemma ncard_edgeSet_le_choose_two (G : SimpleGraph V) :
    G.edgeSet.ncard ≤ (Fintype.card V).choose 2 := by
  classical
  rw [← coe_edgeFinset, Set.ncard_coe_finset]
  exact card_edgeFinset_le_card_choose_two

omit [Fintype V] in
/-- The number of edges of a union of pairwise disjoint graphs is the sum of their numbers of
edges. -/
private lemma ncard_edgeSet_iSup_of_pairwise_disjoint [Finite V] {ι : Type*} [Fintype ι]
    {G : ι → SimpleGraph V} (hG : Pairwise fun i j ↦ Disjoint (G i) (G j)) :
    (⨆ i, G i).edgeSet.ncard = ∑ i, (G i).edgeSet.ncard := by
  classical
  rw [edgeSet_iSup, Set.ncard_iUnion_of_finite (fun _ ↦ Set.toFinite _)
    (fun i j h ↦ disjoint_edgeSet.2 (hG h)), finsum_eq_sum_of_fintype]

/-- A graph on `W` with maximum degree at most `Δ` has at most `Δ * Fintype.card W` edges. -/
private lemma ncard_edgeSet_le_of_maxDegree_le {W : Type*} [Fintype W] {H : SimpleGraph W}
    [DecidableRel H.Adj] {Δ : ℕ} (hH : H.maxDegree ≤ Δ) :
    H.edgeSet.ncard ≤ Δ * Fintype.card W := by
  classical
  rw [← coe_edgeFinset, Set.ncard_coe_finset]
  have h : ∑ v, H.degree v ≤ ∑ _ : W, Δ := by
    gcongr with v
    exact (H.degree_le_maxDegree v).trans hH
  simp only [sum_const, card_univ, smul_eq_mul] at h
  grind [H.sum_degrees_eq_twice_card_edges]

/-- `(1 - p) ^ k ≤ exp (-(p * k))`. -/
private lemma one_sub_pow_le_exp {p : ℝ} (hp : p ≤ 1) (k : ℕ) : (1 - p) ^ k ≤ exp (-(p * k)) := by
  rw [(by ring : -(p * k) = k * -p), exp_natCast_mul]
  exact pow_le_pow_left₀ (by linarith) (one_sub_le_exp_neg p) k

/-- The sum of `x ^ S.edgeSet.ncard` over the graphs `S` on `V` with at most `m` edges is at most
the sum of the first `m + 1` terms of the binomial expansion of
`(1 + x) ^ (Fintype.card V).choose 2`. -/
private lemma sum_pow_ncard_edgeSet_le [DecidableEq V] (m : ℕ) {x : ℝ} (hx : 0 ≤ x) :
    ∑ S : SimpleGraph V with S.edgeSet.ncard ≤ m, x ^ S.edgeSet.ncard ≤
      ∑ s ∈ range (m + 1), ((Fintype.card V).choose 2).choose s * x ^ s := by
  classical
  calc ∑ S : SimpleGraph V with S.edgeSet.ncard ≤ m, x ^ S.edgeSet.ncard
      = ∑ s ∈ ({S : SimpleGraph V | S.edgeSet.ncard ≤ m} : Finset _).image
          fun S ↦ S.edgeFinset, x ^ #s := by
        rw [sum_image fun S _ T _ h ↦ edgeFinset_inj.1 h]
        congr with S
        rw [← coe_edgeFinset, Set.ncard_coe_finset]
    _ ≤ ∑ s ∈ (⊤ : SimpleGraph V).edgeFinset.powerset with #s ≤ m, x ^ #s := by
        refine sum_le_sum_of_subset_of_nonneg ?_ fun _ _ _ ↦ by positivity
        intro s hs
        simp only [mem_image, mem_filter, mem_univ, true_and] at hs
        obtain ⟨S, hS, rfl⟩ := hs
        rw [← coe_edgeFinset, Set.ncard_coe_finset] at hS
        exact mem_filter.2 ⟨mem_powerset.2 (edgeFinset_subset_edgeFinset.2 le_top), hS⟩
    _ = ∑ k ∈ range ((⊤ : SimpleGraph V).edgeFinset.card + 1),
          ((⊤ : SimpleGraph V).edgeFinset.card).choose k • if k ≤ m then x ^ k else 0 := by
        rw [sum_filter, sum_powerset_apply_card fun k ↦ if k ≤ m then x ^ k else 0]
    _ = ∑ k ∈ range ((Fintype.card V).choose 2 + 1) with k ≤ m,
          ((Fintype.card V).choose 2).choose k * x ^ k := by
        rw [card_edgeFinset_top_eq_card_choose_two, sum_filter]
        simp [nsmul_eq_mul]
    _ ≤ ∑ s ∈ range (m + 1), ((Fintype.card V).choose 2).choose s * x ^ s := by
        refine sum_le_sum_of_subset_of_nonneg ?_ fun _ _ _ ↦ by positivity
        intro k hk
        simp only [mem_filter, mem_range] at hk ⊢
        grind

variable [DecidableEq V]

private lemma ncard_edgeSet_outside_le (U : Finset V) :
    (outside U).edgeSet.ncard ≤ #Uᶜ * Fintype.card V := by
  calc (outside U).edgeSet.ncard
      ≤ ((fun ((x, y) : V × V) ↦ s(x, y)) '' ((Uᶜ ×ˢ univ : Finset (V × V)) : Set _)).ncard := by
        refine Set.ncard_le_ncard ?_ (Set.toFinite _)
        intro e he
        induction e using Sym2.ind with
        | h x y =>
          rw [mem_edgeSet, outside, fromRel_adj] at he
          obtain ⟨-, hx | hy⟩ := he
          · exact ⟨(x, y), by simpa using hx, rfl⟩
          · exact ⟨(y, x), by simpa using hy, Sym2.eq_swap⟩
    _ ≤ ((Uᶜ ×ˢ univ : Finset (V × V)) : Set (V × V)).ncard :=
        Set.ncard_image_le (Set.toFinite _)
    _ = #Uᶜ * Fintype.card V := by rw [Set.ncard_coe_finset, card_product, card_univ]

/-- The fingerprint of a certificate: no edges for a container `X`, and `S` for a pair `(U, S)`. -/
private def fingerprint : SimpleGraph V ⊕ (Finset V × SimpleGraph V) → SimpleGraph V :=
  Sum.elim (fun _ ↦ ⊥) Prod.snd

/-- The part of the container of a certificate that is close to having no `(Δ + 1)`-clique: `X`
for a container `X`, and `Y S` for a pair `(U, S)`. -/
private def core (Y : SimpleGraph V → SimpleGraph V) :
    SimpleGraph V ⊕ (Finset V × SimpleGraph V) → SimpleGraph V :=
  Sum.elim id (Y ∘ Prod.snd)

/-- The pairs not both in `U` for a pair `(U, S)`, and no pairs for a container `X`. -/
private def rim : SimpleGraph V ⊕ (Finset V × SimpleGraph V) → SimpleGraph V :=
  Sum.elim (fun _ ↦ ⊥) (outside ∘ Prod.fst)

/-- The container of a certificate. -/
private def container (Y : SimpleGraph V → SimpleGraph V)
    (x : SimpleGraph V ⊕ (Finset V × SimpleGraph V)) : SimpleGraph V :=
  core Y x ⊔ rim x

/-- The certificates: the containers `X ∈ 𝒳`, and the pairs `(U, S)` with
`Fintype.card V ≤ #U + n` and `S ∈ 𝒮` such that `S ≤ Y S`. -/
private noncomputable def certificates (𝒳 : Finset (SimpleGraph V)) (𝒮 : Set (SimpleGraph V))
    (Y : SimpleGraph V → SimpleGraph V) (n : ℕ) :
    Finset (SimpleGraph V ⊕ (Finset V × SimpleGraph V)) := by
  classical
  exact 𝒳.disjSum (univ.filter fun (U, S) ↦ Fintype.card V ≤ #U + n ∧ S ∈ 𝒮 ∧ S ≤ Y S)

variable {𝒳 : Finset (SimpleGraph V)} {𝒮 : Set (SimpleGraph V)} {Y : SimpleGraph V → SimpleGraph V}
  {n : ℕ}

private lemma inl_mem_certificates {X : SimpleGraph V} :
    .inl X ∈ certificates 𝒳 𝒮 Y n ↔ X ∈ 𝒳 := by
  simp [certificates]

private lemma inr_mem_certificates {U : Finset V} {S : SimpleGraph V} :
    .inr (U, S) ∈ certificates 𝒳 𝒮 Y n ↔ Fintype.card V ≤ #U + n ∧ S ∈ 𝒮 ∧ S ≤ Y S := by
  simp [certificates]

private lemma fingerprint_le_container {x : SimpleGraph V ⊕ (Finset V × SimpleGraph V)}
    (hx : x ∈ certificates 𝒳 𝒮 Y n) : fingerprint x ≤ container Y x := by
  rcases x with X | ⟨U, S⟩
  · exact bot_le
  · obtain ⟨-, -, hS⟩ := inr_mem_certificates.1 hx
    exact hS.trans le_sup_left

private lemma ncard_edgeSet_rim_le {x : SimpleGraph V ⊕ (Finset V × SimpleGraph V)}
    (hx : x ∈ certificates 𝒳 𝒮 Y n) : (rim x).edgeSet.ncard ≤ n * Fintype.card V := by
  rcases x with X | ⟨U, S⟩
  · simp [rim]
  · grw [rim, Sum.elim_inr, Function.comp_apply, ncard_edgeSet_outside_le]
    gcongr
    rw [card_compl]
    grind [inr_mem_certificates.1 hx]

private lemma exists_le_cliqueFree_core {Δ : ℕ} {α : ℝ}
    (h𝒳 : ∀ X ∈ 𝒳, ∃ X' ≤ X, X'.CliqueFree (Δ + 1) ∧
      (X.edgeSet \ X'.edgeSet).ncard ≤ α * (Fintype.card V).choose 2)
    (hY : ∀ S ∈ 𝒮, ∃ G ≤ Y S, G.CliqueFree (Δ + 1) ∧
      ((Y S).edgeSet \ G.edgeSet).ncard ≤ α * (Fintype.card V).choose 2)
    {x : SimpleGraph V ⊕ (Finset V × SimpleGraph V)} (hx : x ∈ certificates 𝒳 𝒮 Y n) :
    ∃ Z ≤ core Y x, Z.CliqueFree (Δ + 1) ∧
      ((core Y x).edgeSet \ Z.edgeSet).ncard ≤ α * (Fintype.card V).choose 2 := by
  rcases x with X | ⟨U, S⟩
  · exact h𝒳 X (inl_mem_certificates.1 hx)
  · obtain ⟨-, hS, -⟩ := inr_mem_certificates.1 hx
    exact hY S hS

/-- If `H` has no copy in `G`, then `G` contains the fingerprint and lies in the container of some
certificate. -/
private lemma exists_mem_certificates {Δ : ℕ} (hΔ : 1 ≤ Δ)
    (hY : ∀ G : SimpleGraph V, G.CliqueFree (Δ + 1) → ∃ S ∈ 𝒮, S ≤ G ∧ G ≤ Y S)
    {H : SimpleGraph (Fin n)} [DecidableRel H.Adj]
    (h𝒳 : ∀ G : SimpleGraph V,
      (H.induce ((H.smallRegularPart Δ Δ)ᶜ : Set (Fin n))).Free G → ∃ X ∈ 𝒳, G ≤ X)
    {G : SimpleGraph V} (hG : H.Free G) :
    ∃ x ∈ certificates 𝒳 𝒮 Y n, fingerprint x ≤ G ∧ G ≤ container Y x := by
  obtain h | ⟨U, hU, hUG⟩ := free_induce_compl_or_exists_cliqueFree_restrict Δ Δ hΔ hG
  · obtain ⟨X, hX, hGX⟩ := h𝒳 G h
    exact ⟨.inl X, inl_mem_certificates.2 hX, bot_le, le_sup_of_le_left hGX⟩
  · obtain ⟨S, hS, hSG, hGS⟩ := hY _ hUG
    refine ⟨.inr (U, S), inr_mem_certificates.2 ⟨by simpa using hU, hS, hSG.trans hGS⟩, ?_, ?_⟩
    · intro x y h
      exact (restrict_adj.1 (hSG h)).1
    · exact (le_restrict_sup_outside G U).trans (sup_le_sup_right hGS _)

/-- The container of `t` certificates has at most `n * Fintype.card V` more edges per certificate
than their cores. -/
private lemma ncard_edgeSet_iSup_container_le {t : ℕ}
    {j : Fin t → SimpleGraph V ⊕ (Finset V × SimpleGraph V)}
    (hj : ∀ i, j i ∈ certificates 𝒳 𝒮 Y n) :
    (⨆ i, container Y (j i)).edgeSet.ncard ≤
      (⨆ i, core Y (j i)).edgeSet.ncard + t * (n * Fintype.card V) := by
  simp only [container]
  rw [iSup_sup_eq, edgeSet_sup]
  grw [Set.ncard_union_le, ncard_edgeSet_iSup_le_sum fun i ↦ rim (j i),
    sum_le_card_nsmul _ _ (n * Fintype.card V)]
  · simp
  · intro i _
    exact ncard_edgeSet_rim_le (hj i)

/-- The containers of `t` certificates miss at least
`(1 / R.choose 2 - t * α) * N.choose 2 - t * n * N` pairs of vertices. -/
private lemma le_choose_two_sub_ncard_edgeSet_iSup_container {Δ t : ℕ} {α : ℝ} (hα : 0 ≤ α)
    (hR : ramseyBound t (Δ + 1) ≤ Fintype.card V)
    (h𝒳 : ∀ X ∈ 𝒳, ∃ X' ≤ X, X'.CliqueFree (Δ + 1) ∧
      (X.edgeSet \ X'.edgeSet).ncard ≤ α * (Fintype.card V).choose 2)
    (hY : ∀ S ∈ 𝒮, ∃ G ≤ Y S, G.CliqueFree (Δ + 1) ∧
      ((Y S).edgeSet \ G.edgeSet).ncard ≤ α * (Fintype.card V).choose 2)
    {j : Fin t → SimpleGraph V ⊕ (Finset V × SimpleGraph V)}
    (hj : ∀ i, j i ∈ certificates 𝒳 𝒮 Y n) :
    (1 / (ramseyBound t (Δ + 1)).choose 2 - t * α) * (Fintype.card V).choose 2 -
        t * n * Fintype.card V ≤
      ((Fintype.card V).choose 2 - (⨆ i, container Y (j i)).edgeSet.ncard : ℕ) := by
  rw [Nat.cast_sub (ncard_edgeSet_le_choose_two _)]
  grw [ncard_edgeSet_iSup_container_le hj]
  push_cast
  grw [ncard_edgeSet_iSup_le (Z := fun i ↦ core Y (j i)) (by simp) (by grind) hR hα
    fun i ↦ exists_le_cliqueFree_core h𝒳 hY (hj i)]
  linarith

/-- The sum of `x ^ S.edgeSet.ncard` over the fingerprints `S` of the certificates. -/
private lemma sum_certificates_le {m : ℕ} (h𝒮 : ∀ S ∈ 𝒮, S.edgeSet.ncard ≤ m) {x : ℝ}
    (hx : 0 ≤ x) :
    ∑ y ∈ certificates 𝒳 𝒮 Y n, x ^ (fingerprint y).edgeSet.ncard ≤
      #𝒳 + 2 ^ Fintype.card V *
        ∑ s ∈ range (m + 1), ((Fintype.card V).choose 2).choose s * x ^ s := by
  classical
  rw [certificates, sum_disjSum]
  simp only [fingerprint, Sum.elim_inl, edgeSet_bot, Set.ncard_empty, pow_zero, sum_const,
    nsmul_one, Sum.elim_inr]
  gcongr
  calc _ ≤ ∑ y ∈ (univ : Finset (Finset V)) ×ˢ
          ({S | S.edgeSet.ncard ≤ m} : Finset (SimpleGraph V)), x ^ (Prod.snd y).edgeSet.ncard := by
        refine sum_le_sum_of_subset_of_nonneg ?_ fun _ _ _ ↦ by positivity
        rintro ⟨U, S⟩ hy
        simp only [mem_filter, mem_univ, true_and, mem_product] at hy ⊢
        obtain ⟨-, hS, -⟩ := hy
        exact h𝒮 S hS
    _ = 2 ^ Fintype.card V * ∑ S : SimpleGraph V with S.edgeSet.ncard ≤ m,
          x ^ S.edgeSet.ncard := by
        simp [sum_product]
    _ ≤ _ := by grw [sum_pow_ncard_edgeSet_le m hx]

omit [DecidableEq V] in
/-- Union bound over the certificates of the colorings. Suppose that every graph `G ∉ B` has a
coloring with `t` colors whose color classes contain the graphs `S x` and lie in the graphs `X x`
for some `x ∈ J`, and that every union of `t` graphs `X x` misses at least `D` pairs. Then `G(V, p)`
lies in `B` with probability at least
`1 - (∑ x ∈ J, p ^ (S x).edgeSet.ncard) ^ t * exp (-(p * D))`. -/
private lemma one_sub_pow_mul_exp_le_binomialRandom_real {ι : Type*} {t : ℕ} (J : Finset ι)
    (p : I) {S X : ι → SimpleGraph V} (hSX : ∀ x ∈ J, S x ≤ X x) {D : ℝ}
    (hD : ∀ j : Fin t → ι, (∀ i, j i ∈ J) →
      D ≤ ((Fintype.card V).choose 2 - (⨆ i, X (j i)).edgeSet.ncard : ℕ))
    {B : Set (SimpleGraph V)}
    (hB : ∀ G ∉ B, ∃ χ : G.EdgeLabeling (Fin t),
      ∀ i, ∃ x ∈ J, S x ≤ χ.labelGraph i ∧ χ.labelGraph i ≤ X x) :
    1 - (∑ x ∈ J, (p : ℝ) ^ (S x).edgeSet.ncard) ^ t * exp (-(p * D)) ≤ G(V, p).real B := by
  classical
  have hp := nonneg p
  grw [← one_sub_sum_le_binomialRandom_real
    ({j ∈ Fintype.piFinset fun _ : Fin t ↦ J | Pairwise fun i i' ↦ Disjoint (S (j i)) (S (j i'))}) p
    (S := fun j ↦ ⨆ i, S (j i)) (X := fun j ↦ ⨆ i, X (j i))]
  · rw [sub_le_sub_iff_left, sum_pow', sum_mul]
    grw [← sum_le_sum_of_subset_of_nonneg (filter_subset
      (fun j : Fin t → ι ↦ Pairwise fun i i' ↦ Disjoint (S (j i)) (S (j i'))) _)]
    · apply sum_le_sum
      intro j hj
      obtain ⟨hJ, hdisj⟩ := mem_filter.1 hj
      rw [ncard_edgeSet_iSup_of_pairwise_disjoint hdisj, prod_pow_eq_pow_sum]
      gcongr
      grw [one_sub_pow_le_exp (le_one p)]
      gcongr
      exact hD j (Fintype.mem_piFinset.1 hJ)
    · intro j _ _
      positivity
  · intro j hj
    obtain ⟨hJ, -⟩ := mem_filter.1 hj
    gcongr with i
    exact hSX _ (Fintype.mem_piFinset.1 hJ i)
  · intro G hG
    obtain ⟨χ, hχ⟩ := hB G hG
    choose j hjJ hSj hjX using hχ
    refine ⟨j, mem_filter.2 ⟨Fintype.mem_piFinset.2 hjJ, fun i i' h ↦
      (χ.pairwise_disjoint_labelGraph h).mono (hSj i) (hSj i')⟩, ?_, ?_⟩
    · exact (iSup_mono hSj).trans χ.iSup_labelGraph.le
    · exact χ.iSup_labelGraph.ge.trans (iSup_mono hjX)

/-- Containers for the part of `H` outside its components that are cliques on `Δ + 1` vertices.
For every graph `H` on `Fin n` there is a family of at most
`exp (Containers.C Δ α * N ^ (2 - 1 / θ) * log N ^ 3)` graphs on `Fin N`, each `α`-close to having
no `(Δ + 1)`-clique, that contains every graph without a copy of that part of `H` if `H` has
maximum degree at most `Δ`. -/
private lemma exists_containers {Δ n N : ℕ} {α : ℝ} (hΔ : 2 ≤ Δ) (hα : 0 < α)
    (hN : Containers.C Δ α * n ≤ N) (H : SimpleGraph (Fin n)) :
    ∃ 𝒳 : Finset (SimpleGraph (Fin N)),
      #𝒳 ≤ exp (Containers.C Δ α * N ^ (2 - 1 / θ Δ) * log N ^ 3) ∧
      (∀ X ∈ 𝒳, ∃ X' ≤ X, X'.CliqueFree (Δ + 1) ∧
        (X.edgeSet \ X'.edgeSet).ncard ≤ α * (Fintype.card (Fin N)).choose 2) ∧
      ∀ [DecidableRel H.Adj], H.maxDegree ≤ Δ → ∀ G : SimpleGraph (Fin N),
        (H.induce ((H.smallRegularPart Δ Δ)ᶜ : Set (Fin n))).Free G → ∃ X ∈ 𝒳, G ≤ X := by
  classical
  by_cases hH : H.maxDegree ≤ Δ
  · have hdeg (x : Fin n) : H.degree x ≤ Δ := (H.degree_le_maxDegree x).trans hH
    have hdeg' (x : ↥((H.smallRegularPart Δ Δ)ᶜ : Set (Fin n))) :
        (H.induce ((H.smallRegularPart Δ Δ)ᶜ : Set (Fin n))).degree x ≤ Δ :=
      ((Embedding.induce _).toCopy.degree_le x).trans (hdeg _)
    have hcard : Containers.C Δ α * Fintype.card ↥((H.smallRegularPart Δ Δ)ᶜ : Set (Fin n)) ≤
        Fintype.card (Fin N) := by
      grw [Fintype.card_subtype_le, Fintype.card_fin, Fintype.card_fin, hN]
      exact zero_le_one.trans (Containers.one_le_C Δ α)
    obtain ⟨φ⟩ := nonempty_hom_top_of_degree_le hdeg'
    obtain ⟨𝒳, hcard, hcover, hclose⟩ := exists_containers_of_degree_le (by grind) hα
      (one_le_θ hΔ) hdeg' φ (card_filter_mem_edgeSet_induce_compl_le hΔ hdeg) hcard
    refine ⟨𝒳, by simpa using hcard, ?_, fun _ G hG ↦ hcover G (by convert hG)⟩
    intro X hX
    obtain ⟨X', hX', hfree, hX⟩ := hclose X hX
    exact ⟨X', hX', cliqueFree_iff_free_top_fin.2 hfree, hX⟩
  · exact ⟨∅, by simp [exp_nonneg], by simp, fun hH' ↦ (hH (by convert hH')).elim⟩

/-- The union of the families `𝒳 H` over the graphs `H` on `Fin n` with at most `k` edges has at
most `(n ^ 2 + 1) ^ k * b` graphs if every `𝒳 H` has at most `b` graphs. -/
private lemma card_biUnion_le_of_card_le {n N k : ℕ} {b : ℝ} [DecidableEq (SimpleGraph (Fin N))]
    {𝒳 : SimpleGraph (Fin n) → Finset (SimpleGraph (Fin N))} (h : ∀ H, #(𝒳 H) ≤ b) (hb : 0 ≤ b) :
    #(({H | H.edgeSet.ncard ≤ k} : Finset (SimpleGraph (Fin n))).biUnion 𝒳) ≤
      (n ^ 2 + 1) ^ k * b := by
  classical
  grw [card_biUnion_le]
  push_cast
  grw [sum_le_card_nsmul _ _ b, nsmul_eq_mul]
  · gcongr
    norm_cast
    rw [← Set.ncard_coe_finset, coe_filter_univ]
    simpa using ncard_setOf_ncard_edgeSet_le_le (V := Fin n) k
  · intro H _
    exact h H

/-- Union bound over the certificates. -/
private lemma one_sub_le_binomialRandom_real_of_certificates {Δ t n N : ℕ} (hΔ : 2 ≤ Δ)
    (ht : 2 ≤ t) (hR : ramseyBound t (Δ + 1) ≤ N) (p : I) {𝒳 : Finset (SimpleGraph (Fin N))}
    {𝒮 : Set (SimpleGraph (Fin N))} {Y : SimpleGraph (Fin N) → SimpleGraph (Fin N)}
    (h𝒳 : ∀ X ∈ 𝒳, ∃ X' ≤ X, X'.CliqueFree (Δ + 1) ∧
      (X.edgeSet \ X'.edgeSet).ncard ≤ α Δ t * (Fintype.card (Fin N)).choose 2)
    (hY : ∀ S ∈ 𝒮, ∃ G ≤ Y S, G.CliqueFree (Δ + 1) ∧
      ((Y S).edgeSet \ G.edgeSet).ncard ≤ α Δ t * (Fintype.card (Fin N)).choose 2)
    (h𝒳cover : ∀ (H : SimpleGraph (Fin n)) [DecidableRel H.Adj], H.maxDegree ≤ Δ →
      ∀ G : SimpleGraph (Fin N),
        (H.induce ((H.smallRegularPart Δ Δ)ᶜ : Set (Fin n))).Free G → ∃ X ∈ 𝒳, G ≤ X)
    (h𝒮 : ∀ G : SimpleGraph (Fin N), G.CliqueFree (Δ + 1) → ∃ S ∈ 𝒮, S ≤ G ∧ G ≤ Y S) :
    1 - (∑ x ∈ certificates 𝒳 𝒮 Y n, (p : ℝ) ^ (fingerprint x).edgeSet.ncard) ^ t *
        exp (-(p * (δ Δ t / 2 * N.choose 2 - t * n * N))) ≤
      (G(Fin N, p)).real {G | ∀ χ : G.EdgeLabeling (Fin t), ∃ i,
        ∀ (H : SimpleGraph (Fin n)) [DecidableRel H.Adj],
          H.maxDegree ≤ Δ → H ⊑ χ.labelGraph i} := by
  refine one_sub_pow_mul_exp_le_binomialRandom_real _ p (fun _ ↦ fingerprint_le_container) ?_ ?_
  · intro j hj
    grw [← le_choose_two_sub_ncard_edgeSet_iSup_container (α_pos Δ ht).le (by simpa using hR) h𝒳
      hY hj]
    rw [Fintype.card_fin, natCast_mul_α Δ ht]
    linarith [mul_le_mul_of_nonneg_right (δ_le Δ ht) (Nat.cast_nonneg (N.choose 2))]
  · intro G hG
    rw [Set.mem_ofPred_eq] at hG
    push Not at hG
    obtain ⟨χ, hχ⟩ := hG
    use χ
    intro i
    obtain ⟨H, _, hH, hHG⟩ := hχ i
    exact exists_mem_certificates (by grind) h𝒮 (h𝒳cover H hH) (not_nonempty_iff.2 hHG)

/-- Counting the certificates. The sum of `p ^ S.edgeSet.ncard` over the fingerprints `S` of the
certificates, raised to the `t`, times the probability bound `exp (-(p * D))` for each union of `t`
containers is at most `exp (-c * p * n ^ 2)`. -/
private lemma pow_mul_exp_le_of_certificates {Δ t n N : ℕ} (hΔ : 2 ≤ Δ) (ht : 2 ≤ t) (hn : 0 < n)
    (hN : C Δ t * n ≤ N) {p : I} (hp : C Δ t * N ^ (-2 / (Δ + 2) : ℝ) ≤ p)
    [DecidableEq (SimpleGraph (Fin N))] {𝒮 : Set (SimpleGraph (Fin N))}
    {Y : SimpleGraph (Fin N) → SimpleGraph (Fin N)}
    {𝒳 : SimpleGraph (Fin n) → Finset (SimpleGraph (Fin N))}
    (h𝒮 : ∀ S ∈ 𝒮, S.edgeSet.ncard ≤ CliqueContainers.C (Δ + 1) (α Δ t) *
      Fintype.card (Fin N) ^ (2 - 2 / ((Δ + 1 : ℕ) + 1) : ℝ))
    (h𝒳 : ∀ H, #(𝒳 H) ≤ exp (Containers.C Δ (α Δ t) * N ^ (2 - 1 / θ Δ) * log N ^ 3)) :
    (∑ x ∈ certificates (({H | H.edgeSet.ncard ≤ Δ * n} : Finset _).biUnion 𝒳) 𝒮 Y n,
        (p : ℝ) ^ (fingerprint x).edgeSet.ncard) ^ t *
      exp (-(p * (δ Δ t / 2 * N.choose 2 - t * n * N))) ≤ exp (-c Δ t * p * n ^ 2) := by
  have hm (S : SimpleGraph (Fin N)) (hS : S ∈ 𝒮) :
      S.edgeSet.ncard ≤ ⌊CliqueContainers.C (Δ + 1) (α Δ t) * N ^ (2 - 2 / (Δ + 2) : ℝ)⌋₊ := by
    refine Nat.le_floor ((h𝒮 S hS).trans_eq ?_)
    rw [Fintype.card_fin]
    push_cast
    ring_nf
  have := log_nonneg_eight_mul_div_δ Δ ht
  have hp₀ := nonneg p
  grw [sum_certificates_le hm hp₀, card_biUnion_le_of_card_le h𝒳 (exp_pos _).le, Fintype.card_fin,
    sum_range_choose_mul_pow_le _ _ hp₀ (div_pos (δ_pos Δ t) (by positivity)) (δ_div_le_one Δ ht),
    one_div_div, Nat.floor_le (mul_nonneg (CliqueContainers.C_pos (by grind) _).le (by positivity))]
  exact add_pow_mul_exp_le_exp hΔ ht hn hN hp₀ hp

/-- Theorem 1.2 of the paper. Let `Δ ≥ 2` and `t ≥ 2`. If `N ≥ ⌈C Δ t * n⌉₊` and
`p ≥ C Δ t * N ^ (-2 / (Δ + 2))`, then, with probability at least `1 - exp (-c Δ t * p * n ^ 2)`,
every coloring of the edges of `G(Fin N, p)` with `t` colors has a color class that contains a copy
of every graph on `Fin n` with maximum degree at most `Δ`. -/
lemma one_sub_exp_le_binomialRandom_real_of_maxDegree_le {Δ t n N : ℕ} (hΔ : 2 ≤ Δ)
    (ht : 2 ≤ t) (hN : ⌈C Δ t * n⌉₊ ≤ N) {p : I} (hp : C Δ t * N ^ (-2 / (Δ + 2) : ℝ) ≤ p) :
    1 - exp (-c Δ t * p * n ^ 2) ≤ (G(Fin N, p)).real {G | ∀ χ : G.EdgeLabeling (Fin t),
      ∃ i, ∀ (H : SimpleGraph (Fin n)) [DecidableRel H.Adj],
        H.maxDegree ≤ Δ → H ⊑ χ.labelGraph i} := by
  classical
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp
  have hCN : C Δ t * n ≤ N := (Nat.le_ceil _).trans (mod_cast hN)
  obtain ⟨hC, -⟩ := le_C Δ t
  obtain ⟨𝒮, Y, h𝒮card, h𝒮cover, h𝒮close⟩ :=
    exists_fingerprints_containers_cliqueFree_ncard_sdiff_le (V := Fin N) (Δ + 1) (α_pos Δ ht)
  choose 𝒳 h𝒳card h𝒳close h𝒳cover using exists_containers hΔ (α_pos Δ ht)
    ((mul_le_mul_of_nonneg_right hC (by positivity)).trans hCN)
  grw [← pow_mul_exp_le_of_certificates (Y := Y) hΔ ht hn hCN hp h𝒮card h𝒳card]
  refine one_sub_le_binomialRandom_real_of_certificates hΔ ht
    (ramseyBound_le_of_C_le (C_le_of_C_mul_le hn hCN)) p ?_ h𝒮close ?_ h𝒮cover
  · intro X hX
    obtain ⟨H, -, hX⟩ := mem_biUnion.1 hX
    exact h𝒳close H X hX
  · intro H _ hH G hG
    obtain ⟨X, hX, hGX⟩ := h𝒳cover H hH G hG
    refine ⟨X, mem_biUnion.2 ⟨H, ?_, hX⟩, hGX⟩
    simpa using ncard_edgeSet_le_of_maxDegree_le hH

end SimpleGraph
