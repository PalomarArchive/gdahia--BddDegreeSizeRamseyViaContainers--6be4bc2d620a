/-
Copyright (c) 2026 Gabriel Dahia. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Gabriel Dahia
-/
module

public import Mathlib.Probability.Combinatorics.BinomialRandomGraph.Defs
import Mathlib.Algebra.BigOperators.Group.Finset.Powerset
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Combinatorics.SimpleGraph.Finite
import Mathlib.Tactic.Lemma
import Mathlib.Tactic.TypeStar

/-!
# Random subsets and binomial random graphs

The `p`-random subset of a finite set `A` takes the value `s ⊆ A` with probability
`p ^ #s * (1 - p) ^ (#A - #s)`. This file bounds the tails of its size (Chernoff's inequalities in
the form used in the paper) and computes the probability that the binomial random graph `G(V, p)`
lies between two graphs.

## Main statements

* `BddDegreeSizeRamseyViaContainers.sum_powerset_filter_card_le_le`: the lower tail
  `P(#s ≤ a) ≤ 2 ^ a * exp (-(p * #A) / 2)`.
* `BddDegreeSizeRamseyViaContainers.sum_powerset_filter_le_card_le`: the upper tail
  `P(b ≤ #s) ≤ exp (2 * p * #A - b)`.
* `BddDegreeSizeRamseyViaContainers.sum_powerset_filter_inter`: the intersection of the
  `p`-random subset of `A` with `B ⊆ A` is the `p`-random subset of `B`.
* `SimpleGraph.binomialRandom_real_setOf_le`: `G(V, p)` contains `S` with probability `p ^ e(S)`.
* `SimpleGraph.one_sub_sum_le_binomialRandom_real`: the union bound over the events that
  `G(V, p)` lies between `S i ≤ X i`, each of probability `p ^ e(S i) * (1 - p) ^ (N.choose 2 -
  e(X i))`.
-/

public section

open Finset Real unitInterval MeasureTheory
open scoped SimpleGraph

namespace BddDegreeSizeRamseyViaContainers

variable {ι : Type*}

/-- The probabilities of the values of the `p`-random subset of `A` sum to one. -/
lemma sum_powerset_pow_mul_pow (A : Finset ι) (p : ℝ) :
    ∑ s ∈ A.powerset, p ^ #s * (1 - p) ^ (#A - #s) = 1 := by
  simp [sum_pow_mul_eq_add_pow]

/-- The lower tail of the size of the `p`-random subset of `A`. -/
lemma sum_powerset_filter_card_le_le (A : Finset ι) {p : ℝ} (hp₀ : 0 ≤ p) (hp₁ : p ≤ 1)
    (a : ℝ) :
    ∑ s ∈ A.powerset with #s ≤ a, p ^ #s * (1 - p) ^ (#A - #s) ≤
      2 ^ a * exp (-(p * #A) / 2) := by
  have h₁ := sub_nonneg.2 hp₁
  calc ∑ s ∈ A.powerset with #s ≤ a, p ^ #s * (1 - p) ^ (#A - #s)
      ≤ ∑ s ∈ A.powerset with #s ≤ a, 2 ^ a * ((p / 2) ^ #s * (1 - p) ^ (#A - #s)) := by
        apply sum_le_sum
        intro s hs
        obtain ⟨-, hs⟩ := mem_filter.1 hs
        rw [← mul_assoc]
        gcongr
        calc p ^ #s = 2 ^ (#s : ℝ) * (p / 2) ^ #s := by rw [rpow_natCast, div_pow]; field_simp
          _ ≤ 2 ^ a * (p / 2) ^ #s := by gcongr; exact one_le_two
    _ ≤ ∑ s ∈ A.powerset, 2 ^ a * ((p / 2) ^ #s * (1 - p) ^ (#A - #s)) := by
        gcongr
        exact filter_subset _ _
    _ = 2 ^ a * (1 - p / 2) ^ #A := by rw [← mul_sum, sum_pow_mul_eq_add_pow]; ring_nf
    _ ≤ 2 ^ a * exp (-(p / 2)) ^ #A := by
        gcongr
        · linarith
        · exact one_sub_le_exp_neg _
    _ = 2 ^ a * exp (-(p * #A) / 2) := by rw [← exp_natCast_mul]; ring_nf

/-- The upper tail of the size of the `p`-random subset of `A`. -/
lemma sum_powerset_filter_le_card_le (A : Finset ι) {p : ℝ} (hp₀ : 0 ≤ p) (hp₁ : p ≤ 1)
    (b : ℝ) :
    ∑ s ∈ A.powerset with b ≤ #s, p ^ #s * (1 - p) ^ (#A - #s) ≤ exp (2 * p * #A - b) := by
  have h₁ := sub_nonneg.2 hp₁
  calc ∑ s ∈ A.powerset with b ≤ #s, p ^ #s * (1 - p) ^ (#A - #s)
      ≤ ∑ s ∈ A.powerset with b ≤ #s,
          exp (-b) * ((exp 1 * p) ^ #s * (1 - p) ^ (#A - #s)) := by
        apply sum_le_sum
        intro s hs
        rw [mem_filter] at hs
        rw [mul_pow, ← exp_natCast_mul, mul_one, ← mul_assoc, ← mul_assoc, ← exp_add,
          mul_assoc]
        exact le_mul_of_one_le_left (by positivity) (one_le_exp (by linarith))
    _ ≤ ∑ s ∈ A.powerset, exp (-b) * ((exp 1 * p) ^ #s * (1 - p) ^ (#A - #s)) := by
        gcongr
        exact filter_subset _ _
    _ = exp (-b) * (exp 1 * p + (1 - p)) ^ #A := by rw [← mul_sum, sum_pow_mul_eq_add_pow]
    _ ≤ exp (-b) * exp (2 * p) ^ #A := by
        gcongr
        grw [← add_one_le_exp]
        nlinarith [exp_one_lt_d9]
    _ = exp (2 * p * #A - b) := by rw [← exp_natCast_mul, ← exp_add]; ring_nf

variable [DecidableEq ι]

/-- The intersection of the `p`-random subset of `B ∪ C` with `B` is the `p`-random subset of `B`
when `B` and `C` are disjoint. -/
private lemma sum_powerset_union_filter_inter {B C : Finset ι} (hBC : Disjoint B C)
    (P : Finset ι → Prop) [DecidablePred P] (p : ℝ) :
    ∑ s ∈ (B ∪ C).powerset with P (s ∩ B), p ^ #s * (1 - p) ^ (#(B ∪ C) - #s) =
      ∑ s ∈ B.powerset with P s, p ^ #s * (1 - p) ^ (#B - #s) := by
  induction C using Finset.induction_on with
  | empty =>
    rw [union_empty, filter_congr fun s hs ↦ by rw [inter_eq_left.2 (mem_powerset.1 hs)]]
  | insert a C ha ih =>
    obtain ⟨haB, hBC⟩ := disjoint_insert_right.1 hBC
    have ha' : a ∉ B ∪ C := by grind
    rw [union_insert, ← ih hBC, sum_filter, sum_filter, sum_powerset_insert ha',
      ← sum_add_distrib]
    congr! 1 with s hs
    rw [mem_powerset] at hs
    rw [insert_inter_of_notMem haB, card_insert_of_notMem ha',
      card_insert_of_notMem fun h ↦ ha' (hs h), Nat.add_sub_add_right,
      Nat.sub_add_comm (card_le_card hs)]
    grind

/-- The intersection of the `p`-random subset of `A` with `B ⊆ A` is the `p`-random subset of
`B`. -/
lemma sum_powerset_filter_inter {A B : Finset ι} (hBA : B ⊆ A) (P : Finset ι → Prop)
    [DecidablePred P] (p : ℝ) :
    ∑ s ∈ A.powerset with P (s ∩ B), p ^ #s * (1 - p) ^ (#A - #s) =
      ∑ s ∈ B.powerset with P s, p ^ #s * (1 - p) ^ (#B - #s) := by
  rw [← union_sdiff_of_subset hBA]
  exact sum_powerset_union_filter_inter disjoint_sdiff P p

end BddDegreeSizeRamseyViaContainers

namespace SimpleGraph

/-- Singletons of simple graphs on a countable vertex type are measurable. -/
instance measurableSingletonClass {V : Type*} [Countable V] :
    MeasurableSingletonClass (SimpleGraph V) where
  measurableSet_singleton G := by
    rw [← adj_injective.preimage_image {G}, Set.image_singleton]
    exact measurable_adj (measurableSet_singleton _)

variable {V : Type*} [Fintype V]

/-- The binomial random graph `G(V, p)` equals `G` with probability
`p ^ e(G) * (1 - p) ^ (N.choose 2 - e(G))`. -/
private lemma binomialRandom_real_singleton (p : I) (G : SimpleGraph V)
    [DecidableRel G.Adj] :
    G(V, p).real {G} =
      (p : ℝ) ^ #G.edgeFinset * (1 - p) ^ ((Fintype.card V).choose 2 - #G.edgeFinset) := by
  simp [measureReal_def, Nat.card_eq_fintype_card, ← coe_edgeFinset]

/-- The binomial random graph `G(V, p)` contains `S` and is contained in `X ≥ S` with probability
`p ^ e(S) * (1 - p) ^ (N.choose 2 - e(X))`. -/
private lemma binomialRandom_real_setOf_le_and_le (p : I) {S X : SimpleGraph V} (hSX : S ≤ X) :
    G(V, p).real {G | S ≤ G ∧ G ≤ X} =
      (p : ℝ) ^ S.edgeSet.ncard * (1 - p) ^ ((Fintype.card V).choose 2 - X.edgeSet.ncard) := by
  classical
  simp only [← coe_edgeFinset, Set.ncard_coe_finset]
  rw [← Set.coe_toFinset {G | S ≤ G ∧ G ≤ X}, ← sum_measureReal_singleton]
  simp only [binomialRandom_real_singleton]
  rw [sum_nbij' (fun G ↦ G.edgeFinset) (fun s ↦ fromEdgeSet ↑s)
    (t := X.edgeFinset.powerset.filter fun s ↦ s ∩ S.edgeFinset = S.edgeFinset)
    (g := fun s ↦ (p : ℝ) ^ #s * (1 - p) ^ ((Fintype.card V).choose 2 - #s))]
  · calc _ = ∑ s ∈ X.edgeFinset.powerset with s ∩ S.edgeFinset = S.edgeFinset,
          (1 - p : ℝ) ^ ((Fintype.card V).choose 2 - #X.edgeFinset) *
            (p ^ #s * (1 - p) ^ (#X.edgeFinset - #s)) := by
          congr! 1 with s hs
          obtain ⟨hsX, -⟩ := mem_filter.1 hs
          rw [mul_left_comm, ← pow_add,
            Nat.sub_add_sub_cancel X.card_edgeFinset_le_card_choose_two
              (card_le_card (mem_powerset.1 hsX))]
      _ = _ := by
          rw [← mul_sum, BddDegreeSizeRamseyViaContainers.sum_powerset_filter_inter
            (edgeFinset_mono hSX) (· = S.edgeFinset)]
          simp [filter_eq', mul_comm]
  · intro G hG
    obtain ⟨hSG, hGX⟩ := Set.mem_toFinset.1 hG
    simp [edgeFinset_mono hGX, hSG]
  · intro s hs
    rw [mem_filter, mem_powerset] at hs
    obtain ⟨hsX, hSs⟩ := hs
    simp only [Set.mem_toFinset, Set.mem_ofPred_eq, le_fromEdgeSet_iff, fromEdgeSet_le]
    constructor
    · rw [← coe_edgeFinset, ← hSs]
      exact coe_subset.2 inter_subset_left
    · grw [Set.sdiff_subset, ← coe_edgeFinset]
      exact coe_subset.2 hsX
  · simp
  · intro s hs
    rw [mem_filter, mem_powerset] at hs
    obtain ⟨hsX, -⟩ := hs
    ext e
    simpa using fun he ↦ X.not_isDiag_of_mem_edgeSet (mem_edgeFinset.1 (hsX he))
  · exact fun _ _ ↦ rfl

/-- **Union bound.** If every graph outside `B` lies between `S i` and `X i ≥ S i` for some
`i ∈ A`, then `G(V, p)` lies in `B` with probability at least
`1 - ∑ i ∈ A, p ^ e(S i) * (1 - p) ^ (N.choose 2 - e(X i))`. -/
lemma one_sub_sum_le_binomialRandom_real {κ : Type*} (A : Finset κ) (p : I)
    {S X : κ → SimpleGraph V} (hSX : ∀ i ∈ A, S i ≤ X i) {B : Set (SimpleGraph V)}
    (hB : ∀ G ∉ B, ∃ i ∈ A, S i ≤ G ∧ G ≤ X i) :
    1 - ∑ i ∈ A, (p : ℝ) ^ (S i).edgeSet.ncard *
        (1 - p) ^ ((Fintype.card V).choose 2 - (X i).edgeSet.ncard) ≤ G(V, p).real B := by
  rw [sub_le_iff_le_add]
  calc 1 = G(V, p).real (B ∪ Bᶜ) := by simp
    _ ≤ G(V, p).real B + G(V, p).real Bᶜ := measureReal_union_le _ _
    _ ≤ G(V, p).real B + G(V, p).real (⋃ i ∈ A, {G | S i ≤ G ∧ G ≤ X i}) := by
        gcongr
        · exact measure_ne_top _ _
        intro G hG
        obtain ⟨i, hi, hG⟩ := hB G hG
        exact Set.mem_biUnion hi hG
    _ ≤ G(V, p).real B + ∑ i ∈ A, G(V, p).real {G | S i ≤ G ∧ G ≤ X i} := by
        grw [measureReal_biUnion_finset_le]
    _ = _ := by
        congr! 2 with i hi
        exact binomialRandom_real_setOf_le_and_le p (hSX i hi)

omit [Fintype V] in
/-- The binomial random graph `G(V, p)` contains `S` with probability `p ^ e(S)`. -/
lemma binomialRandom_real_setOf_le [Finite V] (p : I) (S : SimpleGraph V) :
    G(V, p).real {G | S ≤ G} = (p : ℝ) ^ S.edgeSet.ncard := by
  classical
  have := Fintype.ofFinite V
  have := binomialRandom_real_setOf_le_and_le p (le_top : S ≤ ⊤)
  simp only [le_top, and_true] at this
  rw [this, ← coe_edgeFinset, Set.ncard_coe_finset, ← coe_edgeFinset, Set.ncard_coe_finset,
    card_edgeFinset_top_eq_card_choose_two]
  simp

end SimpleGraph
