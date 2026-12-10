/-
Copyright (c) 2026 Gabriel Dahia. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Gabriel Dahia
-/
module

public import BddDegreeSizeRamseyViaContainers.Basic
public import Mathlib.Combinatorics.SimpleGraph.Clique
import Mathlib.Combinatorics.SimpleGraph.Extremal.Turan
import Mathlib.Data.Nat.Choose.Cast
import Mathlib.Data.Set.Card.Arithmetic
import Mathlib.Tactic.Lemma
import Mathlib.Tactic.TypeStar
import TauCeti.Combinatorics.Ramsey.UpperBound

/-!
# Unions of graphs without cliques

A union of at most `t ≥ 1` graphs without `k`-cliques has no clique on `ramseyBound t k` vertices,
by the multicolor Ramsey theorem. A graph without `r`-cliques misses at least a `1 / r.choose 2`
fraction of the pairs of vertices. Together they give Lemma 2.1 of the paper: a union of at most `t`
graphs, each of which becomes free of `k`-cliques after removing `α * N.choose 2` edges, has at most
`(1 - 1 / (ramseyBound t k).choose 2 + t * α) * N.choose 2` edges.

## Main definitions

* `BddDegreeSizeRamseyViaContainers.ramseyBound t k`: an upper bound on the `t`-color Ramsey number
  of the `k`-clique.

## Main statements

* `SimpleGraph.cliqueFree_iSup_of_cliqueFree`: a union of at most `t ≥ 1` graphs without `k`-cliques
  has no `ramseyBound t k`-clique.
* `SimpleGraph.ncard_edgeSet_iSup_le`: Lemma 2.1 of the paper.
-/

public section

namespace BddDegreeSizeRamseyViaContainers

private lemma two_le_ramseyBound {t k : ℕ} (ht : 1 ≤ t) (hk : 1 ≤ k) : 2 ≤ ramseyBound t k :=
  Nat.one_lt_pow (Nat.mul_ne_zero (by grind) (by grind)) (by grind)

open Finset TauCeti in
/-- The multicolor Ramsey number of `f` is at most `(Fintype.card K + 1) ^ ∑ k, f k`. -/
private lemma ramseyNumber_le_pow {K : Type*} [Fintype K] [Nonempty K] (f : K → ℕ) :
    ramseyNumber f ≤ (Fintype.card K + 1) ^ ∑ k, f k := by
  classical
  induction hS : ∑ k, f k using Nat.strong_induction_on generalizing f with
  | _ S ih =>
    by_cases h : ∃ k, f k ≤ 1
    · grw [ramseyNumber_le_one_iff.2 h]
      exact Nat.one_le_pow _ _ (by grind)
    push Not at h
    have hupd (k : K) : ∑ j, Function.update f k (f k - 1) j + 1 = S := by
      rw [sum_update_of_mem (mem_univ k), ← hS,
        sum_eq_add_sum_sdiff_singleton_of_mem (mem_univ k)]
      grind
    obtain ⟨S, rfl⟩ : ∃ S', S = S' + 1 := ⟨S - 1, by grind [hupd (Classical.arbitrary K)]⟩
    have hrec := ramseyNumber_add_card_le f h
    grw [sum_le_sum (g := fun _ ↦ (Fintype.card K + 1) ^ S), sum_const, card_univ,
      smul_eq_mul] at hrec
    · rw [pow_succ]
      nlinarith [Fintype.card_pos (α := K), Nat.one_le_pow S (Fintype.card K + 1) (by grind)]
    intro k _
    exact ih S (by grind) _ (Nat.add_right_cancel (hupd k))

open TauCeti in
/-- The `ι`-color Ramsey number of the `k`-clique is at most `ramseyBound t k` when
`Fintype.card ι ≤ t`. -/
private lemma ramseyNumber_le_ramseyBound {ι : Type*} [Fintype ι] [Nonempty ι]
    {t : ℕ} (hι : Fintype.card ι ≤ t) (k : ℕ) :
    ramseyNumber (fun _ : ι ↦ k) ≤ ramseyBound t k := by
  classical
  grw [ramseyNumber_le_pow, Finset.sum_const, Finset.card_univ, smul_eq_mul, ramseyBound, hι]
  gcongr <;> grind

end BddDegreeSizeRamseyViaContainers

namespace SimpleGraph

open BddDegreeSizeRamseyViaContainers

variable {V ι : Type*} [Fintype V] [Fintype ι]

open TauCeti in
omit [Fintype V] in
/-- A union of at most `t ≥ 1` graphs without `k`-cliques has no clique on `ramseyBound t k`
vertices. -/
lemma cliqueFree_iSup_of_cliqueFree {t k : ℕ} (ht : 1 ≤ t) (hι : Fintype.card ι ≤ t)
    (hk : 1 ≤ k) {G : ι → SimpleGraph V} (hG : ∀ i, (G i).CliqueFree k) :
    (⨆ i, G i).CliqueFree (ramseyBound t k) := by
  classical
  intro s hs
  cases isEmpty_or_nonempty ι
  · rw [iSup_of_empty] at hs
    exact cliqueFree_bot (two_le_ramseyBound ht hk) s hs
  let C : TopEdgeLabeling V ι := fun e ↦ Classical.epsilon fun i ↦ e.val ∈ (G i).edgeSet
  obtain ⟨i, u, hus, hu⟩ := (ramseyProp_iff_ramseyNumber_le.2
    (ramseyNumber_le_ramseyBound hι k)).exists_isNClique_subset C hs.card_eq.ge
  refine hG i u ⟨?_, hu.card_eq⟩
  intro x hx y hy hxy
  obtain ⟨H, rfl⟩ := (TopEdgeLabeling.labelGraph_adj x y).1 (hu.isClique hx hy hxy)
  exact Classical.epsilon_spec (p := fun i ↦ s(x, y) ∈ (G i).edgeSet)
    (by simpa using hs.isClique (hus hx) (hus hy) hxy)

open Finset in
/-- A graph on `N ≥ r` vertices without `r`-cliques has at most `(1 - 1 / r.choose 2) * N.choose 2`
edges. -/
private lemma ncard_edgeSet_le_of_cliqueFree {r : ℕ} (hr : 2 ≤ r) (hrV : r ≤ Fintype.card V)
    {G : SimpleGraph V} (hG : G.CliqueFree r) :
    G.edgeSet.ncard ≤ (1 - 1 / r.choose 2 : ℝ) * (Fintype.card V).choose 2 := by
  classical
  rw [← coe_edgeFinset, Set.ncard_coe_finset]
  obtain hrV | hrV := hrV.eq_or_lt
  · have hlt : #G.edgeFinset < (Fintype.card V).choose 2 := by
      rw [← card_edgeFinset_top_eq_card_choose_two]
      refine Finset.card_lt_card (edgeFinset_ssubset_edgeFinset.2 (lt_top_iff_ne_top.2 ?_))
      rintro rfl
      exact hG Finset.univ ⟨by simp, by simp [hrV]⟩
    rw [← hrV, sub_mul, one_div, inv_mul_cancel₀ (by simp [Nat.choose_eq_zero_iff]; grind),
      one_mul, le_sub_iff_add_le]
    exact_mod_cast hrV ▸ hlt
  obtain ⟨s, rfl⟩ : ∃ s, r = s + 2 := ⟨r - 2, by grind⟩
  have key : (2 * (s + 1) * #G.edgeFinset : ℝ) ≤ s * Fintype.card V ^ 2 := by
    norm_cast
    grw [hG.card_edgeFinset_le (r := s + 1), mul_turanNumber_le, Nat.add_sub_cancel]
  rw [Nat.cast_choose_two, Nat.cast_choose_two]
  push_cast
  rw [(by ring : (s : ℝ) + 2 - 1 = s + 1)]
  field_simp
  nlinarith [mul_le_mul_of_nonneg_left key (by positivity : (0 : ℝ) ≤ s + 2),
    mul_nonneg (mul_nonneg s.cast_nonneg (Fintype.card V).cast_nonneg)
      (sub_nonneg.2 (by exact_mod_cast hrV : (s + 3 : ℝ) ≤ Fintype.card V))]

/-- **Lemma 2.1.** A union of at most `t` graphs on `N ≥ ramseyBound t k` vertices, each of which
becomes free of `k`-cliques after removing at most `α * N.choose 2` edges, has at most
`(1 - 1 / (ramseyBound t k).choose 2 + t * α) * N.choose 2` edges. -/
lemma ncard_edgeSet_iSup_le {t k : ℕ} (hι : Fintype.card ι ≤ t) (hk : 1 ≤ k)
    (hV : ramseyBound t k ≤ Fintype.card V) {α : ℝ} (hα : 0 ≤ α) {Z : ι → SimpleGraph V}
    (hZ : ∀ i, ∃ Z' ≤ Z i, Z'.CliqueFree k ∧
      ((Z i).edgeSet \ Z'.edgeSet).ncard ≤ α * (Fintype.card V).choose 2) :
    (⨆ i, Z i).edgeSet.ncard ≤
      (1 - 1 / (ramseyBound t k).choose 2 + t * α : ℝ) * (Fintype.card V).choose 2 := by
  choose Z' hZ'le hZ'free hZ'card using hZ
  have hsub : (⨆ i, Z i).edgeSet ⊆
      (⨆ i, Z' i).edgeSet ∪ ⋃ i, ((Z i).edgeSet \ (Z' i).edgeSet) := by
    simp only [edgeSet_iSup, Set.iUnion_subset_iff]
    intro i e he
    grind [Set.mem_iUnion]
  have hfree : (⨆ i, Z' i).edgeSet.ncard ≤
      (1 - 1 / (ramseyBound t k).choose 2 : ℝ) * (Fintype.card V).choose 2 := by
    obtain rfl | ht := t.eq_zero_or_pos
    · have : IsEmpty ι := Fintype.card_eq_zero_iff.1 (by grind)
      simp [ramseyBound]
    · exact ncard_edgeSet_le_of_cliqueFree (two_le_ramseyBound ht hk) hV
        (cliqueFree_iSup_of_cliqueFree ht hι hk hZ'free)
  grw [Set.ncard_le_ncard hsub, Set.ncard_union_le, Set.ncard_iUnion_le_of_fintype]
  push_cast
  grw [hfree, Finset.sum_le_sum fun i _ ↦ hZ'card i, Finset.sum_const, Finset.card_univ,
    nsmul_eq_mul]
  nlinarith [mul_le_mul_of_nonneg_right (by exact_mod_cast hι : (Fintype.card ι : ℝ) ≤ t)
    (mul_nonneg hα ((Fintype.card V).choose 2).cast_nonneg)]

end SimpleGraph
