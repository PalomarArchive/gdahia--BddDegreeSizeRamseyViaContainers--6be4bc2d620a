/-
Copyright (c) 2026 Gabriel Dahia. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Gabriel Dahia
-/
module

public import BddDegreeSizeRamseyViaContainers.Basic
public import Mathlib.Combinatorics.SimpleGraph.Clique
import BddDegreeSizeRamseyViaContainers.SimpleGraph.CliqueHypergraph
import HypergraphContainers.CoverFromInterpolating
import HypergraphRemovalLemma.SimpleGraph
import Mathlib.Data.Nat.Choose.Cast
import Mathlib.Tactic.Lemma
import Mathlib.Tactic.TypeStar

/-!
# Containers that are close to having no `d`-clique

This file proves that the graphs without `d`-cliques on a set of `N` vertices have containers that
are `α * N.choose 2`-close to having no `d`-clique, with fingerprints of at most
`CliqueContainers.C d α * N ^ (2 - 2 / (d + 1))` edges.

The proof applies the cover container lemma of Campos and Samotij to the hypergraph of
`d`-cliques with `p = d ^ d * A / N ^ (2 / (d + 1))`, where `A` is the bound of the graph removal
lemma for `ε = α / 4`. The cover of the cliques of a container `C` then shows that `C` has at most
`N ^ d / A` labeled copies of the complete graph on `Fin d`, and the graph removal lemma removes
them with at most `α / 4 * N ^ 2` edges. When `N ^ (2 / (d + 1))` is at most
`8 * (d.choose 2) ^ 2 * d ^ d * A`, every graph without `d`-cliques is its own fingerprint and
container.

The constant `CliqueContainers.C d α` of the bound on the fingerprints, the constant `C` of
Theorem 5.4 of the paper, is defined in `BddDegreeSizeRamseyViaContainers.Basic`.

## Main statements

* `SimpleGraph.exists_fingerprints_containers_cliqueFree_ncard_sdiff_le`: containers for the graphs
  without `d`-cliques that are close to having no `d`-clique.
-/

public section

open Hypergraph

namespace BddDegreeSizeRamseyViaContainers.CliqueContainers

/-- `0 ≤ C d α`. -/
private lemma C_nonneg (d : ℕ) (α : ℝ) : 0 ≤ C d α := by
  unfold C
  positivity

/-- The constant `C d α` is positive for `d ≥ 2`. -/
lemma C_pos {d : ℕ} (hd : 2 ≤ d) (α : ℝ) : 0 < C d α := by
  have hr : (0 : ℝ) < d.choose 2 := by exact_mod_cast Nat.choose_pos hd
  have hd₀ : (0 : ℝ) < d := by exact_mod_cast (by grind : 0 < d)
  have hA : (0 : ℝ) < ack (2 * d + 12) (d + ⌈4 / α⌉₊) := by exact_mod_cast ack_pos _ _
  unfold C
  positivity

end BddDegreeSizeRamseyViaContainers.CliqueContainers

namespace SimpleGraph

open BddDegreeSizeRamseyViaContainers

variable {V : Type*} {d : ℕ}

private lemma edgeSet_fromEdgeSet_of_subset {s : Set (Sym2 V)}
    (hs : s ⊆ (⊤ : SimpleGraph V).edgeSet) : (fromEdgeSet s).edgeSet = s := by
  rwa [edgeSet_fromEdgeSet, sdiff_eq_left, ← Set.subset_compl_iff_disjoint_right, ← edgeSet_top]

variable [Fintype V]

/-- A graph on `V` has at most `|V|.choose 2` edges. -/
private lemma ncard_edgeSet_le_choose_two (G : SimpleGraph V) :
    G.edgeSet.ncard ≤ (Fintype.card V).choose 2 := by
  classical
  rw [← coe_edgeFinset, Set.ncard_coe_finset]
  exact card_edgeFinset_le_card_choose_two

/-- `N.choose 2 ≤ N ^ (2 / (d + 1)) * N ^ (2 - 2 / (d + 1)) / 2`. -/
private lemma cast_choose_two_le (N d : ℕ) :
    N.choose 2 ≤ (N : ℝ) ^ (2 / (d + 1) : ℝ) * N ^ (2 - 2 / (d + 1) : ℝ) / 2 := by
  rw [← Real.rpow_add' (by positivity) (by norm_num), add_sub_cancel, Real.rpow_two,
    Nat.cast_choose_two]
  gcongr
  linarith

/-- Let `A` be the bound of the graph removal lemma for `ε = α / 4`, let `N = |V| ≥ 2` and let
`d ^ d * A ≤ p * N ^ (2 / (d + 1))`. If the `d`-cliques of a graph `C` on `V` are covered by a
hypergraph `G` on the edges of `C` with `G.weight p ≤ p * e(C)`, all of whose edges have at least
two elements, then removing at most `α * N.choose 2` edges from `C` leaves a graph without
`d`-cliques. -/
private lemma exists_le_cliqueFree_ncard_sdiff_le_of_covers {α p : ℝ} (hα : 0 < α) (hd : 2 ≤ d)
    (hV : 2 ≤ Fintype.card V)
    (hp : d ^ d * ack (2 * d + 12) (d + ⌈4 / α⌉₊) ≤ p * Fintype.card V ^ (2 / (d + 1) : ℝ))
    {C : SimpleGraph V} {G : Hypergraph (Sym2 V)} (hG : ∀ f ∈ E(G), 2 ≤ f.ncard)
    (hGC : V(G) ⊆ C.edgeSet) (hcov : G.Covers ((cliqueHypergraph V d).induce C.edgeSet))
    (hw : G.weight p ≤ p * C.edgeSet.ncard) :
    ∃ G' ≤ C, G'.CliqueFree d ∧ (C.edgeSet \ G'.edgeSet).ncard ≤ α * (Fintype.card V).choose 2 := by
  have hcount := labelledCopyCount_mul_le_of_covers (ack_pos _ _) hp hG hGC hcov hw
  grw [ncard_edgeSet_le_choose_two, Nat.choose_le_pow, ← pow_add, Nat.sub_add_cancel hd] at hcount
  obtain ⟨G', hG'C, hG'card, hG'⟩ := graph_removal
    (ε := α / 4) (by positivity) (completeGraph (Fin d)) C
    (by simpa [one_div_div, le_div_iff₀, ack_pos] using (Nat.cast_le (α := ℝ)).2 hcount)
  refine ⟨G', hG'C, cliqueFree_iff_free_top_fin.2 hG', ?_⟩
  grw [hG'card, Nat.cast_choose_two]
  nlinarith [mul_nonneg (mul_nonneg hα.le (Nat.cast_nonneg (Fintype.card V)))
    (sub_nonneg.2 (by exact_mod_cast hV : (2 : ℝ) ≤ Fintype.card V))]

/-- If `d ≥ 2`, `A > 0` and `8 * (d.choose 2) ^ 2 * d ^ d * A < N ^ (2 / (d + 1))`, where
`N = |V|`, then `N ≥ 2`. -/
private lemma two_le_card_of_lt {A : ℕ} (hd : 2 ≤ d) (hA : 0 < A)
    (hN : 8 * d.choose 2 ^ 2 * (d ^ d * A) < (Fintype.card V : ℝ) ^ (2 / (d + 1) : ℝ)) :
    2 ≤ Fintype.card V := by
  by_contra! h
  nlinarith [Real.rpow_le_one (Nat.cast_nonneg (Fintype.card V)) (Nat.cast_le_one.2 (by grind))
      (by positivity : (0 : ℝ) ≤ 2 / (d + 1)),
    (by exact_mod_cast Nat.choose_pos hd : (1 : ℝ) ≤ d.choose 2),
    (by exact_mod_cast Nat.mul_pos Nat.pow_self_pos hA : (1 : ℝ) ≤ d ^ d * A)]

/-- If `0 < r`, `0 < x` and `8 * r ^ 2 * b < x`, then `b / x ≤ 1 / (8 * r ^ 2)`. -/
private lemma div_le_one_div_of_mul_lt {r b x : ℝ} (hr : 0 < r) (hx : 0 < x)
    (h : 8 * r ^ 2 * b < x) : b / x ≤ 1 / (8 * r ^ 2) := by
  rw [div_le_div_iff₀ hx (by positivity)]
  linarith

/-- The case `N ^ (2 / (d + 1)) > 8 * (d.choose 2) ^ 2 * d ^ d * A` of
`exists_fingerprints_containers_cliqueFree_ncard_sdiff_le`, where `N = |V|` and `A` is the bound
of the graph removal lemma for `ε = α / 4`. -/
private lemma exists_fingerprints_containers_cliqueFree_ncard_sdiff_le_of_lt {α : ℝ}
    (hα : 0 < α) (hd : 2 ≤ d)
    (hN : 8 * d.choose 2 ^ 2 * (d ^ d * ack (2 * d + 12) (d + ⌈4 / α⌉₊)) <
      (Fintype.card V : ℝ) ^ (2 / (d + 1) : ℝ)) :
    ∃ (𝒮 : Set (SimpleGraph V)) (C : SimpleGraph V → SimpleGraph V),
      (∀ S ∈ 𝒮,
        S.edgeSet.ncard ≤ CliqueContainers.C d α * Fintype.card V ^ (2 - 2 / (d + 1) : ℝ)) ∧
      (∀ G : SimpleGraph V, G.CliqueFree d → ∃ S ∈ 𝒮, S ≤ G ∧ G ≤ C S) ∧
      ∀ S ∈ 𝒮, ∃ G ≤ C S, G.CliqueFree d ∧
        ((C S).edgeSet \ G.edgeSet).ncard ≤ α * (Fintype.card V).choose 2 := by
  have hA := ack_pos (2 * d + 12) (d + ⌈4 / α⌉₊)
  have hx₀ : 0 < (Fintype.card V : ℝ) ^ (2 / (d + 1) : ℝ) := lt_of_le_of_lt (by positivity) hN
  obtain ⟨F, hF⟩ := exists_containers_cover_two_le (Set.toFinite V(cliqueHypergraph V d))
    isUniform_cliqueHypergraph (by positivity)
    (div_le_one_div_of_mul_lt (Nat.cast_pos.2 (Nat.choose_pos hd)) hx₀ hN)
  refine ⟨fromEdgeSet '' F.fingerprints, fun S ↦ fromEdgeSet (F.container S.edgeSet), ?_, ?_, ?_⟩
  · rintro _ ⟨s, hs, rfl⟩
    obtain ⟨hcard, -⟩ := hF s hs
    rw [edgeSet_fromEdgeSet_of_subset (F.fingerprint_subset_vertexSet s hs)]
    grw [hcard, ncard_vertexSet_cliqueHypergraph, cast_choose_two_le (Fintype.card V) d]
    unfold CliqueContainers.C
    apply le_of_eq
    field_simp
    ring
  · intro G hG
    have hI := isIndep_cliqueHypergraph_iff.2 hG
    refine ⟨_, ⟨_, F.fingerprint_mem _ hI, rfl⟩, ?_, ?_⟩
    · grw [F.fingerprint_subset _ hI, fromEdgeSet_edgeSet]
    simpa [edgeSet_fromEdgeSet_of_subset
      (F.fingerprint_subset_vertexSet _ (F.fingerprint_mem _ hI))] using F.subset_container _ hI
  rintro _ ⟨s, hs, rfl⟩
  beta_reduce
  obtain ⟨-, G, hGV, hG₂, hcov, hw⟩ := hF s hs
  rw [edgeSet_fromEdgeSet_of_subset (F.fingerprint_subset_vertexSet s hs)]
  rw [← edgeSet_fromEdgeSet_of_subset (F.container_subset_vertexSet s hs)] at hGV hcov hw
  exact exists_le_cliqueFree_ncard_sdiff_le_of_covers hα hd (two_le_card_of_lt hd hA hN)
    (div_mul_cancel₀ _ hx₀.ne').ge hG₂ hGV.le hcov hw

/-- **Containers for graphs without `d`-cliques that are close to having no `d`-clique.** Let
`N = |V|` and `α > 0`. There are a family `𝒮` of graphs on `V` and a graph `C S` for every `S ∈ 𝒮`
such that every `S ∈ 𝒮` has at most `CliqueContainers.C d α * N ^ (2 - 2 / (d + 1))` edges, every
graph `G` on `V` without `d`-cliques satisfies `S ≤ G ≤ C S` for some `S ∈ 𝒮`, and for every
`S ∈ 𝒮`, removing at most `α * N.choose 2` edges from `C S` leaves a graph without `d`-cliques. -/
theorem exists_fingerprints_containers_cliqueFree_ncard_sdiff_le (d : ℕ) {α : ℝ} (hα : 0 < α) :
    ∃ (𝒮 : Set (SimpleGraph V)) (C : SimpleGraph V → SimpleGraph V),
      (∀ S ∈ 𝒮,
        S.edgeSet.ncard ≤ CliqueContainers.C d α * Fintype.card V ^ (2 - 2 / (d + 1) : ℝ)) ∧
      (∀ G : SimpleGraph V, G.CliqueFree d → ∃ S ∈ 𝒮, S ≤ G ∧ G ≤ C S) ∧
      ∀ S ∈ 𝒮, ∃ G ≤ C S, G.CliqueFree d ∧
        ((C S).edgeSet \ G.edgeSet).ncard ≤ α * (Fintype.card V).choose 2 := by
  by_cases h : 2 ≤ d ∧ 8 * d.choose 2 ^ 2 * (d ^ d * ack (2 * d + 12) (d + ⌈4 / α⌉₊)) <
      (Fintype.card V : ℝ) ^ (2 / (d + 1) : ℝ)
  · obtain ⟨hd, hN⟩ := h
    exact exists_fingerprints_containers_cliqueFree_ncard_sdiff_le_of_lt hα hd hN
  refine ⟨{S | S.CliqueFree d}, id, ?_, fun G hG ↦ ⟨G, hG, le_rfl, le_rfl⟩,
    fun S hS ↦ ⟨S, le_rfl, hS, by simpa using mul_nonneg hα.le (Nat.cast_nonneg _)⟩⟩
  intro S hS
  obtain hd | hN := Classical.not_and_iff_not_or_not.1 h
  · rw [cliqueFree_two.1 ((hS : S.CliqueFree d).mono (by grind)), edgeSet_bot, Set.ncard_empty,
      Nat.cast_zero]
    exact mul_nonneg (CliqueContainers.C_nonneg d α) (by positivity)
  grw [ncard_edgeSet_le_choose_two, cast_choose_two_le (Fintype.card V) d, not_lt.1 hN]
  unfold CliqueContainers.C
  apply le_of_eq
  ring

end SimpleGraph
