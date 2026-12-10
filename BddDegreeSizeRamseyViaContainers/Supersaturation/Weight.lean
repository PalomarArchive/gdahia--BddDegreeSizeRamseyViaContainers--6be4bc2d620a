/-
Copyright (c) 2026 Gabriel Dahia. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Gabriel Dahia
-/
module

public import BddDegreeSizeRamseyViaContainers.Basic
public import BddDegreeSizeRamseyViaContainers.SimpleGraph.CopyHypergraph
public import HypergraphContainers.Hypergraph.Weight
import BddDegreeSizeRamseyViaContainers.Supersaturation.Family
import Mathlib.Combinatorics.SimpleGraph.Connectivity.Finite
import Mathlib.Tactic.Lemma
import Mathlib.Tactic.TypeStar

/-!
# Supersaturation for covers of small weight

This file proves Lemma 4.1 of the paper. Let `Δ ≥ 1`, `α > 0` and `θ ≥ 1`. Let `H` be a graph of
maximum degree at most `Δ` with a homomorphism to `F`, every set `s` of at least three of whose
vertices spans at most `θ * (#s - 2) + 1` edges, and let `N = |V| ≥ CWeight Δ α * |U|`. Let
`q ≤ 1` with `CWeight Δ α / N ≤ q ^ θ`. If a hypergraph `𝒢` with nonempty edges covers the copies
of `H` in a graph `X` on `V` and has `q`-weight at most `deltaWeight Δ α * q * N ^ 2`, then `X` is
`α * N.choose 2`-close to `F`-free.

The proof applies the supersaturation lemma for families to the family of graphs whose edge sets
are edges of `𝒢` contained in a copy of `H`. Such a graph with `y` non-isolated vertices and `κ`
connected components has at most `κ + θ * (y - 2 * κ)` edges, so the weight bound shows that there
are at most `(N / CWeight Δ α) ^ (y - κ + 1)` of them.

## Main definitions

* `BddDegreeSizeRamseyViaContainers.Supersaturation.CWeight Δ α`: the constant `C` of Lemma 4.1.
* `BddDegreeSizeRamseyViaContainers.Supersaturation.deltaWeight Δ α`: the constant `δ` of
  Lemma 4.1.

## Main statements

* `SimpleGraph.not_deleteFar_of_covers_copyHypergraph`: Lemma 4.1 of the paper.
-/

public section

open Finset Hypergraph

namespace BddDegreeSizeRamseyViaContainers.Supersaturation

/-- The constant `δ = 1 / CWeight Δ α ^ 2` of Lemma 4.1. -/
@[expose]
noncomputable def deltaWeight (Δ : ℕ) (α : ℝ) : ℝ := 1 / CWeight Δ α ^ 2

lemma two_le_CWeight (Δ : ℕ) (α : ℝ) : 2 ≤ CWeight Δ α := by
  unfold CWeight
  linarith [le_max_left 1 (C Δ α)]

lemma deltaWeight_pos (Δ : ℕ) (α : ℝ) : 0 < deltaWeight Δ α := by
  have := two_le_CWeight Δ α
  unfold deltaWeight
  positivity

lemma deltaWeight_lt (Δ : ℕ) (α : ℝ) : deltaWeight Δ α < 1 / 2 := by
  have := two_le_CWeight Δ α
  unfold deltaWeight
  rw [div_lt_div_iff₀ (by positivity) (by norm_num)]
  nlinarith

variable {Δ : ℕ} {α : ℝ}

/-- The weight bound `δ * q * N ^ 2` of Lemma 4.1 is `q / x ^ 2` for `x = CWeight Δ α / N`. -/
private lemma deltaWeight_mul_mul_sq (Δ : ℕ) (α q N : ℝ) :
    deltaWeight Δ α * q * N ^ 2 = q / (CWeight Δ α / N) ^ 2 := by
  rw [deltaWeight, div_pow, div_div_eq_mul_div]
  ring

private lemma max_one_C_mul_le {n N : ℕ} (hN : CWeight Δ α * n ≤ N) :
    max 1 (C Δ α) * n ≤ N := by
  grw [← hN, CWeight]
  nlinarith [le_max_left 1 (C Δ α), (Nat.cast_nonneg n : (0 : ℝ) ≤ n)]

private lemma pos_of_CWeight_mul_le {n N : ℕ} (hn : 0 < n) (hN : CWeight Δ α * n ≤ N) : 0 < N := by
  have := two_le_CWeight Δ α
  exact_mod_cast (by positivity : (0 : ℝ) < CWeight Δ α * n).trans_le hN

/-- If `N ≥ CWeight Δ α * n`, then `n` is at most `⌊N / max 1 (C Δ α)⌋₊`, the number of vertices
for which the supersaturation lemma for families applies to `N` vertices. -/
private lemma le_floor_div_of_CWeight_mul_le {n N : ℕ} (hN : CWeight Δ α * n ≤ N) :
    n ≤ ⌊N / max 1 (C Δ α)⌋₊ :=
  Nat.le_floor ((le_div_iff₀ (by positivity)).2 (by linarith [max_one_C_mul_le hN]))

/-- The supersaturation lemma for families applies to `N` vertices and `⌊N / max 1 (C Δ α)⌋₊`. -/
private lemma C_mul_floor_div_le (N : ℕ) : C Δ α * ⌊N / max 1 (C Δ α)⌋₊ ≤ N := by
  grw [le_max_right 1 (C Δ α), Nat.floor_le (by positivity), mul_div_cancel₀ _ (by positivity)]

/-- If `0 < c ≤ N`, then `N / (2 * c) ≤ ⌊N / c⌋₊`. -/
private lemma div_two_mul_le_floor {c N : ℝ} (hc : 0 < c) (hcN : c ≤ N) :
    N / (2 * c) ≤ ⌊N / c⌋₊ := by
  have : (1 : ℝ) ≤ ⌊N / c⌋₊ := by
    exact_mod_cast (Nat.one_le_floor_iff _).2 ((one_le_div hc).2 hcN)
  rw [mul_comm, ← div_div]
  linarith [Nat.lt_floor_add_one (N / c)]

private lemma div_CWeight_le_floor {n N : ℕ} (hn : 0 < n) (hN : CWeight Δ α * n ≤ N) :
    N / CWeight Δ α ≤ ⌊N / max 1 (C Δ α)⌋₊ := by
  rw [CWeight]
  apply div_two_mul_le_floor (by positivity)
  nlinarith [max_one_C_mul_le hN, le_max_left 1 (C Δ α), (Nat.one_le_cast.2 hn : (1 : ℝ) ≤ n)]

end BddDegreeSizeRamseyViaContainers.Supersaturation

namespace SimpleGraph

open BddDegreeSizeRamseyViaContainers.Supersaturation

variable {U V W : Type*} {θ : ℝ}

/-! ### Edges and connected components -/

/-- The edges of `G.comap e` inside `s` correspond to the edges of `G` inside `s.map e`. -/
private lemma card_filter_sym2_comap (G : SimpleGraph V) [DecidableRel G.Adj] (e : W ↪ V)
    (s : Finset W) :
    #(s.sym2.filter (· ∈ (G.comap e).edgeSet)) = #((s.map e).sym2.filter (· ∈ G.edgeSet)) := by
  rw [sym2_map, filter_map, card_map]
  congr 1
  apply filter_congr
  intro z _
  induction z with | h a b
  simp

/-- A set `s` of vertices spans at most `#s.choose 2` edges. -/
private lemma card_filter_sym2_le_choose_two (G : SimpleGraph V) [DecidableRel G.Adj]
    (s : Finset V) : #(s.sym2.filter (· ∈ G.edgeSet)) ≤ (#s).choose 2 := by
  classical
  rw [← Sym2.card_image_offDiag]
  apply card_le_card
  intro z hz
  induction z with | h a b
  obtain ⟨hab, hadj⟩ := mem_filter.1 hz
  obtain ⟨ha, hb⟩ := mk_mem_sym2_iff.1 hab
  exact mem_image.2 ⟨(a, b), mem_offDiag.2 ⟨ha, hb, G.ne_of_adj hadj⟩, rfl⟩

/-- If `G ≤ H.map f`, then a set `s` spans at most as many edges of `G` as its preimage under `f`
spans edges of `H`. -/
private lemma card_filter_sym2_le_card_filter_sym2_preimage {H : SimpleGraph U}
    [DecidableRel H.Adj] {G : SimpleGraph V} [DecidableRel G.Adj] {f : U ↪ V} (hG : G ≤ H.map f)
    (s : Finset V) :
    #(s.sym2.filter (· ∈ G.edgeSet)) ≤
      #((s.preimage f f.injective.injOn).sym2.filter (· ∈ H.edgeSet)) := by
  rw [← card_map f.sym2Map]
  apply card_le_card
  intro z hz
  induction z with | h a b
  obtain ⟨hab, hadj⟩ := mem_filter.1 hz
  obtain ⟨ha, hb⟩ := mk_mem_sym2_iff.1 hab
  obtain ⟨a, b, hab', rfl, rfl⟩ := (map_adj _ _ _ _).1 (hG hadj)
  exact mem_map.2
    ⟨s(a, b), mem_filter.2 ⟨mk_mem_sym2_iff.2 ⟨mem_preimage.2 ha, mem_preimage.2 hb⟩, hab'⟩, rfl⟩

/-- If `G ≤ H.map f` and every set `s` of at least three vertices of `H` spans at most
`θ * (#s - 2) + 1` edges, then every set `s` of at least two vertices of `V` spans at most
`θ * (#s - 2) + 1` edges of `G`. -/
private lemma card_filter_sym2_le_of_le_map {H : SimpleGraph U} [DecidableRel H.Adj] (hθ : 0 ≤ θ)
    (hHθ : ∀ s : Finset U, 3 ≤ s.card →
      (s.sym2.filter (· ∈ H.edgeSet)).card ≤ θ * (s.card - 2) + 1)
    {G : SimpleGraph V} [DecidableRel G.Adj] {f : U ↪ V} (hG : G ≤ H.map f) {s : Finset V}
    (hs : 2 ≤ #s) : #(s.sym2.filter (· ∈ G.edgeSet)) ≤ θ * (#s - 2) + 1 := by
  classical
  grw [card_filter_sym2_le_card_filter_sym2_preimage hG]
  obtain ht | ht := le_or_gt 3 #(s.preimage f f.injective.injOn)
  · grw [hHθ _ ht, (card_preimage _ _ _).trans_le (card_filter_le _ _)]
  grw [card_filter_sym2_le_choose_two, Nat.choose_le_choose 2 (by grind : _ ≤ 2)]
  norm_num
  nlinarith [(Nat.ofNat_le_cast.2 hs : (2 : ℝ) ≤ #s)]

/-- Every connected component of a graph without isolated vertices has at least two vertices. -/
private lemma two_le_ncard_supp [Finite V] {G : SimpleGraph V} (hG : ∀ v, ∃ w, G.Adj v w)
    (c : G.ConnectedComponent) : 2 ≤ c.supp.ncard := by
  induction c using ConnectedComponent.ind with | h v
  obtain ⟨w, hw⟩ := hG v
  exact (Set.one_lt_ncard_iff (Set.toFinite _)).2
    ⟨v, w, rfl, ConnectedComponent.eq.2 hw.reachable.symm, hw.ne⟩

open Classical in
/-- Every edge of `G` lies inside a connected component of `G`. -/
private lemma card_edgeFinset_le_sum_card_filter_sym2 [Fintype V] (G : SimpleGraph V)
    [DecidableRel G.Adj] :
    #G.edgeFinset ≤ ∑ c : G.ConnectedComponent, #(c.supp.toFinset.sym2.filter (· ∈ G.edgeSet)) := by
  grw [← card_biUnion_le]
  apply card_le_card
  intro z hz
  induction z with | h a b
  have hadj := mem_edgeFinset.1 hz
  exact mem_biUnion.2 ⟨G.connectedComponentMk a, mem_univ _, mem_filter.2
    ⟨mk_mem_sym2_iff.2 ⟨by simp, by simpa using ConnectedComponent.eq.2 hadj.reachable.symm⟩,
      hadj⟩⟩

/-- A graph without isolated vertices in which every set `s` of at least two vertices spans at
most `θ * (#s - 2) + 1` edges has at most `κ + θ * (|V| - 2 * κ)` edges, where `κ` is its number of
connected components. -/
private lemma card_edgeFinset_le_of_forall_card_filter_sym2_le [Fintype V] {G : SimpleGraph V}
    [DecidableRel G.Adj] (hG : ∀ v, ∃ w, G.Adj v w)
    (hθ : ∀ s : Finset V, 2 ≤ #s → #(s.sym2.filter (· ∈ G.edgeSet)) ≤ θ * (#s - 2) + 1) :
    #G.edgeFinset ≤ Nat.card G.ConnectedComponent +
      θ * (Nat.card V - 2 * Nat.card G.ConnectedComponent) := by
  classical
  calc (#G.edgeFinset : ℝ)
      ≤ ∑ c : G.ConnectedComponent, (#(c.supp.toFinset.sym2.filter (· ∈ G.edgeSet)) : ℝ) := by
        exact_mod_cast card_edgeFinset_le_sum_card_filter_sym2 G
    _ ≤ ∑ c : G.ConnectedComponent, (θ * (c.supp.ncard - 2) + 1) := by
        apply sum_le_sum
        intro c _
        rw [Set.ncard_eq_toFinset_card']
        exact hθ _ ((two_le_ncard_supp hG c).trans_eq (Set.ncard_eq_toFinset_card' _))
    _ = _ := by
        rw [← G.sum_connectedComponent_ncard_supp, Nat.card_eq_fintype_card]
        simp only [sum_add_distrib, ← mul_sum, sum_sub_distrib, sum_const, card_univ,
          nsmul_eq_mul]
        push_cast
        ring

/-- A graph without isolated vertices has at most half as many connected components as
vertices. -/
private lemma two_mul_card_connectedComponent_le_card [Finite V] {G : SimpleGraph V}
    (hG : ∀ v, ∃ w, G.Adj v w) : 2 * Nat.card G.ConnectedComponent ≤ Nat.card V := by
  classical
  have := Fintype.ofFinite V
  rw [← G.sum_connectedComponent_ncard_supp, Nat.card_eq_fintype_card, mul_comm, ← smul_eq_mul,
    ← card_univ]
  exact card_nsmul_le_sum _ _ _ fun c _ ↦ two_le_ncard_supp hG c

/-- The graph `G` restricted to its support has no isolated vertices. -/
private lemma exists_adj_induce_support (G : SimpleGraph V) (v : G.support) :
    ∃ w, (G.induce G.support).Adj v w := by
  obtain ⟨w, hw⟩ := v.property
  exact ⟨⟨w, hw.right_mem_support⟩, hw⟩

/-- The graph `G` restricted to its support has as many edges as `G`. -/
private lemma ncard_edgeSet_induce_support (G : SimpleGraph V) :
    (G.induce G.support).edgeSet.ncard = G.edgeSet.ncard := by
  conv_rhs => rw [← spanningCoe_induce_support (G := G)]
  rw [spanningCoe, edgeSet_map,
    Set.ncard_image_of_injective _ (Function.Embedding.sym2Map _).injective]

/-- The graph `G` restricted to its support has at most half as many connected components as
non-isolated vertices. -/
private lemma two_mul_card_connectedComponent_induce_support_le [Finite V] (G : SimpleGraph V) :
    2 * Nat.card (G.induce G.support).ConnectedComponent ≤ G.support.ncard := by
  rw [← Nat.card_coe_set_eq]
  exact two_mul_card_connectedComponent_le_card (exists_adj_induce_support G)

/-- Let `H` be a graph every set `s` of at least three of whose vertices spans at most
`θ * (#s - 2) + 1` edges. A graph `G ≤ H.map f` with `y` non-isolated vertices and `κ` connected
components on them has at most `κ + θ * (y - 2 * κ)` edges. -/
private lemma ncard_edgeSet_le_of_le_map [Finite V] {H : SimpleGraph U} [DecidableRel H.Adj]
    (hθ : 0 ≤ θ)
    (hHθ : ∀ s : Finset U, 3 ≤ s.card →
      (s.sym2.filter (· ∈ H.edgeSet)).card ≤ θ * (s.card - 2) + 1)
    {G : SimpleGraph V} {f : U ↪ V} (hG : G ≤ H.map f) :
    G.edgeSet.ncard ≤ Nat.card (G.induce G.support).ConnectedComponent +
      θ * (G.support.ncard - 2 * Nat.card (G.induce G.support).ConnectedComponent) := by
  classical
  have := Fintype.ofFinite V
  rw [← ncard_edgeSet_induce_support, ← coe_edgeFinset, Set.ncard_coe_finset,
    ← Nat.card_coe_set_eq]
  refine card_edgeFinset_le_of_forall_card_filter_sym2_le (exists_adj_induce_support G) ?_
  intro s hs
  rw [card_filter_sym2_comap]
  simpa using card_filter_sym2_le_of_le_map hθ hHθ hG
    (s := s.map (Function.Embedding.subtype _)) (by simpa using hs)

/-- A family of graphs with `y` non-isolated vertices and `κ` connected components on them is
empty if `y < 2 * κ`. -/
private lemma setOf_eq_empty_of_lt_two_mul [Finite V] (𝓕 : Set (SimpleGraph V)) {y κ : ℕ}
    (h : y < 2 * κ) :
    {G ∈ 𝓕 | G.support.ncard = y ∧ Nat.card (G.induce G.support).ConnectedComponent = κ} = ∅ := by
  apply Set.eq_empty_of_forall_notMem
  rintro G ⟨-, rfl, rfl⟩
  exact h.not_ge (two_mul_card_connectedComponent_induce_support_le G)

/-! ### The weight bound -/

/-- If `0 < q ≤ 1`, `0 ≤ x ≤ q ^ θ`, `2 * κ ≤ y` and `m ≤ κ + θ * (y - 2 * κ)`, then
`q ^ κ * x ^ (y - 2 * κ) ≤ q ^ m`. -/
private lemma pow_mul_pow_le_pow {q x : ℝ} {m κ y : ℕ} (hq₀ : 0 < q) (hq₁ : q ≤ 1) (hx : 0 ≤ x)
    (hxq : x ≤ q ^ θ) (hy : 2 * κ ≤ y) (hm : m ≤ κ + θ * (y - 2 * κ)) :
    q ^ κ * x ^ (y - 2 * κ) ≤ q ^ m := by
  calc q ^ κ * x ^ (y - 2 * κ) ≤ q ^ (κ : ℝ) * (q ^ θ) ^ ((y - 2 * κ : ℕ) : ℝ) := by
        rw [Real.rpow_natCast, Real.rpow_natCast]
        gcongr
    _ = q ^ ((κ : ℝ) + θ * ((y - 2 * κ : ℕ) : ℝ)) := by
        rw [← Real.rpow_mul hq₀.le, Real.rpow_add hq₀]
    _ ≤ q ^ (m : ℝ) := by
        apply Real.rpow_le_rpow_of_exponent_ge hq₀ hq₁
        push_cast [hy]
        linarith
    _ = q ^ m := Real.rpow_natCast q m

/-- If `0 < x ≤ q`, `1 ≤ κ`, `2 * κ ≤ y` and `k * (q ^ κ * x ^ (y - 2 * κ)) ≤ q / x ^ 2`, then
`k ≤ (1 / x) ^ (y - κ + 1)`. -/
private lemma le_one_div_pow_of_mul_le {q x k : ℝ} {κ y : ℕ} (hx : 0 < x) (hxq : x ≤ q)
    (hk : 0 ≤ k) (hκ : 1 ≤ κ) (hy : 2 * κ ≤ y) (h : k * (q ^ κ * x ^ (y - 2 * κ)) ≤ q / x ^ 2) :
    k ≤ (1 / x) ^ (y - κ + 1) := by
  have hq : 0 < q := hx.trans_le hxq
  rw [div_pow, one_pow, le_div_iff₀ (by positivity),
    (by grind : y - κ + 1 = y - 2 * κ + (κ - 1) + 2), pow_add, pow_add]
  rw [le_div_iff₀ (by positivity), ← pow_sub_one_mul (by grind : κ ≠ 0)] at h
  calc k * (x ^ (y - 2 * κ) * x ^ (κ - 1) * x ^ 2)
      ≤ k * (x ^ (y - 2 * κ) * q ^ (κ - 1) * x ^ 2) := by gcongr
    _ ≤ 1 := by
      refine le_of_mul_le_mul_right ?_ hq
      linarith [(by ring : k * (x ^ (y - 2 * κ) * q ^ (κ - 1) * x ^ 2) * q =
        k * (q ^ (κ - 1) * q * x ^ (y - 2 * κ)) * x ^ 2)]

/-- If every graph `G` of a family `T` has its edge set in `𝒢` and satisfies
`b ≤ q ^ e(G)`, then `#T * b` is at most the `q`-weight of `𝒢`. -/
private lemma ncard_mul_le_weight [Finite V] {𝒢 : Hypergraph (Sym2 V)} {T : Set (SimpleGraph V)}
    {q b : ℝ} (hq : 0 ≤ q) (hT : ∀ G ∈ T, G.edgeSet ∈ E(𝒢))
    (hb : ∀ G ∈ T, b ≤ q ^ G.edgeSet.ncard) : T.ncard * b ≤ 𝒢.weight q := by
  have hE : E(𝒢).Finite := Set.toFinite _
  have hT' : (edgeSet '' T).Finite := Set.toFinite _
  rw [← Set.ncard_image_of_injective T edgeSet_injective, weight,
    finsum_mem_eq_finite_toFinset_sum _ hE, Set.ncard_eq_toFinset_card _ hT', ← nsmul_eq_mul]
  grw [card_nsmul_le_sum _ (fun e : Set (Sym2 V) ↦ q ^ e.ncard) b ?_]
  · refine sum_le_sum_of_subset_of_nonneg ?_ fun _ _ _ ↦ by positivity
    intro e he
    obtain ⟨G, hG, rfl⟩ := hT'.mem_toFinset.1 he
    exact hE.mem_toFinset.2 (hT G hG)
  intro e he
  obtain ⟨G, hG, rfl⟩ := hT'.mem_toFinset.1 he
  exact hb G hG

/-- The graphs on `V` whose edge sets are edges of `𝒢` contained in a copy of `H`. -/
private def coverGraphs (H : SimpleGraph U) (𝒢 : Hypergraph (Sym2 V)) : Set (SimpleGraph V) :=
  {G | G.edgeSet ∈ E(𝒢) ∧ ∃ f : U ↪ V, G ≤ H.map f}

/-- If the edges of `𝒢` are nonempty, then `coverGraphs H 𝒢` does not contain the empty graph. -/
private lemma bot_notMem_coverGraphs {H : SimpleGraph U} {𝒢 : Hypergraph (Sym2 V)}
    (h𝒢 : ∀ e ∈ E(𝒢), e.Nonempty) : ⊥ ∉ coverGraphs H 𝒢 := by
  rintro ⟨h, -⟩
  simpa using h𝒢 _ h

/-- If `𝒢` covers the copies of `H` in `X`, then every copy of `H` in `X` contains a graph of
`coverGraphs H 𝒢`. -/
private lemma exists_mem_coverGraphs_le_map {H : SimpleGraph U} {𝒢 : Hypergraph (Sym2 V)}
    {X : SimpleGraph V} (hcov : 𝒢.Covers ((copyHypergraph H V).induce X.edgeSet))
    (f : H.Copy X) : ∃ G ∈ coverGraphs H 𝒢, G ≤ H.map f := by
  obtain ⟨Y, hY, hYf⟩ := hcov _ (mem_edgeSet_induce_copyHypergraph f)
  have hYe := edgeSet_fromEdgeSet_eq_of_subset hYf
  have hle : fromEdgeSet Y ≤ H.map f := by rwa [← edgeSet_subset_edgeSet, hYe]
  exact ⟨fromEdgeSet Y, ⟨by rwa [hYe], f.toEmbedding, hle⟩, hle⟩

/-- If `0 < q ≤ 1` and `0 ≤ x ≤ q ^ θ`, then the graphs of `coverGraphs H 𝒢` with `y` non-isolated
vertices and `κ` connected components on them, counted with weight `q ^ κ * x ^ (y - 2 * κ)`, have
total weight at most the `q`-weight of `𝒢`. -/
private lemma ncard_mul_le_weight_coverGraphs [Finite V] {H : SimpleGraph U} [DecidableRel H.Adj]
    (hθ : 0 ≤ θ)
    (hHθ : ∀ s : Finset U, 3 ≤ s.card →
      (s.sym2.filter (· ∈ H.edgeSet)).card ≤ θ * (s.card - 2) + 1)
    {q x : ℝ} (hq₀ : 0 < q) (hq₁ : q ≤ 1) (hx : 0 ≤ x) (hxq : x ≤ q ^ θ)
    (𝒢 : Hypergraph (Sym2 V)) (y κ : ℕ) :
    {G ∈ coverGraphs H 𝒢 | G.support.ncard = y ∧
      Nat.card (G.induce G.support).ConnectedComponent = κ}.ncard * (q ^ κ * x ^ (y - 2 * κ)) ≤
      𝒢.weight q := by
  apply ncard_mul_le_weight hq₀.le
  · rintro G ⟨⟨hG, -⟩, -⟩
    exact hG
  · rintro G ⟨⟨-, f, hGf⟩, rfl, rfl⟩
    exact pow_mul_pow_le_pow hq₀ hq₁ hx hxq (two_mul_card_connectedComponent_induce_support_le G)
      (ncard_edgeSet_le_of_le_map hθ hHθ hGf)

variable [Fintype U] [Fintype V] {Δ : ℕ} {α q : ℝ} {H : SimpleGraph U} [DecidableRel H.Adj]

/-- Under the hypotheses of `not_deleteFar_of_covers_copyHypergraph`, the family `coverGraphs H 𝒢`
has at most `⌊N / C₀⌋₊ ^ (y - κ + 1)` graphs with `y` non-isolated vertices and `κ ≥ 1` connected
components on them, where `N = |V|` and `C₀ = max 1 (C Δ α)`. -/
private lemma ncard_setOf_le_floor_pow [Nonempty U] (hθ : 1 ≤ θ)
    (hHθ : ∀ s : Finset U, 3 ≤ s.card →
      (s.sym2.filter (· ∈ H.edgeSet)).card ≤ θ * (s.card - 2) + 1)
    (hN : CWeight Δ α * Fintype.card U ≤ Fintype.card V) (hq₀ : 0 < q) (hq₁ : q ≤ 1)
    (hq : CWeight Δ α / Fintype.card V ≤ q ^ θ) {𝒢 : Hypergraph (Sym2 V)}
    (hw : 𝒢.weight q ≤ deltaWeight Δ α * q * Fintype.card V ^ 2) {y κ : ℕ} (hκ : 0 < κ) :
    {G ∈ coverGraphs H 𝒢 | G.support.ncard = y ∧
      Nat.card (G.induce G.support).ConnectedComponent = κ}.ncard ≤
      ⌊Fintype.card V / max 1 (C Δ α)⌋₊ ^ (y - κ + 1) := by
  obtain hy | hy := lt_or_ge y (2 * κ)
  · simp [setOf_eq_empty_of_lt_two_mul _ hy]
  have := two_le_CWeight Δ α
  have hx : 0 < CWeight Δ α / Fintype.card V :=
    div_pos (by positivity) (Nat.cast_pos.2 (pos_of_CWeight_mul_le Fintype.card_pos hN))
  have hT := ncard_mul_le_weight_coverGraphs (H := H) (by linarith) hHθ hq₀ hq₁ hx.le hq 𝒢 y κ
  grw [hw, deltaWeight_mul_mul_sq] at hT
  grw [← Nat.cast_le (α := ℝ), le_one_div_pow_of_mul_le hx
    (hq.trans (Real.rpow_le_self_of_le_one hq₀.le hq₁ hθ)) (Nat.cast_nonneg _) hκ hy hT,
    one_div_div, Nat.cast_pow]
  gcongr
  exact div_CWeight_le_floor Fintype.card_pos hN

/-- **Lemma 4.1.** Let `Δ ≥ 1`, `α > 0` and `θ ≥ 1`. Let `H` be a graph of maximum degree at most
`Δ` with a homomorphism to `F`, every set `s` of at least three of whose vertices spans at most
`θ * (#s - 2) + 1` edges, and let `N = |V| ≥ CWeight Δ α * |U|`. Let `0 < q ≤ 1` with
`CWeight Δ α / N ≤ q ^ θ`. If a hypergraph `𝒢` with nonempty edges covers the copies of `H` in a
graph `X` on `V` and has `q`-weight at most `deltaWeight Δ α * q * N ^ 2`, then `X` is
`α * N.choose 2`-close to `F`-free. -/
lemma not_deleteFar_of_covers_copyHypergraph [Nonempty U] (hΔ : 1 ≤ Δ) (hα : 0 < α)
    (hθ : 1 ≤ θ) {F : SimpleGraph W} (hH : ∀ x, H.degree x ≤ Δ) (φ : H →g F)
    (hHθ : ∀ s : Finset U, 3 ≤ s.card →
      (s.sym2.filter (· ∈ H.edgeSet)).card ≤ θ * (s.card - 2) + 1)
    (hN : CWeight Δ α * Fintype.card U ≤ Fintype.card V) (hq₀ : 0 < q) (hq₁ : q ≤ 1)
    (hq : CWeight Δ α / Fintype.card V ≤ q ^ θ) {X : SimpleGraph V} [DecidableRel X.Adj]
    {𝒢 : Hypergraph (Sym2 V)} (h𝒢 : ∀ e ∈ E(𝒢), e.Nonempty)
    (hcov : 𝒢.Covers ((copyHypergraph H V).induce X.edgeSet))
    (hw : 𝒢.weight q ≤ deltaWeight Δ α * q * Fintype.card V ^ 2) :
    ¬ X.DeleteFar (fun G ↦ F.Free G) (α * (Fintype.card V).choose 2) := by
  intro hX
  obtain ⟨f, hf⟩ := exists_copy_forall_not_le_map_of_deleteFar
    (n := ⌊Fintype.card V / max 1 (C Δ α)⌋₊) (𝓕 := coverGraphs H 𝒢) hΔ hα
    (fun _ _ _ hκ ↦ ncard_setOf_le_floor_pow hθ hHθ hN hq₀ hq₁ hq hw hκ)
    (bot_notMem_coverGraphs h𝒢) (le_floor_div_of_CWeight_mul_le hN) hH φ (C_mul_floor_div_le _) hX
  obtain ⟨G, hG, hGf⟩ := exists_mem_coverGraphs_le_map hcov f
  exact hf G hG hGf

end SimpleGraph
