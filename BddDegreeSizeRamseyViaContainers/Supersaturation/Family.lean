/-
Copyright (c) 2026 Gabriel Dahia. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Gabriel Dahia
-/
module

public import BddDegreeSizeRamseyViaContainers.Basic
public import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected
public import Mathlib.Combinatorics.SimpleGraph.Copy
import BddDegreeSizeRamseyViaContainers.SimpleGraph.Regularity
import BddDegreeSizeRamseyViaContainers.Supersaturation.AvoidingEmbedding
import Mathlib.Combinatorics.SimpleGraph.Regularity.Lemma
import Mathlib.Data.Nat.Choose.Cast
import Mathlib.Tactic.Lemma
import Mathlib.Tactic.TypeStar

/-!
# Embeddings of bounded degree graphs that avoid a sparse family

This file proves the supersaturation lemma for families. Let `K` be a graph, let `Δ ≥ 1` and let
`α > 0`. If a graph `X` on `N ≥ C Δ α * n` vertices is `α * N.choose 2`-far from `K`-free, `H` is a
graph on at most `n` vertices of maximum degree at most `Δ` with a homomorphism to `K`, and `𝓕` is a
family of nonempty graphs on the vertices of `X` with at most `n ^ (f - c + 1)` graphs with `f`
vertices and `c` connected components, then `X` contains a copy of `H` whose image contains no
graph of `𝓕`.

The proof sets `δ = min α 1 / 16`, takes `ε = epsilon Δ α` from the embedding lemma
`SimpleGraph.exists_copy_forall_not_le_map_of_isUniform`, and applies Szemerédi's regularity lemma
`szemeredi_regularity` to `X` with parameter `ε` and at least `⌈1 / ε⌉₊` parts. Fewer than
`α * N.choose 2` edges of `X` lie outside the graph `X.regularityReduced P ε δ`, so it contains a
copy of `K`. This gives a homomorphism `ρ` from `K` to the reduced graph `X.reducedGraph P ε δ` on
the parts. The embedding lemma applies to the reduced graph, its parts of size at least
`s = N / #P.parts`, and the homomorphism `ρ ∘ φ` from `H`, since `n ≤ ε * s`.

## Main definitions

* `BddDegreeSizeRamseyViaContainers.Supersaturation.C Δ α`: the constant `C` of the
  supersaturation lemma.

## Main statements

* `SimpleGraph.exists_copy_forall_not_le_map_of_deleteFar`: the supersaturation lemma for
  families.
-/

public section

open Finset

namespace BddDegreeSizeRamseyViaContainers.Supersaturation

variable {Δ : ℕ} {α : ℝ}

private lemma delta_pos (hα : 0 < α) : 0 < delta α := by
  unfold delta
  positivity

private lemma delta_le (α : ℝ) : delta α ≤ 1 / 16 := by
  unfold delta
  linarith [min_le_right α 1]

private lemma epsilon_pos (hΔ : 1 ≤ Δ) (hα : 0 < α) : 0 < epsilon Δ α :=
  AvoidingEmbedding.epsilon_pos hΔ (delta_pos hα)

/-- `ε ≤ δ / 2`. -/
private lemma epsilon_le (hΔ : 1 ≤ Δ) (hα : 0 < α) : epsilon Δ α ≤ delta α / 2 :=
  AvoidingEmbedding.epsilon_le_div_two hΔ (delta_pos hα) ((delta_le α).trans (by norm_num))

private lemma epsilon_le_one_sub_delta (hΔ : 1 ≤ Δ) (hα : 0 < α) : epsilon Δ α ≤ 1 - delta α := by
  linarith [epsilon_le hΔ hα, delta_le α]

private lemma epsilon_le_one (hΔ : 1 ≤ Δ) (hα : 0 < α) : epsilon Δ α ≤ 1 := by
  linarith [epsilon_le_one_sub_delta hΔ hα, delta_pos hα]

private lemma M_pos (Δ : ℕ) (α : ℝ) : 0 < M Δ α := SzemerediRegularity.bound_pos _ _

lemma C_pos (hΔ : 1 ≤ Δ) (hα : 0 < α) : 0 < C Δ α := by
  have := epsilon_pos hΔ hα
  have := M_pos Δ α
  unfold C
  positivity

/-- If `C * n ≤ N` with `n ≥ 1`, then `N` is at least `2 * M`. -/
private lemma two_mul_M_le_of_C_mul_le (hΔ : 1 ≤ Δ) (hα : 0 < α) {n N : ℕ} (hn : 0 < n)
    (h : C Δ α * n ≤ N) : 2 * M Δ α ≤ N := by
  have hε := epsilon_pos hΔ hα
  rw [← Nat.cast_le (α := ℝ), Nat.cast_mul, Nat.cast_ofNat]
  grw [← h, C, ← (Nat.one_le_cast.2 hn : (1 : ℝ) ≤ n), mul_one, le_div_iff₀ hε,
    epsilon_le_one hΔ hα, mul_one]

/-- If `C * n ≤ N` and `N ≤ 2 * M * s`, then `n ≤ ε * s`. -/
private lemma le_epsilon_mul_of_C_mul_le (hΔ : 1 ≤ Δ) (hα : 0 < α) {n N s : ℕ}
    (h : C Δ α * n ≤ N) (hN : N ≤ 2 * M Δ α * s) : n ≤ epsilon Δ α * s := by
  have : (0 : ℝ) < M Δ α := by exact_mod_cast M_pos Δ α
  grw [(by exact_mod_cast hN : (N : ℝ) ≤ 2 * M Δ α * s), C, div_mul_eq_mul_div,
    div_le_iff₀ (epsilon_pos hΔ hα)] at h
  nlinarith

/-- If `⌈1 / ε⌉₊ ≤ k`, then `4 / (4 * ε) ≤ k`. -/
private lemma four_div_le_of_ceil_le {ε : ℝ} {k : ℕ} (h : ⌈1 / ε⌉₊ ≤ k) : 4 / (4 * ε) ≤ k := by
  grw [← h, ← Nat.le_ceil]
  exact le_of_eq (by field_simp)

/-- For `N ≥ 2`, twice the number `(3 * ε + 2 * δ) * N ^ 2` of edges removed by the regularity
method is at most `2 * α * N.choose 2`. -/
private lemma six_mul_epsilon_add_four_mul_delta_mul_sq_le (hΔ : 1 ≤ Δ) (hα : 0 < α) {N : ℕ}
    (hN : 2 ≤ N) : (6 * epsilon Δ α + 4 * delta α) * N ^ 2 ≤ 2 * α * N.choose 2 := by
  have hN' : (2 : ℝ) ≤ N := by exact_mod_cast hN
  have hm : 0 < min α 1 := by positivity
  rw [Nat.cast_choose_two]
  grw [epsilon_le hΔ hα]
  unfold delta
  nlinarith [mul_le_mul_of_nonneg_right (min_le_left α 1) (by nlinarith : (0 : ℝ) ≤ N * (N - 1)),
    mul_nonneg hm.le (by nlinarith : (0 : ℝ) ≤ N * (N - 2)),
    mul_pos hm (by positivity : (0 : ℝ) < N)]

end BddDegreeSizeRamseyViaContainers.Supersaturation

namespace SimpleGraph

open BddDegreeSizeRamseyViaContainers.Supersaturation

variable {V W U : Type*} [Fintype V] [Fintype U] {K : SimpleGraph W}
  {X : SimpleGraph V} [DecidableRel X.Adj] {H : SimpleGraph U} [DecidableRel H.Adj]
  {𝓕 : Set (SimpleGraph V)} {Δ n : ℕ} {α : ℝ}

omit [Fintype V] [Fintype U] [DecidableRel X.Adj] [DecidableRel H.Adj] in
/-- A graph `H` without vertices has a copy in `X` whose image has no edges. -/
private lemma exists_copy_forall_not_le_map_of_isEmpty [IsEmpty U] (hbot : ⊥ ∉ 𝓕) :
    ∃ f : H.Copy X, ∀ F ∈ 𝓕, ¬ F ≤ H.map f := by
  refine ⟨⟨⟨isEmptyElim, fun {a} ↦ isEmptyElim a⟩, fun a ↦ isEmptyElim a⟩, ?_⟩
  intro F hF hle
  apply hbot
  convert hF
  ext a b
  simp only [bot_adj, false_iff]
  intro hab
  obtain ⟨-, x, -⟩ := (map_adj' _ _ _ _).1 (hle hab)
  exact isEmptyElim x

/-- If `X` is `α * N.choose 2`-far from `K`-free, where `N = |V| ≥ 2`, and `P` is an
`epsilon Δ α`-uniform equipartition of `V` into at least `⌈1 / epsilon Δ α⌉₊` parts, then the graph
`X.regularityReduced P (epsilon Δ α) (delta α)` contains a copy of `K`: it misses fewer than
`(3 * ε + 2 * δ) * N ^ 2 ≤ α * N.choose 2` edges of `X`. -/
private lemma not_free_regularityReduced_of_deleteFar [DecidableEq V] (hΔ : 1 ≤ Δ) (hα : 0 < α)
    (hN : 2 ≤ Fintype.card V) {P : Finpartition (univ : Finset V)} (hP : P.IsEquipartition)
    (hPu : P.IsUniform X (epsilon Δ α)) (hPl : ⌈1 / epsilon Δ α⌉₊ ≤ #P.parts)
    (hX : X.DeleteFar (fun G ↦ K.Free G) (α * (Fintype.card V).choose 2)) :
    ¬ K.Free (X.regularityReduced P (epsilon Δ α) (delta α)) := by
  have : Nonempty V := Fintype.card_pos_iff.1 (by grind)
  have hε := epsilon_pos hΔ hα
  intro hfree
  linarith [card_edgeFinset_sub_card_edgeFinset_regularityReduced_lt (δ := delta α) hε
    (delta_pos hα).le (by positivity) hP hPu (four_div_le_of_ceil_le hPl),
    hX.le_card_sub_card regularityReduced_le hfree,
    six_mul_epsilon_add_four_mul_delta_mul_sq_le hΔ hα hN]

/-- **The parts of the edges of `K`.** Under the hypotheses of
`not_free_regularityReduced_of_deleteFar`, there is a homomorphism `ρ` from `K` to the reduced
graph `X.reducedGraph P ε δ`: for every edge `uv` of `K`, the parts `ρ u` and `ρ v` form an
`ε`-uniform pair of density at least `δ`. -/
private lemma nonempty_hom_reducedGraph_of_deleteFar [DecidableEq V] (hΔ : 1 ≤ Δ) (hα : 0 < α)
    (hN : 2 ≤ Fintype.card V) {P : Finpartition (univ : Finset V)} (hP : P.IsEquipartition)
    (hPu : P.IsUniform X (epsilon Δ α)) (hPl : ⌈1 / epsilon Δ α⌉₊ ≤ #P.parts)
    (hX : X.DeleteFar (fun G ↦ K.Free G) (α * (Fintype.card V).choose 2)) :
    Nonempty (K →g X.reducedGraph P (epsilon Δ α) (delta α)) := by
  obtain ⟨g⟩ := not_not.1 (not_free_regularityReduced_of_deleteFar hΔ hα hN hP hPu hPl hX)
  exact ⟨(regularityReducedHom X P _ _).comp g.toHom⟩

omit [Fintype U] [DecidableRel X.Adj] [DecidableRel H.Adj] in
/-- The parts of an equipartition of `univ` into at most `|V|` parts have between `|V| / k` and
`2 * (|V| / k)` elements, where `k` is the number of parts. -/
private lemma div_le_card_and_card_le_two_mul_div [DecidableEq V]
    {P : Finpartition (univ : Finset V)} (hP : P.IsEquipartition) {t : Finset V}
    (ht : t ∈ P.parts) :
    Fintype.card V / #P.parts ≤ #t ∧ #t ≤ 2 * (Fintype.card V / #P.parts) := by
  have := hP.card_part_le_average_add_one ht
  have := (Nat.one_le_div_iff (card_pos.2 ⟨_, ht⟩)).2 (P.card_parts_le_card.trans card_univ.le)
  exact ⟨by simpa using hP.average_le_card_part ht, by grind [card_univ]⟩

omit [Fintype U] [DecidableRel X.Adj] [DecidableRel H.Adj] in
/-- For a partition of `univ` into `k` parts with `1 ≤ k ≤ M` and `k ≤ |V|`, the average part
size `|V| / k` is positive and `|V| ≤ 2 * M * (|V| / k)`. -/
private lemma div_pos_and_le_two_mul_mul_div [DecidableEq V] {P : Finpartition (univ : Finset V)}
    {M : ℕ} (hk : 0 < #P.parts) (hPM : #P.parts ≤ M) :
    0 < Fintype.card V / #P.parts ∧ Fintype.card V ≤ 2 * M * (Fintype.card V / #P.parts) := by
  have hkN : #P.parts ≤ Fintype.card V := P.card_parts_le_card.trans card_univ.le
  refine ⟨Nat.div_pos hkN hk, ?_⟩
  nlinarith [Nat.lt_mul_div_succ (Fintype.card V) hk, (Nat.one_le_div_iff hk).2 hkN]

/-- **Supersaturation lemma for families.** Let `K` be a graph, `Δ ≥ 1` and `α > 0`. Let `𝓕` be
a family of nonempty graphs on `V` with at most `n ^ (f - c + 1)` graphs with `f` vertices and `c`
connected components on these vertices, for all positive `f` and `c`. Let `H` be a graph on at
most `n` vertices of maximum degree at most `Δ` with a homomorphism to `K`. If `X` is a graph on
`N ≥ C Δ α * n` vertices that is `α * N.choose 2`-far from `K`-free, then `X` contains a copy of
`H` whose image contains no graph of `𝓕`. -/
lemma exists_copy_forall_not_le_map_of_deleteFar (hΔ : 1 ≤ Δ) (hα : 0 < α)
    (h𝓕 : ∀ f c, 0 < f → 0 < c → {F ∈ 𝓕 | F.support.ncard = f ∧
      Nat.card (F.induce F.support).ConnectedComponent = c}.ncard ≤ n ^ (f - c + 1))
    (hbot : ⊥ ∉ 𝓕) (hHn : Fintype.card U ≤ n) (hHΔ : ∀ x, H.degree x ≤ Δ) (φ : H →g K)
    (hXn : C Δ α * n ≤ Fintype.card V)
    (hX : X.DeleteFar (fun G ↦ K.Free G) (α * (Fintype.card V).choose 2)) :
    ∃ f : H.Copy X, ∀ F ∈ 𝓕, ¬ F ≤ H.map f := by
  classical
  obtain hU | hU := isEmpty_or_nonempty U
  · exact exists_copy_forall_not_le_map_of_isEmpty hbot
  have hMN := two_mul_M_le_of_C_mul_le hΔ hα (Fintype.card_pos.trans_le hHn) hXn
  obtain ⟨P, hP, hlP, hPM, hPu⟩ := szemeredi_regularity X (epsilon_pos hΔ hα)
    ((SzemerediRegularity.le_bound _ _).trans (by grind : M Δ α ≤ Fintype.card V))
  obtain ⟨ρ⟩ :=
    nonempty_hom_reducedGraph_of_deleteFar hΔ hα (by grind [M_pos Δ α]) hP hPu hlP hX
  obtain ⟨hs, hNs⟩ := div_pos_and_le_two_mul_mul_div
    ((Nat.ceil_pos.2 (one_div_pos.2 (epsilon_pos hΔ hα))).trans_le hlP) hPM
  have hn := le_epsilon_mul_of_C_mul_le hΔ hα hXn hNs
  refine exists_copy_forall_not_le_map_of_isUniform (A := Subtype.val) (δ := delta α)
    (s := (Fintype.card V / #P.parts : ℕ)) ?_ hbot hHΔ (ρ.comp φ) ?_ ?_ ?_ ?_ hΔ
    (delta_pos hα) ((delta_le α).trans (by norm_num)) (Nat.cast_pos.2 hs)
  · intro f c hf hc
    grw [h𝓕 f c hf hc, Nat.cast_pow, hn]
    rfl
  · intro i
    grw [card_le_univ, hHn, hn, epsilon_le_one_sub_delta hΔ hα]
  · rintro ⟨t, ht⟩
    exact_mod_cast div_le_card_and_card_le_two_mul_div hP ht
  · intro i j hij
    exact P.disjoint i.property j.property (Subtype.coe_ne_coe.2 hij)
  · rintro i j ⟨-, huni, hden⟩
    exact ⟨huni, hden⟩

end SimpleGraph
