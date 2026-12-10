/-
Copyright (c) 2026 Gabriel Dahia. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Gabriel Dahia
-/
module

public import BddDegreeSizeRamseyViaContainers.Basic
public import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected
public import Mathlib.Combinatorics.SimpleGraph.Copy
public import Mathlib.Combinatorics.SimpleGraph.Regularity.Uniform
import BddDegreeSizeRamseyViaContainers.SimpleGraph.HomCount
import BddDegreeSizeRamseyViaContainers.SimpleGraph.Regularity
import Mathlib.Tactic.Lemma
import Mathlib.Tactic.Rify
import Mathlib.Tactic.TypeStar

/-!
# Embeddings into uniform pairs that avoid a sparse family of subgraphs

Let `K` be a graph on `W` and let `A i` be pairwise disjoint sets of between `s` and `2 * s`
vertices of a graph `X` on `V`, one for each vertex `i` of `K`, such that `(A i, A j)` is an
`ε`-uniform pair of density at least `δ` for every edge `ij` of `K`. Let `H` be a graph of maximum
degree at most `Δ ≥ 1` with a homomorphism `ψ : H →g K` whose fibers have at most `(1 - δ) * s`
vertices. This file embeds `H` into `X`, with every `x` mapped into `A (ψ x)`, so that no graph of a
sparse family `𝓕` of graphs on `V` is contained in the image of `H`.

The proof embeds the vertices one by one. Let `Φ U` be the set of `𝓕`-avoiding embeddings of
`H.induce U` that map each `x ∈ U` into `A (ψ x)`. By induction on `U`,
`β * s * #(Φ (U.erase u)) ≤ #(Φ U)` for every `u ∈ U`. Let `u_1, …, u_t` be the neighbors of `u` in
`U.erase u`. For an embedding `φ` of `U.erase u`, let `B_0` be the set of vertices of `A (ψ u)`
outside the image of `φ` and `B_j` the set of vertices of `B_(j-1)` adjacent to `φ u_j`. The
embedding is `u`-good if `#B_j ≥ δ / 2 * #B_(j-1)` for every `j`. By the uniformity of the pairs
`(A (ψ u_j), A (ψ u))`, at least half of the embeddings are `u`-good, and each of them has at least
`4 * β * s` extensions, one for each vertex of `B_t`. An extension whose image contains a graph `F`
of `𝓕` with `f` vertices and `c` components is determined by a homomorphism from `F` into `H`, of
which at most `f * s ^ (c - 1) * Δ ^ (f - c)` have `u` in their range, and by its values outside the
range of this homomorphism. Since `2 * c ≤ f` and `𝓕` has at most `(ε * s) ^ (f - c + 1)` graphs
with `f` vertices and `c` components, at most `β * s * #(Φ (U.erase u))` extensions contain a graph
of `𝓕`.

## Main definitions

* `BddDegreeSizeRamseyViaContainers.AvoidingEmbedding.beta δ Δ`: the constant
  `β = (δ / 8) ^ (Δ + 1)`.
* `BddDegreeSizeRamseyViaContainers.AvoidingEmbedding.epsilon δ Δ`: the regularity parameter
  `ε = β ^ 2 / (16 * Δ)`.

## Main statements

* `SimpleGraph.exists_copy_forall_not_le_map_of_isUniform`: the embedding of `H` that avoids `𝓕`.
-/

public section

open Finset Function

namespace BddDegreeSizeRamseyViaContainers.AvoidingEmbedding

variable {δ : ℝ} {Δ : ℕ}

private lemma beta_pos (hδ : 0 < δ) : 0 < beta δ Δ := by
  unfold beta
  positivity

private lemma beta_le_div_eight (hδ : 0 < δ) (hδ₁ : δ ≤ 1) : beta δ Δ ≤ δ / 8 :=
  pow_le_of_le_one (by positivity) (by linarith) (by grind)

private lemma beta_le_one (hδ : 0 < δ) (hδ₁ : δ ≤ 1) : beta δ Δ ≤ 1 := by
  linarith [beta_le_div_eight (Δ := Δ) hδ hδ₁]

lemma epsilon_pos (hΔ : 1 ≤ Δ) (hδ : 0 < δ) : 0 < epsilon δ Δ :=
  div_pos (pow_pos (beta_pos hδ) 2) (mul_pos (by norm_num) (Nat.cast_pos.2 hΔ))

/-- `16 * ε * Δ = β ^ 2`. -/
private lemma sixteen_mul_epsilon_mul (hΔ : 1 ≤ Δ) (δ : ℝ) :
    16 * epsilon δ Δ * Δ = beta δ Δ ^ 2 := by
  have : (Δ : ℝ) ≠ 0 := by positivity
  unfold epsilon
  field_simp

/-- `16 * ε ≤ β`. -/
private lemma sixteen_mul_epsilon_le (hΔ : 1 ≤ Δ) (hδ : 0 < δ) (hδ₁ : δ ≤ 1) :
    16 * epsilon δ Δ ≤ beta δ Δ := by
  nlinarith [sixteen_mul_epsilon_mul hΔ δ, epsilon_pos hΔ hδ, beta_pos (Δ := Δ) hδ,
    beta_le_one (Δ := Δ) hδ hδ₁, (Nat.one_le_cast.2 hΔ : (1 : ℝ) ≤ Δ)]

/-- `4 * Δ * ε ≤ β`. -/
private lemma four_mul_mul_epsilon_le (hΔ : 1 ≤ Δ) (hδ : 0 < δ) (hδ₁ : δ ≤ 1) :
    4 * Δ * epsilon δ Δ ≤ beta δ Δ := by
  nlinarith [sixteen_mul_epsilon_mul hΔ δ, beta_pos (Δ := Δ) hδ, beta_le_one (Δ := Δ) hδ hδ₁]

/-- `ε ≤ δ / 2`. -/
lemma epsilon_le_div_two (hΔ : 1 ≤ Δ) (hδ : 0 < δ) (hδ₁ : δ ≤ 1) : epsilon δ Δ ≤ δ / 2 := by
  linarith [sixteen_mul_epsilon_le hΔ hδ hδ₁, beta_le_div_eight (Δ := Δ) hδ hδ₁]

/-- `4 * β ≤ (δ / 2) ^ Δ * δ`. -/
private lemma four_mul_beta_le (hδ : 0 < δ) : 4 * beta δ Δ ≤ (δ / 2) ^ Δ * δ := by
  rw [beta, pow_succ]
  nlinarith [pow_le_pow_left₀ (by positivity : 0 ≤ δ / 8) (by linarith : δ / 8 ≤ δ / 2) Δ,
    (by positivity : 0 ≤ (δ / 2) ^ Δ)]

/-- `2 * ε ≤ (δ / 2) ^ Δ * δ`. -/
private lemma two_mul_epsilon_le (hΔ : 1 ≤ Δ) (hδ : 0 < δ) (hδ₁ : δ ≤ 1) :
    2 * epsilon δ Δ ≤ (δ / 2) ^ Δ * δ := by
  linarith [four_mul_beta_le (Δ := Δ) hδ, sixteen_mul_epsilon_le hΔ hδ hδ₁,
    beta_pos (Δ := Δ) hδ, epsilon_pos hΔ hδ]

end BddDegreeSizeRamseyViaContainers.AvoidingEmbedding

namespace SimpleGraph

open BddDegreeSizeRamseyViaContainers.AvoidingEmbedding

variable {V α W : Type*} [Fintype V] [DecidableEq V] [Fintype α] [DecidableEq α]
  {X : SimpleGraph V} {H : SimpleGraph α} {A : W → Finset V} {ψ : α → W}
  {𝓕 : Set (SimpleGraph V)} {φ₀ : α → V}

/-- `φ` is injective on `U`, maps the edges of `H` inside `U` to edges of `X`, maps each `x ∈ U`
into `A (ψ x)`, and agrees with `φ₀` outside `U`. -/
private def IsPartialEmbedding (X : SimpleGraph V) (H : SimpleGraph α) (A : W → Finset V)
    (ψ : α → W) (φ₀ : α → V) (U : Finset α) (φ : α → V) : Prop :=
  Set.InjOn φ U ∧ (∀ x ∈ U, ∀ y ∈ U, H.Adj x y → X.Adj (φ x) (φ y)) ∧
    (∀ x ∈ U, φ x ∈ A (ψ x)) ∧ ∀ x ∉ U, φ x = φ₀ x

/-- Every edge of `F` is the image under `φ` of an edge of `H` inside `U`. -/
private def Covers (H : SimpleGraph α) (U : Finset α) (φ : α → V) (F : SimpleGraph V) : Prop :=
  ∀ ⦃a b⦄, F.Adj a b → ∃ x ∈ U, ∃ y ∈ U, H.Adj x y ∧ φ x = a ∧ φ y = b

open scoped Classical in
/-- The set `Φ U` of partial embeddings on `U` whose image contains no graph of `𝓕`. -/
private noncomputable def avoiding (X : SimpleGraph V) (H : SimpleGraph α) (A : W → Finset V)
    (ψ : α → W) (𝓕 : Set (SimpleGraph V)) (φ₀ : α → V) (U : Finset α) : Finset (α → V) :=
  {φ | IsPartialEmbedding X H A ψ φ₀ U φ ∧ ∀ F ∈ 𝓕, ¬ Covers H U φ F}

private lemma mem_avoiding {U : Finset α} {φ : α → V} :
    φ ∈ avoiding X H A ψ 𝓕 φ₀ U ↔
      IsPartialEmbedding X H A ψ φ₀ U φ ∧ ∀ F ∈ 𝓕, ¬ Covers H U φ F := by
  simp [avoiding]

omit [Fintype V] [DecidableEq V] [Fintype α] [DecidableEq α] in
private lemma IsPartialEmbedding.apply_eq_of_notMem {U : Finset α} {φ : α → V}
    (hφ : IsPartialEmbedding X H A ψ φ₀ U φ) {x : α} (hx : x ∉ U) : φ x = φ₀ x := by
  obtain ⟨-, -, -, h⟩ := hφ
  exact h x hx

omit [Fintype V] [DecidableEq V] [Fintype α] [DecidableEq α] in
private lemma IsPartialEmbedding.apply_mem {U : Finset α} {φ : α → V}
    (hφ : IsPartialEmbedding X H A ψ φ₀ U φ) {x : α} (hx : x ∈ U) : φ x ∈ A (ψ x) := by
  obtain ⟨-, -, h, -⟩ := hφ
  exact h x hx

/-- The restriction to `S ⊆ U` of a map that agrees on `S` with an `𝓕`-avoiding partial embedding on
`U` is an `𝓕`-avoiding partial embedding on `S`. -/
private lemma piecewise_mem_avoiding {S U : Finset α} {φ φ' : α → V} (hSU : S ⊆ U)
    (hφ' : φ' ∈ avoiding X H A ψ 𝓕 φ₀ U) (hφφ' : Set.EqOn φ φ' S) :
    S.piecewise φ φ₀ ∈ avoiding X H A ψ 𝓕 φ₀ S := by
  obtain ⟨⟨hinj, hadj, hA, -⟩, hF⟩ := mem_avoiding.1 hφ'
  have h (x) (hx : x ∈ S) : S.piecewise φ φ₀ x = φ' x := by
    rw [piecewise_eq_of_mem _ _ _ hx, hφφ' hx]
  refine mem_avoiding.2 ⟨⟨?_, ?_, ?_, fun x hx ↦ piecewise_eq_of_notMem _ _ _ hx⟩, ?_⟩
  · intro x hx y hy hxy
    rw [h x hx, h y hy] at hxy
    exact hinj (hSU hx) (hSU hy) hxy
  · intro x hx y hy hxy
    rw [h x hx, h y hy]
    exact hadj x (hSU hx) y (hSU hy) hxy
  · intro x hx
    rw [h x hx]
    exact hA x (hSU hx)
  · intro F hF' hcov
    refine hF F hF' ?_
    intro a b hab
    obtain ⟨x, hx, y, hy, hxy, rfl, rfl⟩ := hcov hab
    exact ⟨x, hSU hx, y, hSU hy, hxy, (h x hx).symm, (h y hy).symm⟩

/-- If `⊥ ∉ 𝓕`, then `φ₀` is an `𝓕`-avoiding partial embedding on `∅`. -/
private lemma mem_avoiding_empty (hbot : ⊥ ∉ 𝓕) : φ₀ ∈ avoiding X H A ψ 𝓕 φ₀ ∅ := by
  refine mem_avoiding.2 ⟨⟨by simp, by simp, by simp, fun _ _ ↦ rfl⟩, ?_⟩
  intro F hF hcov
  obtain rfl : F = ⊥ := by
    ext a b
    simpa [Covers] using @hcov a b
  exact hbot hF

/-- An `𝓕`-avoiding partial embedding on `U` is determined by its restriction to `U.erase y` and its
value at `y`, so at most `∑ φ' ∈ Φ (U.erase y), #(D φ')` of them map `y` into `D` of their
restriction. -/
private lemma card_filter_apply_mem_le {U : Finset α} {y : α} (D : (α → V) → Finset V) :
    #{φ ∈ avoiding X H A ψ 𝓕 φ₀ U | φ y ∈ D ((U.erase y).piecewise φ φ₀)} ≤
      ∑ φ' ∈ avoiding X H A ψ 𝓕 φ₀ (U.erase y), #(D φ') := by
  rw [← card_sigma]
  refine card_le_card_of_injOn (fun φ ↦ ⟨(U.erase y).piecewise φ φ₀, φ y⟩) ?_ ?_
  · intro φ hφ
    obtain ⟨hφ, hy⟩ := mem_filter.1 hφ
    exact mem_sigma.2 ⟨piecewise_mem_avoiding (erase_subset _ _) hφ (Set.eqOn_refl _ _), hy⟩
  · intro φ hφ φ' hφ' h
    simp only [coe_filter, Set.mem_ofPred_eq, mem_avoiding] at hφ hφ'
    obtain ⟨⟨hφ, -⟩, -⟩ := hφ
    obtain ⟨⟨hφ', -⟩, -⟩ := hφ'
    obtain ⟨h₁, h₂⟩ := Sigma.mk.inj_iff.1 h
    ext x
    by_cases hx : x ∈ U.erase y
    · simpa [piecewise_eq_of_mem _ _ _ hx] using congrFun h₁ x
    by_cases hxy : x = y
    · exact hxy ▸ eq_of_heq h₂
    · rw [hφ.apply_eq_of_notMem (by grind), hφ'.apply_eq_of_notMem (by grind)]

/-- If `b * #(Φ (U'.erase u)) ≤ #(Φ U')` for all `u ∈ U' ⊆ U`, then `b ^ #S * #(Φ (U \ S)) ≤ #(Φ U)`
for every `S ⊆ U`. -/
private lemma pow_mul_card_avoiding_sdiff_le {b : ℝ} (hb : 0 ≤ b) {U S : Finset α}
    (hP : ∀ U' ⊆ U, ∀ u ∈ U',
      b * #(avoiding X H A ψ 𝓕 φ₀ (U'.erase u)) ≤ #(avoiding X H A ψ 𝓕 φ₀ U')) (hS : S ⊆ U) :
    b ^ #S * #(avoiding X H A ψ 𝓕 φ₀ (U \ S)) ≤ #(avoiding X H A ψ 𝓕 φ₀ U) := by
  induction S using Finset.induction_on with
  | empty => simp
  | insert w S hw ih =>
    obtain ⟨hwU, hSU⟩ := insert_subset_iff.1 hS
    rw [card_insert_of_notMem hw, pow_succ, sdiff_insert, mul_assoc]
    grw [hP (U \ S) sdiff_subset w (mem_sdiff.2 ⟨hwU, hw⟩), ih hSU]

/-- The neighbors `u_1, …, u_t` of `u` in `U.erase u`. -/
private abbrev nbrs (H : SimpleGraph α) [DecidableRel H.Adj] (U : Finset α) (u : α) : Finset α :=
  (U.erase u).filter (H.Adj u)

/-- A vertex has at most `Δ` neighbors in `U.erase u` if `H` has maximum degree at most `Δ`. -/
private lemma card_nbrs_le [DecidableRel H.Adj] {Δ : ℕ} (hH : ∀ x, H.degree x ≤ Δ) (U : Finset α)
    (u : α) : #(nbrs H U u) ≤ Δ := by
  grw [← hH u, ← card_neighborFinset_eq_degree]
  refine card_le_card ?_
  intro y hy
  grind [mem_neighborFinset]

/-- The set `B_T` of candidates for the image of `u`: the vertices of `A (ψ u)` outside the image of
the non-neighbors of `u` in `U.erase u` that are adjacent to the images of the vertices of `T`. For
a partial embedding `φ` on `U.erase u`, the neighbors of `u` are mapped into parts disjoint from
`A (ψ u)`, so `B_∅` is the set `B_0` of the vertices of `A (ψ u)` outside the image of `φ`, and
`B_T` with `T = {u_1, …, u_j}` is the set `B_j`. -/
private def candidates (X : SimpleGraph V) [DecidableRel X.Adj] (H : SimpleGraph α)
    [DecidableRel H.Adj] (A : W → Finset V) (ψ : α → W) (U : Finset α) (u : α) (φ : α → V)
    (T : Finset α) : Finset V :=
  {v ∈ A (ψ u) \ ((U.erase u) \ nbrs H U u).image φ | ∀ y ∈ T, X.Adj (φ y) v}

omit [Fintype V] in
private lemma candidates_insert [DecidableRel X.Adj] [DecidableRel H.Adj] (U : Finset α) (u : α)
    (φ : α → V) (y : α) (T : Finset α) :
    candidates X H A ψ U u φ (insert y T) = {v ∈ candidates X H A ψ U u φ T | X.Adj (φ y) v} := by
  ext v
  simp only [candidates, mem_filter, mem_insert, forall_eq_or_imp]
  grind

omit [Fintype V] in
private lemma candidates_subset [DecidableRel X.Adj] [DecidableRel H.Adj] (U : Finset α) (u : α)
    (φ : α → V) (T : Finset α) : candidates X H A ψ U u φ T ⊆ A (ψ u) :=
  (filter_subset _ _).trans sdiff_subset

omit [Fintype V] in
/-- `B_T` depends only on the values of `φ` on the non-neighbors of `u` and on `T`. -/
private lemma candidates_piecewise [DecidableRel X.Adj] [DecidableRel H.Adj] {U S T : Finset α}
    {u : α} (hS : (U.erase u \ nbrs H U u) ∪ T ⊆ S) (φ φ' : α → V) :
    candidates X H A ψ U u (S.piecewise φ φ') T = candidates X H A ψ U u φ T := by
  unfold candidates
  rw [image_congr (g := φ) fun x hx ↦ piecewise_eq_of_mem _ _ _ (hS (mem_union_left _ hx))]
  congr! 3 with v _ y hy
  rw [piecewise_eq_of_mem _ _ _ (hS (mem_union_right _ hy))]

omit [Fintype V] in
/-- If `T` is a set of neighbors of `u` and `y ∉ T` is another one, then `B_T` depends only on the
restriction of `φ` to `(U.erase u).erase y`. -/
private lemma candidates_piecewise_erase [DecidableRel X.Adj] [DecidableRel H.Adj] {U T : Finset α}
    {u y : α} (hy : y ∈ nbrs H U u) (hyT : y ∉ T) (hT : T ⊆ nbrs H U u) (φ φ' : α → V) :
    candidates X H A ψ U u (((U.erase u).erase y).piecewise φ φ') T =
      candidates X H A ψ U u φ T := by
  refine candidates_piecewise ?_ φ φ'
  intro x hx
  grind

omit [Fintype V] in
/-- If the fibers of `ψ` have at most `(1 - δ) * s` vertices, the parts `A i` have at least `s`
vertices and are pairwise disjoint, then `#B_0 ≥ δ * s`. -/
private lemma le_card_candidates_empty [DecidableRel X.Adj] [DecidableRel H.Adj] [DecidableEq W]
    {U : Finset α} {u : α} {φ : α → V} {δ s : ℝ} (hψ : ∀ i, #{x | ψ x = i} ≤ (1 - δ) * s)
    (hsA : ∀ i, s ≤ #(A i)) (hdisj : Pairwise (Disjoint on A))
    (hφ : ∀ x ∈ U.erase u, φ x ∈ A (ψ x)) : δ * s ≤ #(candidates X H A ψ U u φ ∅) := by
  have hsub : A (ψ u) ∩ ((U.erase u) \ nbrs H U u).image φ ⊆
      ({x | ψ x = ψ u} : Finset α).image φ := by
    intro v hv
    obtain ⟨hvA, hv⟩ := mem_inter.1 hv
    obtain ⟨x, hx, rfl⟩ := mem_image.1 hv
    obtain ⟨hx, -⟩ := mem_sdiff.1 hx
    refine mem_image_of_mem _ (mem_filter.2 ⟨mem_univ _, ?_⟩)
    by_contra h
    exact Finset.disjoint_left.1 (hdisj h) (hφ x hx) hvA
  have h := card_sdiff_add_card_inter (A (ψ u)) (((U.erase u) \ nbrs H U u).image φ)
  have h' := (card_le_card hsub).trans card_image_le
  rify at h h'
  rw [candidates, filter_true_of_mem (by simp)]
  linarith [hsA (ψ u), hψ (ψ u)]

/-- The vertices `x ∈ A (ψ y)` with fewer than `δ / 2 * #B` neighbors in `B`, provided `B` has at
least `#(A (ψ u)) * ε` vertices; otherwise the empty set. -/
private noncomputable def lowDegree (X : SimpleGraph V) [DecidableRel X.Adj] (A : W → Finset V)
    (ψ : α → W) (u y : α) (ε δ : ℝ) (B : Finset V) : Finset V :=
  if #(A (ψ u)) * ε ≤ #B then {x ∈ A (ψ y) | #{v ∈ B | X.Adj x v} < δ / 2 * #B} else ∅

omit [Fintype V] [DecidableEq V] [Fintype α] [DecidableEq α] in
/-- By the uniformity of `(A (ψ y), A (ψ u))`, fewer than `2 * ε * s` vertices of `A (ψ y)` have
fewer than `δ / 2 * #B` neighbors in a large set `B ⊆ A (ψ u)`. -/
private lemma card_lowDegree_le [DecidableRel X.Adj] {u y : α} {s ε δ : ℝ} {B : Finset V}
    (hAs : ∀ i, #(A i) ≤ 2 * s) (huni : X.IsUniform ε (A (ψ y)) (A (ψ u)))
    (hden : δ ≤ X.edgeDensity (A (ψ y)) (A (ψ u))) (hδ : 0 < δ) (hεδ : ε ≤ δ / 2) (hs : 0 ≤ s)
    (hB : B ⊆ A (ψ u)) : #(lowDegree X A ψ u y ε δ B) ≤ 2 * ε * s := by
  have hε₀ := huni.pos
  obtain h | h := le_or_gt (#(A (ψ u)) * ε) #B
  · rw [lowDegree, ite_eq_left h]
    nlinarith [hAs (ψ y),
      card_filter_card_filter_adj_lt_lt huni (by linarith) (by positivity) hεδ hB h]
  · simpa [lowDegree, h.not_ge] using by positivity

/-- If `β * s * a ≤ b`, then `a * (2 * ε * s) ≤ 2 * ε / β * b`. -/
private lemma mul_mul_le_div_mul_of_mul_le {a b s ε β : ℝ} (hβ : 0 < β) (hε : 0 ≤ ε)
    (h : β * s * a ≤ b) : a * (2 * ε * s) ≤ 2 * ε / β * b := by
  rw [div_mul_eq_mul_div, le_div_iff₀ hβ]
  nlinarith

/-- If `#B_T ≥ (δ / 2) ^ #T * #B_0` but `#B_(T ∪ {y}) < (δ / 2) ^ #T * (δ / 2) * #B_0`, then `B_T`
is large and `φ y` has fewer than `δ / 2 * #B_T` neighbors in `B_T`. -/
private lemma apply_mem_lowDegree [DecidableRel X.Adj] [DecidableRel H.Adj] [DecidableEq W]
    {U T : Finset α} {u y : α} {φ : α → V} {s δ ε : ℝ} (hsA : ∀ i, s ≤ #(A i))
    (hAs : ∀ i, #(A i) ≤ 2 * s) (hdisj : Pairwise (Disjoint on A))
    (hψ : ∀ i, #{x | ψ x = i} ≤ (1 - δ) * s) (hδ : 0 < δ) (hε : 0 ≤ ε) (hs : 0 < s)
    (hεT : 2 * ε ≤ (δ / 2) ^ #T * δ) (hφ : φ ∈ avoiding X H A ψ 𝓕 φ₀ (U.erase u))
    (hy : y ∈ U.erase u)
    (hT : (δ / 2) ^ #T * #(candidates X H A ψ U u φ ∅) ≤ #(candidates X H A ψ U u φ T))
    (hlt : #(candidates X H A ψ U u φ (insert y T)) <
      (δ / 2) ^ #T * (δ / 2) * #(candidates X H A ψ U u φ ∅)) :
    φ y ∈ lowDegree X A ψ u y ε δ (candidates X H A ψ U u φ T) := by
  obtain ⟨hφ, -⟩ := mem_avoiding.1 hφ
  have h₀ := le_card_candidates_empty (X := X) (H := H) (U := U) (u := u) hψ hsA hdisj
    fun x hx ↦ hφ.apply_mem hx
  rw [candidates_insert] at hlt
  rw [lowDegree, ite_eq_left (by nlinarith [hAs (ψ u), (by positivity : (0 : ℝ) ≤ (δ / 2) ^ #T)])]
  exact mem_filter.2 ⟨hφ.apply_mem hy, by nlinarith⟩

/-- If `T` is a set of neighbors of `u` in `U.erase u`, at most
`#T * (2 * ε / β) * #(Φ (U.erase u))` partial embeddings on `U.erase u` satisfy
`#B_T < (δ / 2) ^ #T * #B_0`. -/
private lemma card_filter_card_candidates_lt_le [DecidableRel X.Adj] [DecidableRel H.Adj]
    [DecidableEq W] {U T : Finset α} {u : α} {s δ ε β : ℝ} (hsA : ∀ i, s ≤ #(A i))
    (hAs : ∀ i, #(A i) ≤ 2 * s) (hdisj : Pairwise (Disjoint on A))
    (hψ : ∀ i, #{x | ψ x = i} ≤ (1 - δ) * s)
    (hreg : ∀ x y, H.Adj x y →
      X.IsUniform ε (A (ψ x)) (A (ψ y)) ∧ δ ≤ X.edgeDensity (A (ψ x)) (A (ψ y))) (hδ : 0 < δ)
    (hδ₁ : δ ≤ 1) (hεδ : ε ≤ δ / 2) (hs : 0 < s) (hβ : 0 < β)
    (hU : ∀ y ∈ U.erase u, β * s * #(avoiding X H A ψ 𝓕 φ₀ ((U.erase u).erase y)) ≤
      #(avoiding X H A ψ 𝓕 φ₀ (U.erase u))) (hT : T ⊆ nbrs H U u) (hε : 2 * ε ≤ (δ / 2) ^ #T * δ) :
    #{φ ∈ avoiding X H A ψ 𝓕 φ₀ (U.erase u) |
      #(candidates X H A ψ U u φ T) < (δ / 2) ^ #T * #(candidates X H A ψ U u φ ∅)} ≤
        #T * (2 * ε / β) * #(avoiding X H A ψ 𝓕 φ₀ (U.erase u)) := by
  induction T using Finset.induction_on with
  | empty => simp
  | insert y T hy ih =>
    obtain ⟨hyT, hTT⟩ := insert_subset_iff.1 hT
    obtain ⟨hyU, hyu⟩ := mem_filter.1 hyT
    obtain ⟨huni, hden⟩ := hreg y u hyu.symm
    have hεT : 2 * ε ≤ (δ / 2) ^ #T * δ := by
      grw [hε, pow_le_pow_of_le_one (by positivity) (by linarith)
        (card_le_card (subset_insert y T))]
    have hsub : {φ ∈ avoiding X H A ψ 𝓕 φ₀ (U.erase u) |
        #(candidates X H A ψ U u φ (insert y T)) <
          (δ / 2) ^ #(insert y T) * #(candidates X H A ψ U u φ ∅)} ⊆
        {φ ∈ avoiding X H A ψ 𝓕 φ₀ (U.erase u) |
          #(candidates X H A ψ U u φ T) < (δ / 2) ^ #T * #(candidates X H A ψ U u φ ∅)} ∪
        {φ ∈ avoiding X H A ψ 𝓕 φ₀ (U.erase u) | φ y ∈ lowDegree X A ψ u y ε δ
          (candidates X H A ψ U u (((U.erase u).erase y).piecewise φ φ₀) T)} := by
      intro φ hφ
      obtain ⟨hφ, hlt⟩ := mem_filter.1 hφ
      rw [card_insert_of_notMem hy, pow_succ] at hlt
      rw [mem_union, mem_filter, mem_filter, candidates_piecewise_erase hyT hy hTT,
        or_iff_not_imp_left, not_and, not_lt]
      intro hTφ
      exact ⟨hφ, apply_mem_lowDegree hsA hAs hdisj hψ hδ huni.pos.le hs hεT hφ hyU (hTφ hφ) hlt⟩
    grw [hsub, card_union_le, Nat.cast_add, ih hTT hεT,
      card_filter_apply_mem_le fun φ' ↦ lowDegree X A ψ u y ε δ (candidates X H A ψ U u φ' T),
      Nat.cast_sum, sum_le_card_nsmul _ _ _ fun φ' _ ↦ card_lowDegree_le hAs huni hden hδ hεδ
        hs.le (candidates_subset U u φ' T), nsmul_eq_mul, card_insert_of_notMem hy]
    push_cast
    linarith [mul_mul_le_div_mul_of_mul_le hβ huni.pos.le (hU y hyU)]

open scoped Classical in
/-- The `u`-good partial embeddings on `U.erase u`: those with `#B_t ≥ (δ / 2) ^ t * #B_0`, where
`t` is the number of neighbors of `u` in `U.erase u`. -/
private noncomputable def good (X : SimpleGraph V) [DecidableRel X.Adj] (H : SimpleGraph α)
    [DecidableRel H.Adj] (A : W → Finset V) (ψ : α → W) (𝓕 : Set (SimpleGraph V)) (φ₀ : α → V)
    (U : Finset α) (u : α) (δ : ℝ) : Finset (α → V) :=
  {φ ∈ avoiding X H A ψ 𝓕 φ₀ (U.erase u) |
    (δ / 2) ^ #(nbrs H U u) * #(candidates X H A ψ U u φ ∅) ≤
      #(candidates X H A ψ U u φ (nbrs H U u))}

/-- If `k ≤ Δ` and `4 * Δ * ε ≤ β`, then `k * (2 * ε / β) ≤ 1 / 2`. -/
private lemma mul_two_mul_div_le {k Δ : ℕ} {ε β : ℝ} (hε₀ : 0 < ε) (hβ : 0 < β)
    (hεβ : 4 * Δ * ε ≤ β) (hk : k ≤ Δ) : k * (2 * ε / β) ≤ 1 / 2 := by
  rw [mul_div_assoc', div_le_iff₀ hβ]
  nlinarith [(Nat.cast_le (α := ℝ)).2 hk]

/-- At least half of the partial embeddings in `Φ (U.erase u)` are `u`-good. -/
private lemma card_avoiding_le_two_mul_card_good [DecidableRel X.Adj] [DecidableRel H.Adj]
    [DecidableEq W] {U : Finset α} {u : α} {s δ : ℝ} {Δ : ℕ} (hsA : ∀ i, s ≤ #(A i))
    (hAs : ∀ i, #(A i) ≤ 2 * s) (hdisj : Pairwise (Disjoint on A))
    (hψ : ∀ i, #{x | ψ x = i} ≤ (1 - δ) * s)
    (hreg : ∀ x y, H.Adj x y → X.IsUniform (epsilon δ Δ) (A (ψ x)) (A (ψ y)) ∧
      δ ≤ X.edgeDensity (A (ψ x)) (A (ψ y))) (hH : ∀ x, H.degree x ≤ Δ) (hΔ : 1 ≤ Δ) (hδ : 0 < δ)
    (hδ₁ : δ ≤ 1) (hs : 0 < s) (hP : ∀ U' ⊆ U.erase u, ∀ y ∈ U',
      beta δ Δ * s * #(avoiding X H A ψ 𝓕 φ₀ (U'.erase y)) ≤ #(avoiding X H A ψ 𝓕 φ₀ U')) :
    (#(avoiding X H A ψ 𝓕 φ₀ (U.erase u)) : ℝ) ≤ 2 * #(good X H A ψ 𝓕 φ₀ U u δ) := by
  classical
  have hT := card_nbrs_le hH U u
  have hbad := card_filter_card_candidates_lt_le (T := nbrs H U u) hsA hAs hdisj hψ hreg hδ hδ₁
    (epsilon_le_div_two hΔ hδ hδ₁) hs (beta_pos hδ) (hP _ subset_rfl) subset_rfl
    (by grw [two_mul_epsilon_le hΔ hδ hδ₁, pow_le_pow_of_le_one (by positivity) (by linarith) hT])
  have hsplit : (#(avoiding X H A ψ 𝓕 φ₀ (U.erase u)) : ℝ) ≤
      #{φ ∈ avoiding X H A ψ 𝓕 φ₀ (U.erase u) | #(candidates X H A ψ U u φ (nbrs H U u)) <
        (δ / 2) ^ #(nbrs H U u) * #(candidates X H A ψ U u φ ∅)} +
        #(good X H A ψ 𝓕 φ₀ U u δ) := by
    rw [← Nat.cast_add, Nat.cast_le]
    grw [← card_union_le]
    refine card_le_card ?_
    intro φ hφ
    simp only [good, mem_union, mem_filter, hφ, true_and]
    exact lt_or_ge _ _
  nlinarith [mul_le_mul_of_nonneg_right (mul_two_mul_div_le (epsilon_pos hΔ hδ) (beta_pos hδ)
    (four_mul_mul_epsilon_le hΔ hδ hδ₁) hT)
      (Nat.cast_nonneg (#(avoiding X H A ψ 𝓕 φ₀ (U.erase u))))]

/-- A `u`-good partial embedding has at least `4 * β * s` candidates for the image of `u`. -/
private lemma four_mul_beta_mul_le_card_candidates [DecidableRel X.Adj] [DecidableRel H.Adj]
    [DecidableEq W] {U : Finset α} {u : α} {s δ : ℝ} {Δ : ℕ} (hsA : ∀ i, s ≤ #(A i))
    (hdisj : Pairwise (Disjoint on A)) (hψ : ∀ i, #{x | ψ x = i} ≤ (1 - δ) * s)
    (hH : ∀ x, H.degree x ≤ Δ) (hδ : 0 < δ) (hδ₁ : δ ≤ 1) (hs : 0 < s) {φ : α → V}
    (hφ : φ ∈ good X H A ψ 𝓕 φ₀ U u δ) :
    4 * beta δ Δ * s ≤ #(candidates X H A ψ U u φ (nbrs H U u)) := by
  obtain ⟨hφ, h⟩ := mem_filter.1 hφ
  obtain ⟨hφ, -⟩ := mem_avoiding.1 hφ
  have h₀ := le_card_candidates_empty (X := X) (H := H) (U := U) (u := u) hψ hsA hdisj
    (fun x hx ↦ hφ.apply_mem hx)
  grw [← h, ← h₀, ← pow_le_pow_of_le_one (by positivity) (by linarith) (card_nbrs_le hH U u)]
  nlinarith [four_mul_beta_le (Δ := Δ) hδ, (by positivity : 0 ≤ (δ / 2) ^ Δ)]

/-- Extending an `𝓕`-avoiding partial embedding `φ` on `U.erase u` by a vertex `v ∈ B_t` gives a
partial embedding on `U` whose restriction to `U.erase u` is `φ`. -/
private lemma isPartialEmbedding_update [DecidableRel X.Adj] [DecidableRel H.Adj] {U : Finset α}
    {u : α} (hu : u ∈ U) {φ : α → V} {v : V} (hφ : φ ∈ avoiding X H A ψ 𝓕 φ₀ (U.erase u))
    (hv : v ∈ candidates X H A ψ U u φ (nbrs H U u)) :
    IsPartialEmbedding X H A ψ φ₀ U (update φ u v) ∧
      (U.erase u).piecewise (update φ u v) φ₀ ∈ avoiding X H A ψ 𝓕 φ₀ (U.erase u) := by
  obtain ⟨⟨hinj, hadj, hAφ, hout⟩, -⟩ := mem_avoiding.1 hφ
  obtain ⟨hvB, hvT⟩ := mem_filter.1 hv
  obtain ⟨hvA, hvim⟩ := mem_sdiff.1 hvB
  have hvT' (y) (hy : y ∈ U.erase u) (hyu : H.Adj u y) : X.Adj v (φ y) :=
    (hvT y (mem_filter.2 ⟨hy, hyu⟩)).symm
  have hne (x) (hx : x ∈ U.erase u) : φ x ≠ v := by
    intro h
    by_cases hxn : x ∈ nbrs H U u
    · exact (hvT x hxn).ne h
    · exact hvim (mem_image.2 ⟨x, mem_sdiff.2 ⟨hx, hxn⟩, h⟩)
  have hres : (U.erase u).piecewise (update φ u v) φ₀ = φ := by
    ext x
    grind [Finset.piecewise, update_apply]
  refine ⟨⟨?_, ?_, ?_, ?_⟩, ?_⟩
  · intro x hx y hy hxy
    grind [Set.InjOn, update_apply]
  · intro x hx y hy hxy
    grind [adj_comm, update_apply]
  · intro x hx
    grind [update_apply]
  · intro x hx
    rw [update_of_ne (by grind), hout x (by grind)]
  rwa [hres]

/-- The extensions of the `u`-good partial embeddings `φ` on `U.erase u` that send `u` to a vertex
of `B_t`. -/
private noncomputable def extensions (X : SimpleGraph V) [DecidableRel X.Adj] (H : SimpleGraph α)
    [DecidableRel H.Adj] (A : W → Finset V) (ψ : α → W) (𝓕 : Set (SimpleGraph V)) (φ₀ : α → V)
    (U : Finset α) (u : α) (δ : ℝ) : Finset (α → V) :=
  ((good X H A ψ 𝓕 φ₀ U u δ).sigma fun φ ↦ candidates X H A ψ U u φ (nbrs H U u)).image
    fun ⟨φ, v⟩ ↦ update φ u v

/-- An extension is a partial embedding on `U` whose restriction to `U.erase u` avoids `𝓕`. -/
private lemma mem_extensions [DecidableRel X.Adj] [DecidableRel H.Adj] {U : Finset α} {u : α}
    (hu : u ∈ U) {δ : ℝ} {ξ : α → V} (hξ : ξ ∈ extensions X H A ψ 𝓕 φ₀ U u δ) :
    IsPartialEmbedding X H A ψ φ₀ U ξ ∧
      (U.erase u).piecewise ξ φ₀ ∈ avoiding X H A ψ 𝓕 φ₀ (U.erase u) := by
  obtain ⟨⟨φ, v⟩, hp, rfl⟩ := mem_image.1 hξ
  obtain ⟨hφ, hv⟩ := mem_sigma.1 hp
  obtain ⟨hφ, -⟩ := mem_filter.1 hφ
  exact isPartialEmbedding_update hu hφ hv

/-- There are at least `2 * β * s * #(Φ (U.erase u))` extensions. -/
private lemma two_mul_mul_card_avoiding_le_card_extensions [DecidableRel X.Adj] [DecidableRel H.Adj]
    [DecidableEq W] {U : Finset α} {u : α} {s δ : ℝ} {Δ : ℕ} (hsA : ∀ i, s ≤ #(A i))
    (hAs : ∀ i, #(A i) ≤ 2 * s) (hdisj : Pairwise (Disjoint on A))
    (hψ : ∀ i, #{x | ψ x = i} ≤ (1 - δ) * s)
    (hreg : ∀ x y, H.Adj x y → X.IsUniform (epsilon δ Δ) (A (ψ x)) (A (ψ y)) ∧
      δ ≤ X.edgeDensity (A (ψ x)) (A (ψ y))) (hH : ∀ x, H.degree x ≤ Δ) (hΔ : 1 ≤ Δ) (hδ : 0 < δ)
    (hδ₁ : δ ≤ 1) (hs : 0 < s) (hP : ∀ U' ⊆ U.erase u, ∀ y ∈ U',
      beta δ Δ * s * #(avoiding X H A ψ 𝓕 φ₀ (U'.erase y)) ≤ #(avoiding X H A ψ 𝓕 φ₀ U')) :
    2 * beta δ Δ * s * #(avoiding X H A ψ 𝓕 φ₀ (U.erase u)) ≤
      #(extensions X H A ψ 𝓕 φ₀ U u δ) := by
  rw [extensions, card_image_of_injOn, card_sigma, Nat.cast_sum]
  · grw [← card_nsmul_le_sum _ _ _ fun φ hφ ↦ four_mul_beta_mul_le_card_candidates
      hsA hdisj hψ hH hδ hδ₁ hs hφ, nsmul_eq_mul]
    nlinarith [mul_le_mul_of_nonneg_left (card_avoiding_le_two_mul_card_good hsA hAs hdisj hψ hreg
      hH hΔ hδ hδ₁ hs hP (𝓕 := 𝓕) (φ₀ := φ₀)) (mul_pos (beta_pos (Δ := Δ) hδ) hs).le]
  rintro ⟨φ, v⟩ hp ⟨φ', v'⟩ hp' h
  simp only [coe_sigma, Set.mem_sigma_iff, good, coe_filter, Set.mem_ofPred_eq, mem_avoiding]
    at hp hp'
  obtain ⟨⟨⟨hφ, -⟩, -⟩, -⟩ := hp
  obtain ⟨⟨⟨hφ', -⟩, -⟩, -⟩ := hp'
  obtain rfl : v = v' := by simpa using congrFun h u
  congr
  ext x
  by_cases hx : x = u
  · rw [hx]
    exact (hφ.apply_eq_of_notMem (notMem_erase u U)).trans
      (hφ'.apply_eq_of_notMem (notMem_erase u U)).symm
  · simpa [hx] using congrFun h x

/-- The number `v(F)` of vertices of `F` that lie on an edge. -/
private noncomputable abbrev vertexCount (F : SimpleGraph V) : ℕ := F.support.ncard

/-- The number `c(F)` of connected components of `F` on the vertices that lie on an edge. -/
private noncomputable abbrev componentCount (F : SimpleGraph V) : ℕ :=
  Nat.card (F.induce F.support).ConnectedComponent

omit [Fintype V] [DecidableEq V] in
/-- Every component of `F` on the vertices that lie on an edge has at least two vertices, so
`2 * c(F) ≤ v(F)`. -/
private lemma two_mul_componentCount_le [Finite V] (F : SimpleGraph V) :
    2 * componentCount F ≤ vertexCount F := by
  rw [vertexCount, ← Nat.card_coe_set_eq]
  refine two_mul_card_connectedComponent_le_card ?_
  rintro ⟨a, ha⟩
  obtain ⟨b, hab⟩ := F.mem_support.1 ha
  exact ⟨⟨b, F.mem_support.2 ⟨a, hab.symm⟩⟩, hab⟩

open scoped Classical in
/-- The partial embeddings `ξ` on `U` whose restriction to `U.erase u` avoids `𝓕` and whose image
contains `F`. -/
private noncomputable def covering (X : SimpleGraph V) (H : SimpleGraph α) (A : W → Finset V)
    (ψ : α → W) (𝓕 : Set (SimpleGraph V)) (φ₀ : α → V) (U : Finset α) (u : α) (F : SimpleGraph V) :
    Finset (α → V) :=
  {ξ | IsPartialEmbedding X H A ψ φ₀ U ξ ∧
    (U.erase u).piecewise ξ φ₀ ∈ avoiding X H A ψ 𝓕 φ₀ (U.erase u) ∧ Covers H U ξ F}

private lemma mem_covering {U : Finset α} {u : α} {F : SimpleGraph V} {ξ : α → V} :
    ξ ∈ covering X H A ψ 𝓕 φ₀ U u F ↔ IsPartialEmbedding X H A ψ φ₀ U ξ ∧
      (U.erase u).piecewise ξ φ₀ ∈ avoiding X H A ψ 𝓕 φ₀ (U.erase u) ∧ Covers H U ξ F := by
  simp [covering]

/-- An extension `ξ` on `U` whose restriction to `U.erase u` avoids `𝓕` and whose image contains
`F ∈ 𝓕` comes from a homomorphism `ζ` from `F` on its support into `H` whose range contains `u`,
with `ζ t ∈ U` and `ξ (ζ t) = t` for every vertex `t` of `F`. -/
private lemma exists_isHom_of_mem_covering {U : Finset α} {u : α} {F : SimpleGraph V} (hF : F ∈ 𝓕)
    {ξ : α → V} (hξ : ξ ∈ covering X H A ψ 𝓕 φ₀ U u F) :
    ∃ ζ : F.support → α, (∀ ⦃a b⦄, (F.induce F.support).Adj a b → H.Adj (ζ a) (ζ b)) ∧
      (∃ t, ζ t = u) ∧ ∀ t, ζ t ∈ U ∧ ξ (ζ t) = t := by
  obtain ⟨⟨hinj, -, -, -⟩, hres, hcov⟩ := mem_covering.1 hξ
  have hsurj (t : F.support) : ∃ x, x ∈ U ∧ ξ x = t := by
    obtain ⟨w, htw⟩ := F.mem_support.1 t.prop
    obtain ⟨x, hx, -, -, -, hxt, -⟩ := hcov htw
    exact ⟨x, hx, hxt⟩
  choose ζ hζU hζ using hsurj
  have key (x) (hx : x ∈ U) (t : F.support) (h : ξ x = t) : ζ t = x :=
    hinj (hζU t) hx ((hζ t).trans h.symm)
  refine ⟨ζ, ?_, ?_, fun t ↦ ⟨hζU t, hζ t⟩⟩
  · intro a b hab
    obtain ⟨x, hx, y, hy, hxy, hxa, hyb⟩ := hcov (comap_adj.1 hab)
    rw [key x hx a hxa, key y hy b hyb]
    exact hxy
  obtain ⟨-, hnc⟩ := mem_avoiding.1 hres
  simp only [Covers, not_forall, not_exists, not_and] at hnc
  obtain ⟨a, b, hab, hno⟩ := hnc F hF
  obtain ⟨x, hx, y, hy, hxy, hxa, hyb⟩ := hcov hab
  by_cases hxu : x = u
  · exact ⟨⟨a, F.mem_support.2 ⟨b, hab⟩⟩, (key x hx _ hxa).trans hxu⟩
  by_cases hyu : y = u
  · exact ⟨⟨b, F.mem_support.2 ⟨a, hab.symm⟩⟩, (key y hy _ hyb).trans hyu⟩
  exact (hno x (mem_erase.2 ⟨hxu, hx⟩) y (mem_erase.2 ⟨hyu, hy⟩) hxy
    (by simp [piecewise, hxu, hx, hxa]) (by simp [piecewise, hyu, hy, hyb])).elim

open scoped Classical in
/-- An extension `ξ` with `ξ (ζ t) = t` for every vertex `t` of `F` is determined by its restriction
to `U` minus the range of `ζ`, which is an `𝓕`-avoiding partial embedding. -/
private lemma card_filter_covering_le_card_avoiding_sdiff {U : Finset α} {u : α} {F : SimpleGraph V}
    (ζ : F.support → α) (hu : ∃ t, ζ t = u) :
    #{ξ ∈ covering X H A ψ 𝓕 φ₀ U u F | ∀ t, ζ t ∈ U ∧ ξ (ζ t) = (t : V)} ≤
      #(avoiding X H A ψ 𝓕 φ₀ (U \ univ.image ζ)) := by
  refine card_le_card_of_injOn (fun ξ ↦ (U \ univ.image ζ).piecewise ξ φ₀) ?_ ?_
  · intro ξ hξ
    simp only [mem_filter, mem_coe, mem_covering] at hξ
    obtain ⟨⟨-, hres, -⟩, -⟩ := hξ
    refine piecewise_mem_avoiding (by grind) hres ?_
    intro x hx
    rw [piecewise_eq_of_mem _ _ _ (by grind)]
  · intro ξ hξ ξ' hξ' h
    simp only [coe_filter, Set.mem_ofPred_eq, mem_covering] at hξ hξ'
    obtain ⟨⟨hξ, -⟩, hξζ⟩ := hξ
    obtain ⟨⟨hξ', -⟩, hξ'ζ⟩ := hξ'
    ext x
    by_cases hx : x ∈ U \ univ.image ζ
    · simpa [piecewise_eq_of_mem _ _ _ hx] using congrFun h x
    by_cases hxT : x ∈ univ.image ζ
    · obtain ⟨t, -, rfl⟩ := mem_image.1 hxT
      grind
    · rw [hξ.apply_eq_of_notMem (by grind), hξ'.apply_eq_of_notMem (by grind)]

open scoped Classical in
/-- Let `ζ` be a map from the support of `F` to `α` whose range contains `u`. At most
`#(Φ (U.erase u)) / b ^ (v(F) - 1)` extensions `ξ` on `U` whose restriction to `U.erase u` avoids
`𝓕` satisfy `ζ t ∈ U` and `ξ (ζ t) = t` for every vertex `t` of `F`. -/
private lemma card_filter_covering_le_div {U : Finset α} {u : α} {b : ℝ} (hb : 0 < b)
    (hP : ∀ U' ⊆ U.erase u, ∀ y ∈ U',
      b * #(avoiding X H A ψ 𝓕 φ₀ (U'.erase y)) ≤ #(avoiding X H A ψ 𝓕 φ₀ U')) {F : SimpleGraph V}
    (ζ : F.support → α) (hu : ∃ t, ζ t = u) :
    #{ξ ∈ covering X H A ψ 𝓕 φ₀ U u F | ∀ t, ζ t ∈ U ∧ ξ (ζ t) = (t : V)} ≤
      #(avoiding X H A ψ 𝓕 φ₀ (U.erase u)) / b ^ (vertexCount F - 1) := by
  obtain hne | ⟨ξ₀, hξ₀⟩ := Finset.eq_empty_or_nonempty
    {ξ ∈ covering X H A ψ 𝓕 φ₀ U u F | ∀ t, ζ t ∈ U ∧ ξ (ζ t) = (t : V)}
  · rw [hne, card_empty, Nat.cast_zero]
    positivity
  obtain ⟨-, hξ₀⟩ := mem_filter.1 hξ₀
  choose hζU hζ using hξ₀
  have hpow := pow_mul_card_avoiding_sdiff_le hb.le hP (S := (univ.image ζ).erase u) (by grind)
  rw [(by grind : U.erase u \ (univ.image ζ).erase u = U \ univ.image ζ),
    card_erase_of_mem (by simpa using hu),
    card_image_of_injective _ fun t t' h ↦ Subtype.ext (by grind), card_univ,
    ← Nat.card_eq_fintype_card, Nat.card_coe_set_eq] at hpow
  rw [le_div_iff₀ (by positivity), mul_comm]
  grw [card_filter_covering_le_card_avoiding_sdiff ζ hu]
  exact hpow

omit [Fintype V] [DecidableEq α] in
/-- By the disjointness of the parts, the vertices `x` with `t ∈ A (ψ x)` lie in one fiber of `ψ`,
so there are at most `s` of them. -/
private lemma card_filter_mem_le [DecidableEq W] {δ s : ℝ} (hψ : ∀ i, #{x | ψ x = i} ≤ (1 - δ) * s)
    (hdisj : Pairwise (Disjoint on A)) (hδ : 0 ≤ δ) (hs : 0 ≤ s) (t : V) :
    #{x | t ∈ A (ψ x)} ≤ ⌊s⌋₊ := by
  refine Nat.le_floor ?_
  by_cases h : ∃ x, t ∈ A (ψ x)
  · obtain ⟨x₀, hx₀⟩ := h
    grw [card_le_card (t := {x | ψ x = ψ x₀}) ?_, hψ (ψ x₀)]
    · nlinarith
    intro x hx
    simp only [mem_filter, mem_univ, true_and] at hx ⊢
    by_contra hne
    exact Finset.disjoint_left.1 (hdisj hne) hx hx₀
  · simpa [not_exists.1 h] using hs

open scoped Classical in
/-- For `F ∈ 𝓕` with `f` vertices and `c` components, at most
`f * s ^ (c - 1) * Δ ^ (f - c) / (β * s) ^ (f - 1) * #(Φ (U.erase u))` partial embeddings on `U`
whose restriction to `U.erase u` avoids `𝓕` contain `F` in their image: there are `f` choices for
the vertex of `F` mapped to `u`, at most `s` for the vertex of `H` mapped to each other root of a
spanning forest of `F`, and at most `Δ` for each further vertex. -/
private lemma card_covering_le [DecidableRel H.Adj] [DecidableEq W] {U : Finset α} {u : α}
    {s δ β : ℝ} {Δ : ℕ} (hψ : ∀ i, #{x | ψ x = i} ≤ (1 - δ) * s) (hdisj : Pairwise (Disjoint on A))
    (hδ : 0 ≤ δ) (hs : 0 < s) (hβ : 0 < β) (hH : ∀ x, H.degree x ≤ Δ)
    (hP : ∀ U' ⊆ U.erase u, ∀ y ∈ U',
      β * s * #(avoiding X H A ψ 𝓕 φ₀ (U'.erase y)) ≤ #(avoiding X H A ψ 𝓕 φ₀ U'))
    {F : SimpleGraph V} (hF : F ∈ 𝓕) :
    #(covering X H A ψ 𝓕 φ₀ U u F) ≤ vertexCount F * s ^ (componentCount F - 1) *
      Δ ^ (vertexCount F - componentCount F) / (β * s) ^ (vertexCount F - 1) *
        #(avoiding X H A ψ 𝓕 φ₀ (U.erase u)) := by
  set Z : Finset (F.support → α) := {ζ | (∀ ⦃a b⦄, (F.induce F.support).Adj a b →
    H.Adj (ζ a) (ζ b)) ∧ (∀ t : F.support, ζ t ∈ ({x | (t : V) ∈ A (ψ x)} : Finset α)) ∧
      ∃ t, ζ t = u}
  have hcov : covering X H A ψ 𝓕 φ₀ U u F ⊆ Z.biUnion fun ζ ↦
      {ξ ∈ covering X H A ψ 𝓕 φ₀ U u F | ∀ t, ζ t ∈ U ∧ ξ (ζ t) = (t : V)} := by
    intro ξ hξ
    obtain ⟨ζ, hζ, hu, hζξ⟩ := exists_isHom_of_mem_covering hF hξ
    obtain ⟨hξe, -⟩ := mem_covering.1 hξ
    refine mem_biUnion.2 ⟨ζ, mem_filter.2 ⟨mem_univ _, hζ, ?_, hu⟩, mem_filter.2 ⟨hξ, hζξ⟩⟩
    intro t
    obtain ⟨htU, htξ⟩ := hζξ t
    exact mem_filter.2 ⟨mem_univ _, htξ ▸ hξe.apply_mem htU⟩
  have hZ : #Z ≤ vertexCount F * (⌊s⌋₊ ^ (componentCount F - 1) *
      Δ ^ (vertexCount F - componentCount F)) := by
    rw [← Set.ncard_coe_finset, coe_filter_univ]
    grw [ncard_setOf_isHom_forall_mem_exists_apply_eq_le (G := F.induce F.support) hH
      (fun t ↦ card_filter_mem_le hψ hdisj hδ hs.le t) u, Nat.card_coe_set_eq]
  have hFib (ζ) (hζ : ζ ∈ Z) := by
    obtain ⟨-, -, -, hu⟩ := mem_filter.1 hζ
    exact card_filter_covering_le_div (mul_pos hβ hs) hP ζ hu
  grw [hcov, card_biUnion_le, Nat.cast_sum, sum_le_card_nsmul _ _ _ hFib, nsmul_eq_mul,
    Nat.cast_le.2 hZ]
  push_cast
  grw [Nat.floor_le hs.le]
  apply le_of_eq
  ring

/-- If `1 ≤ c`, `2 * c ≤ f`, `16 * ε * Δ ≤ β ^ 2` and `N ≤ (ε * s) ^ (f - c + 1)`, then
`N * (f * s ^ (c - 1) * Δ ^ (f - c) / (β * s) ^ (f - 1)) ≤ ε * s * (f * (1 / 4) ^ f)`. -/
private lemma mul_div_pow_le {f c Δ : ℕ} {s ε β N : ℝ} (hc : 1 ≤ c) (hcf : 2 * c ≤ f) (hs : 0 < s)
    (hβ : 0 < β) (hβ₁ : β ≤ 1) (hε : 0 ≤ ε) (hεΔ : 16 * ε * Δ ≤ β ^ 2)
    (hN : N ≤ (ε * s) ^ (f - c + 1)) :
    N * (f * s ^ (c - 1) * Δ ^ (f - c) / (β * s) ^ (f - 1)) ≤ ε * s * (f * (1 / 4) ^ f) := by
  obtain ⟨c, rfl⟩ : ∃ c', c = c' + 1 := ⟨c - 1, by grind⟩
  obtain ⟨d, rfl⟩ : ∃ d, f = 2 * c + 2 + d := ⟨f - (2 * c + 2), by grind⟩
  rw [(by grind : 2 * c + 2 + d - (c + 1) + 1 = c + d + 2)] at hN
  rw [(by grind : c + 1 - 1 = c), (by grind : 2 * c + 2 + d - (c + 1) = c + 1 + d),
    (by grind : 2 * c + 2 + d - 1 = 2 * c + 1 + d)]
  calc N * ((2 * c + 2 + d : ℕ) * s ^ c * Δ ^ (c + 1 + d) / (β * s) ^ (2 * c + 1 + d))
      ≤ (ε * s) ^ (c + d + 2) *
          ((2 * c + 2 + d : ℕ) * s ^ c * Δ ^ (c + 1 + d) / (β * s) ^ (2 * c + 1 + d)) := by
        gcongr
    _ = ε * s * (2 * c + 2 + d : ℕ) * (16 * ε * Δ) ^ (c + 1 + d) /
          (16 ^ (c + 1 + d) * β ^ (2 * c + 1 + d)) := by
        field_simp
        ring
    _ ≤ ε * s * (2 * c + 2 + d : ℕ) * (β ^ 2) ^ (c + 1 + d) /
          (16 ^ (c + 1 + d) * β ^ (2 * c + 1 + d)) := by
        gcongr
    _ = ε * s * ((2 * c + 2 + d : ℕ) * (1 / 16) ^ (c + 1 + d) * β ^ (d + 1)) := by
        rw [one_div_pow]
        field_simp
        ring
    _ ≤ ε * s * ((2 * c + 2 + d : ℕ) * (1 / 4) ^ (2 * c + 2 + d)) := by
        grw [pow_le_one₀ hβ.le hβ₁, mul_one,
          (by norm_num [pow_mul] : (1 / 16 : ℝ) ^ (c + 1 + d) = (1 / 4) ^ (2 * (c + 1 + d))),
          pow_le_pow_of_le_one (by norm_num) (by norm_num)
            (by grind : 2 * c + 2 + d ≤ 2 * (c + 1 + d))]

omit [Fintype V] [DecidableEq V] in
/-- If `𝓕` has at most `(ε * s) ^ (f - c + 1)` graphs with `f` vertices and `c` components, then
these graphs contribute at most `ε * s * (f * (1 / 4) ^ f)` to the sum over `F ∈ 𝓕` of
`v(F) * s ^ (c(F) - 1) * Δ ^ (v(F) - c(F)) / (β * s) ^ (v(F) - 1)`. -/
private lemma sum_filter_vertexCount_componentCount_le [Finite V] {s ε β : ℝ} {Δ f c : ℕ}
    (hs : 0 < s) (hβ : 0 < β) (hβ₁ : β ≤ 1) (hε : 0 ≤ ε) (hεΔ : 16 * ε * Δ ≤ β ^ 2)
    (h𝓕 : {F ∈ 𝓕 | vertexCount F = f ∧ componentCount F = c}.ncard ≤ (ε * s) ^ (f - c + 1))
    (hc : 1 ≤ c) (hcf : 2 * c ≤ f) :
    ∑ F ∈ (Set.toFinite 𝓕).toFinset with vertexCount F = f ∧ componentCount F = c,
      vertexCount F * s ^ (componentCount F - 1) * Δ ^ (vertexCount F - componentCount F) /
        (β * s) ^ (vertexCount F - 1) ≤ ε * s * (f * (1 / 4) ^ f) := by
  classical
  rw [sum_eq_card_nsmul (b := f * s ^ (c - 1) * Δ ^ (f - c) / (β * s) ^ (f - 1)), nsmul_eq_mul,
    ← Set.ncard_coe_finset, coe_filter]
  · simp only [Set.Finite.mem_toFinset]
    exact mul_div_pow_le hc hcf hs hβ hβ₁ hε hεΔ h𝓕
  intro F hF
  obtain ⟨-, rfl, rfl⟩ := mem_filter.1 hF
  rfl

omit [Fintype V] [DecidableEq V] in
/-- If `16 * ε * Δ ≤ β ^ 2` and `𝓕` has at most `(ε * s) ^ (f - c + 1)` graphs with `f` vertices and
`c` components, then the sum over `F ∈ 𝓕` of
`v(F) * s ^ (c(F) - 1) * Δ ^ (v(F) - c(F)) / (β * s) ^ (v(F) - 1)` is at most `ε * s`, since
`∑ f, f ^ 2 * (1 / 4) ^ f ≤ 1`. -/
private lemma sum_le_of_ncard_le [Finite V] (hbot : ⊥ ∉ 𝓕) {s ε β : ℝ} {Δ : ℕ} (hs : 0 < s)
    (hβ : 0 < β) (hβ₁ : β ≤ 1) (hε : 0 ≤ ε) (hεΔ : 16 * ε * Δ ≤ β ^ 2)
    (h𝓕 : ∀ f c, 0 < f → 0 < c →
      {F ∈ 𝓕 | vertexCount F = f ∧ componentCount F = c}.ncard ≤ (ε * s) ^ (f - c + 1)) :
    ∑ F ∈ (Set.toFinite 𝓕).toFinset, vertexCount F * s ^ (componentCount F - 1) *
      Δ ^ (vertexCount F - componentCount F) / (β * s) ^ (vertexCount F - 1) ≤ ε * s := by
  classical
  have hkey : ∀ F ∈ (Set.toFinite 𝓕).toFinset, (⟨vertexCount F, componentCount F⟩ : (_ : ℕ) × ℕ) ∈
      (range (Nat.card V + 1)).sigma fun f ↦ Icc 1 (f / 2) := by
    intro F hF
    obtain ⟨a, b, hab⟩ := ne_bot_iff_exists_adj.1
      fun h ↦ hbot (h ▸ (Set.Finite.mem_toFinset _).1 hF)
    have : Nonempty (F.induce F.support).ConnectedComponent :=
      ⟨(F.induce F.support).connectedComponentMk ⟨a, F.mem_support.2 ⟨b, hab⟩⟩⟩
    exact mem_sigma.2 ⟨mem_range.2 (Nat.lt_succ_of_le (Set.ncard_le_card _)),
      mem_Icc.2 ⟨Nat.card_pos, (Nat.le_div_iff_mul_le two_pos).2
        (by grind [two_mul_componentCount_le F])⟩⟩
  rw [← sum_fiberwise_of_maps_to hkey]
  calc _ ≤ ∑ ⟨f, _⟩ ∈ (range (Nat.card V + 1)).sigma fun f ↦ Icc 1 (f / 2),
          ε * s * (f * (1 / 4) ^ f) := by
        apply sum_le_sum
        rintro ⟨f, c⟩ hp
        obtain ⟨-, hc⟩ := mem_sigma.1 hp
        obtain ⟨hc, hcf⟩ := mem_Icc.1 hc
        simp only [Sigma.mk.inj_iff, heq_eq_eq]
        exact sum_filter_vertexCount_componentCount_le hs hβ hβ₁ hε hεΔ
          (h𝓕 f c (by grind) hc) hc (by grind [Nat.le_div_iff_mul_le two_pos])
    _ = ε * s * ∑ f ∈ range (Nat.card V + 1), ((f / 2 : ℕ) : ℝ) * (f * (1 / 4) ^ f) := by
        rw [sum_sigma, mul_sum]
        congr with f
        rw [sum_const, Nat.card_Icc, nsmul_eq_mul, Nat.add_sub_cancel]
        ring
    _ ≤ ε * s * ∑ f ∈ range (Nat.card V + 1), (f : ℝ) ^ 2 * (1 / 4) ^ f := by
        gcongr ε * s * ?_
        apply sum_le_sum
        intro f _
        rw [sq, mul_assoc]
        exact mul_le_mul_of_nonneg_right (by exact_mod_cast Nat.div_le_self f 2) (by positivity)
    _ ≤ ε * s * (1 / 4 * (1 + 1 / 4) / (1 - 1 / 4) ^ 3) := by
        gcongr
        exact sum_le_hasSum _ (fun f _ ↦ by positivity)
          (hasSum_sq_mul_geometric_of_norm_lt_one (by norm_num))
    _ ≤ ε * s := by
        apply mul_le_of_le_one_right (by positivity)
        norm_num

open scoped Classical in
/-- At most `ε * s * #(Φ (U.erase u))` partial embeddings on `U` in a set `𝓔` of maps whose
restrictions to `U.erase u` avoid `𝓕` contain a graph of `𝓕` in their image. -/
private lemma card_filter_exists_covers_le [DecidableRel H.Adj] [DecidableEq W] {U : Finset α}
    {u : α} {s δ ε β : ℝ} {Δ : ℕ} (hψ : ∀ i, #{x | ψ x = i} ≤ (1 - δ) * s)
    (hdisj : Pairwise (Disjoint on A)) (hδ : 0 ≤ δ) (hs : 0 < s) (hβ : 0 < β) (hβ₁ : β ≤ 1)
    (hε : 0 ≤ ε) (hεΔ : 16 * ε * Δ ≤ β ^ 2) (hH : ∀ x, H.degree x ≤ Δ) (hbot : ⊥ ∉ 𝓕)
    (h𝓕 : ∀ f c, 0 < f → 0 < c →
      {F ∈ 𝓕 | vertexCount F = f ∧ componentCount F = c}.ncard ≤ (ε * s) ^ (f - c + 1))
    (hP : ∀ U' ⊆ U.erase u, ∀ y ∈ U',
      β * s * #(avoiding X H A ψ 𝓕 φ₀ (U'.erase y)) ≤ #(avoiding X H A ψ 𝓕 φ₀ U'))
    {𝓔 : Finset (α → V)} (h𝓔 : ∀ ξ ∈ 𝓔, IsPartialEmbedding X H A ψ φ₀ U ξ ∧
      (U.erase u).piecewise ξ φ₀ ∈ avoiding X H A ψ 𝓕 φ₀ (U.erase u)) :
    #{ξ ∈ 𝓔 | ∃ F ∈ 𝓕, Covers H U ξ F} ≤ ε * s * #(avoiding X H A ψ 𝓕 φ₀ (U.erase u)) := by
  have hsub : {ξ ∈ 𝓔 | ∃ F ∈ 𝓕, Covers H U ξ F} ⊆
      (Set.toFinite 𝓕).toFinset.biUnion (covering X H A ψ 𝓕 φ₀ U u) := by
    intro ξ hξ
    obtain ⟨hξ𝓔, F, hF, hcov⟩ := mem_filter.1 hξ
    obtain ⟨hξ, hres⟩ := h𝓔 ξ hξ𝓔
    exact mem_biUnion.2 ⟨F, (Set.Finite.mem_toFinset _).2 hF, mem_covering.2 ⟨hξ, hres, hcov⟩⟩
  grw [hsub, card_biUnion_le, Nat.cast_sum, sum_le_sum fun F hF ↦ card_covering_le hψ hdisj hδ hs
    hβ hH hP ((Set.Finite.mem_toFinset _).1 hF), ← sum_mul,
    sum_le_of_ncard_le hbot hs hβ hβ₁ hε hεΔ h𝓕]

/-- If `β * s * #(Φ (U'.erase y)) ≤ #(Φ U')` for every `y ∈ U' ⊂ U`, then
`β * s * #(Φ (U.erase u)) ≤ #(Φ U)` for every `u ∈ U`. -/
private lemma mul_card_avoiding_erase_le_of_forall_ssubset [DecidableRel X.Adj] [DecidableRel H.Adj]
    [DecidableEq W] {U : Finset α} {u : α} (hu : u ∈ U) {s δ : ℝ} {Δ : ℕ} (hsA : ∀ i, s ≤ #(A i))
    (hAs : ∀ i, #(A i) ≤ 2 * s) (hdisj : Pairwise (Disjoint on A))
    (hψ : ∀ i, #{x | ψ x = i} ≤ (1 - δ) * s)
    (hreg : ∀ x y, H.Adj x y → X.IsUniform (epsilon δ Δ) (A (ψ x)) (A (ψ y)) ∧
      δ ≤ X.edgeDensity (A (ψ x)) (A (ψ y))) (hH : ∀ x, H.degree x ≤ Δ) (hbot : ⊥ ∉ 𝓕)
    (h𝓕 : ∀ f c, 0 < f → 0 < c → {F ∈ 𝓕 | vertexCount F = f ∧ componentCount F = c}.ncard ≤
      (epsilon δ Δ * s) ^ (f - c + 1)) (hΔ : 1 ≤ Δ) (hδ : 0 < δ) (hδ₁ : δ ≤ 1) (hs : 0 < s)
    (IH : ∀ U' ⊂ U, ∀ y ∈ U',
      beta δ Δ * s * #(avoiding X H A ψ 𝓕 φ₀ (U'.erase y)) ≤ #(avoiding X H A ψ 𝓕 φ₀ U')) :
    beta δ Δ * s * #(avoiding X H A ψ 𝓕 φ₀ (U.erase u)) ≤ #(avoiding X H A ψ 𝓕 φ₀ U) := by
  classical
  have hP : ∀ U' ⊆ U.erase u, ∀ y ∈ U',
      beta δ Δ * s * #(avoiding X H A ψ 𝓕 φ₀ (U'.erase y)) ≤ #(avoiding X H A ψ 𝓕 φ₀ U') :=
    fun U' h ↦ IH U' (h.trans_ssubset (erase_ssubset hu))
  have hgood : {ξ ∈ extensions X H A ψ 𝓕 φ₀ U u δ | ¬ ∃ F ∈ 𝓕, Covers H U ξ F} ⊆
      avoiding X H A ψ 𝓕 φ₀ U := by
    intro ξ hξ
    obtain ⟨hξ, hF⟩ := mem_filter.1 hξ
    obtain ⟨hξ, -⟩ := mem_extensions hu hξ
    simp only [not_exists, not_and] at hF
    exact mem_avoiding.2 ⟨hξ, hF⟩
  have hsplit := card_filter_add_card_filter_not (s := extensions X H A ψ 𝓕 φ₀ U u δ)
    (fun ξ ↦ ∃ F ∈ 𝓕, Covers H U ξ F)
  rify at hsplit
  grw [← card_le_card hgood]
  nlinarith [two_mul_mul_card_avoiding_le_card_extensions hsA hAs hdisj hψ hreg hH hΔ hδ hδ₁ hs
    hP (𝓕 := 𝓕) (φ₀ := φ₀), card_filter_exists_covers_le hψ hdisj hδ.le hs (beta_pos hδ)
    (beta_le_one hδ hδ₁) (epsilon_pos hΔ hδ).le (sixteen_mul_epsilon_mul hΔ δ).le hH hbot h𝓕
    hP (𝓔 := extensions X H A ψ 𝓕 φ₀ U u δ) fun ξ hξ ↦ mem_extensions hu hξ,
    sixteen_mul_epsilon_le hΔ hδ hδ₁, epsilon_pos hΔ hδ,
    (Nat.cast_nonneg #(avoiding X H A ψ 𝓕 φ₀ (U.erase u)) : (0 : ℝ) ≤ _)]

/-- The induction: `β * s * #(Φ (U.erase u)) ≤ #(Φ U)` for every `u ∈ U`. -/
private lemma mul_card_avoiding_erase_le [DecidableRel X.Adj] [DecidableRel H.Adj] [DecidableEq W]
    {s δ : ℝ} {Δ : ℕ} (hsA : ∀ i, s ≤ #(A i)) (hAs : ∀ i, #(A i) ≤ 2 * s)
    (hdisj : Pairwise (Disjoint on A)) (hψ : ∀ i, #{x | ψ x = i} ≤ (1 - δ) * s)
    (hreg : ∀ x y, H.Adj x y → X.IsUniform (epsilon δ Δ) (A (ψ x)) (A (ψ y)) ∧
      δ ≤ X.edgeDensity (A (ψ x)) (A (ψ y))) (hH : ∀ x, H.degree x ≤ Δ) (hbot : ⊥ ∉ 𝓕)
    (h𝓕 : ∀ f c, 0 < f → 0 < c → {F ∈ 𝓕 | vertexCount F = f ∧ componentCount F = c}.ncard ≤
      (epsilon δ Δ * s) ^ (f - c + 1)) (hΔ : 1 ≤ Δ) (hδ : 0 < δ) (hδ₁ : δ ≤ 1) (hs : 0 < s)
    (U : Finset α) {u : α} (hu : u ∈ U) :
    beta δ Δ * s * #(avoiding X H A ψ 𝓕 φ₀ (U.erase u)) ≤ #(avoiding X H A ψ 𝓕 φ₀ U) := by
  induction U using Finset.strongInduction generalizing u with
  | H U ih =>
    exact mul_card_avoiding_erase_le_of_forall_ssubset hu hsA hAs hdisj hψ hreg hH hbot h𝓕 hΔ hδ
      hδ₁ hs ih

omit [Fintype V] [DecidableEq V] [DecidableEq α] in
/-- Let `K` be a graph on `W`, let `Δ ≥ 1`, `δ ∈ (0, 1]`, `s > 0` and `ε = epsilon δ Δ`. Let `X` be
a graph on `V` and let `A i` be pairwise disjoint sets of between `s` and `2 * s` vertices of `X`,
one for each vertex `i` of `K`. Suppose that

1. `𝓕` is a family of nonempty graphs on `V` with at most `(ε * s) ^ (f - c + 1)` graphs with `f`
   vertices and `c` connected components,
2. `H` has maximum degree at most `Δ`,
3. `ψ : H →g K` is a homomorphism whose fibers have at most `(1 - δ) * s` vertices, and
4. `(A i, A j)` is an `ε`-uniform pair of density at least `δ` for every edge `ij` of `K`.

Then `X` contains a copy of `H` whose image contains no graph of `𝓕`. -/
lemma exists_copy_forall_not_le_map_of_isUniform [Finite V] [DecidableRel X.Adj]
    [DecidableRel H.Adj] [DecidableEq W] {K : SimpleGraph W} {δ s : ℝ} {Δ : ℕ}
    (h𝓕 : ∀ f c, 0 < f → 0 < c → {F ∈ 𝓕 | F.support.ncard = f ∧
      Nat.card (F.induce F.support).ConnectedComponent = c}.ncard ≤ (epsilon δ Δ * s) ^ (f - c + 1))
    (hbot : ⊥ ∉ 𝓕) (hH : ∀ x, H.degree x ≤ Δ) (ψ : H →g K) (hψ : ∀ i, #{x | ψ x = i} ≤ (1 - δ) * s)
    (hA : ∀ i, s ≤ #(A i) ∧ #(A i) ≤ 2 * s) (hdisj : Pairwise (Disjoint on A))
    (hK : ∀ i j, K.Adj i j → X.IsUniform (epsilon δ Δ) (A i) (A j) ∧ δ ≤ X.edgeDensity (A i) (A j))
    (hΔ : 1 ≤ Δ) (hδ : 0 < δ) (hδ₁ : δ ≤ 1) (hs : 0 < s) :
    ∃ f : H.Copy X, ∀ F ∈ 𝓕, ¬ F ≤ H.map f := by
  classical
  obtain ⟨_⟩ := nonempty_fintype V
  obtain ⟨hsA, hAs⟩ := forall_and.1 hA
  choose φ₀ _ using fun x ↦
    card_pos.1 (by exact_mod_cast hs.trans_le (hsA (ψ x)) : 0 < #(A (ψ x)))
  have hreg (x y) (hxy : H.Adj x y) := hK (ψ x) (ψ y) (ψ.map_adj hxy)
  have hcard := pow_mul_card_avoiding_sdiff_le (mul_pos (beta_pos hδ) hs).le (U := univ)
    (S := univ) (fun U' _ u hu ↦ mul_card_avoiding_erase_le (φ₀ := φ₀) hsA hAs hdisj hψ hreg hH
      hbot h𝓕 hΔ hδ hδ₁ hs U' hu) subset_rfl
  rw [sdiff_self] at hcard
  obtain ⟨φ, hφ⟩ : (avoiding X H A ψ 𝓕 φ₀ univ).Nonempty := by
    rw [← card_pos, ← Nat.cast_pos (α := ℝ)]
    grw [← hcard]
    exact mul_pos (pow_pos (mul_pos (beta_pos hδ) hs) _)
      (by exact_mod_cast card_pos.2 ⟨φ₀, mem_avoiding_empty hbot⟩)
  obtain ⟨⟨hinj, hadj, -, -⟩, hF⟩ := mem_avoiding.1 hφ
  refine ⟨⟨⟨φ, fun hxy ↦ hadj _ (mem_univ _) _ (mem_univ _) hxy⟩,
    fun x y h ↦ hinj (mem_coe.2 (mem_univ x)) (mem_coe.2 (mem_univ y)) h⟩, ?_⟩
  intro F hF' hle
  refine hF F hF' ?_
  intro a b hab
  obtain ⟨-, x, y, hxy, rfl, rfl⟩ := (map_adj' _ _ _ _).1 (hle hab)
  exact ⟨x, mem_univ _, y, mem_univ _, hxy, rfl, rfl⟩

end SimpleGraph
