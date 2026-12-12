/-
Copyright (c) 2026 Gabriel Dahia. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Gabriel Dahia
-/
module

public import BddDegreeSizeRamseyViaContainers.Basic
public import Mathlib.Combinatorics.SimpleGraph.Coloring.EdgeLabeling
public import Mathlib.Combinatorics.SimpleGraph.Copy
public import BddDegreeSizeRamseyViaContainers.SimpleGraph.SizeRamsey
import BddDegreeSizeRamseyViaContainers.Analysis.Log
import BddDegreeSizeRamseyViaContainers.Container.BoundedDegree
import BddDegreeSizeRamseyViaContainers.Probability.Binomial
import BddDegreeSizeRamseyViaContainers.SimpleGraph.Decomposition
import BddDegreeSizeRamseyViaContainers.SimpleGraph.Ramsey
import BddDegreeSizeRamseyViaContainers.SimpleGraph.TwoDensity
import ExistenceOfSteinerSystems.CompleteGraph
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Data.Set.Card.Arithmetic
import Mathlib.Tactic.Lemma
import Mathlib.Tactic.TypeStar

/-!
# Size-Ramsey numbers of graphs of bounded degree

The `t`-color size-Ramsey number of a graph `H` is the least number of edges of a graph `G` such
that every coloring of the edges of `G` with `t` colors has a color class that contains a copy of
`H`. A coloring of the edges of `G` with `t` colors is a `SimpleGraph.EdgeLabeling G (Fin t)`, and
its color classes are the graphs `χ.labelGraph i`.

The proof keeps each clique of a decomposition of a complete graph into cliques of size `k Δ t`
independently with probability `p`, and shows with the union bound over the containers that some
outcome has few edges and a color class containing a copy of `H` in each coloring.

The constant `C` of the statement, the constant `C₁` of the proof and its parameters are defined in
`BddDegreeSizeRamseyViaContainers.Basic`.

## Main statements

* `BddDegreeSizeRamseyViaContainers.multicolour_sizeRamsey_bdd_deg_le`: Theorem 1.1 of the paper.
  For `Δ ≥ 3` and `t ≥ 2`, the `t`-color size-Ramsey number of a graph on `n` vertices with
  maximum degree at most `Δ` is at most
  `C Δ t * n ^ (2 - 2 * (Δ - 1) / (Δ ^ 2 + Δ - 4)) * log n ^ 3`, stated as the existence of a graph
  with at most this many edges that arrows `H` in `t` colors.
* `BddDegreeSizeRamseyViaContainers.multicolour_sizeRamseyNumber_bdd_deg_le`: the same bound for the
  size-Ramsey number `SimpleGraph.sizeRamseyNumber H t`.
-/

public section

open Finset Real
open scoped SimpleGraph

namespace BddDegreeSizeRamseyViaContainers

open SizeRamsey

section Constants

variable {n N Δ t : ℕ}

private lemma two_le_k : 2 ≤ k Δ t := by
  simp [k, ramseyBound, Nat.one_le_iff_ne_zero]

private lemma one_le_θ (hΔ : 3 ≤ Δ) : 1 ≤ θ Δ := by
  have : (3 : ℝ) ≤ Δ := by exact_mod_cast hΔ
  rw [θ, le_div_iff₀ (by linarith)]
  nlinarith

private lemma α_pos (ht : 1 ≤ t) : 0 < α Δ t := by
  have : (1 : ℝ) ≤ t := by exact_mod_cast ht
  have : (2 : ℝ) ≤ k Δ t := by exact_mod_cast two_le_k
  rw [α]
  positivity

private lemma t_mul_α (ht : 1 ≤ t) : t * α Δ t = 1 / (64 * k Δ t ^ 2) := by
  have : (1 : ℝ) ≤ t := by exact_mod_cast ht
  rw [α]
  field_simp

private lemma C'_pos : 0 < C' Δ t := by
  have : (2 : ℝ) ≤ k Δ t := by exact_mod_cast two_le_k
  have := Containers.one_le_C Δ (α Δ t)
  rw [C']
  positivity

/-- The numbers of vertices for which the random clique graph works. -/
private lemma le_of_k_mul_K_mul_le (hn : 1 ≤ n) (hN : k Δ t * K Δ t * n ≤ N) :
    2 * t + 3 ≤ N ∧ 2 * k Δ t * t * n ≤ N ∧ Containers.C Δ (α Δ t) * n ≤ N ∧
      ((6 * θ Δ) ^ 3 * C' Δ t) ^ (2 * θ Δ) ≤ N := by
  have hKn : K Δ t * n ≤ N := by
    grw [← hN, ← (by grind [two_le_k] : 1 ≤ k Δ t)]
    simp
  have hKN : K Δ t ≤ N := by
    grw [← hKn, ← hn]
    simp
  refine ⟨by grind [K], ?_, ?_, ?_⟩
  · grw [← hN, mul_assoc 2, mul_comm 2, mul_assoc (k Δ t)]
    gcongr
    grind [K]
  · grw [Nat.le_ceil (Containers.C Δ (α Δ t))]
    exact_mod_cast (Nat.mul_le_mul_right n (by grind [K])).trans hKn
  · grw [Nat.le_ceil (((6 * θ Δ) ^ 3 * C' Δ t) ^ (2 * θ Δ))]
    exact_mod_cast (by grind [K] : ⌈((6 * θ Δ) ^ 3 * C' Δ t) ^ (2 * θ Δ)⌉₊ ≤ K Δ t).trans hKN

private lemma k_mul_K_mul_le : k Δ t * K Δ t * n ≤ k Δ t * (k Δ t - 1) * K Δ t * n + 1 := by
  grw [← (by grind [two_le_k] : 1 ≤ k Δ t - 1)]
  simp

end Constants

section CliqueDecomposition

/-- The union of the complete graphs on the members of `s`. -/
private def cliqueUnion {N : ℕ} (s : Finset (Finset (Fin N))) : SimpleGraph (Fin N) where
  Adj x y := x ≠ y ∧ ∃ Q ∈ s, x ∈ Q ∧ y ∈ Q
  symm := ⟨fun _ _ ⟨h, Q, hQ, hx, hy⟩ ↦ ⟨h.symm, Q, hQ, hy, hx⟩⟩
  loopless := ⟨fun _ ⟨h, _⟩ ↦ h rfl⟩

variable {N κ : ℕ} {𝒞 : Finset (Finset (Fin N))}

private lemma card_eq_of_isCliqueDecomposition
    (h𝒞 : (⊤ : SimpleGraph (Fin N)).IsCliqueDecomposition κ 𝒞) {Q : Finset (Fin N)} (hQ : Q ∈ 𝒞) :
    #Q = κ := by
  obtain ⟨h, -⟩ := h𝒞
  exact (h Q hQ).card_eq

/-- Each pair of distinct vertices lies in at most one member of a clique decomposition of the
complete graph, so at most `#E` members contain one of the pairs of `E`. -/
private lemma card_filter_exists_mem_sym2_le
    (h𝒞 : (⊤ : SimpleGraph (Fin N)).IsCliqueDecomposition κ 𝒞) {E : Finset (Sym2 (Fin N))}
    (hE : ∀ e ∈ E, ¬e.IsDiag) : #{Q ∈ 𝒞 | ∃ e ∈ E, e ∈ Q.sym2} ≤ #E := by
  grw [card_le_card (t := E.biUnion fun e ↦ {Q ∈ 𝒞 | e ∈ Q.sym2}) ?_, card_biUnion_le,
    sum_le_card_nsmul _ _ 1, smul_eq_mul, mul_one]
  · intro e he
    induction e using Sym2.ind with | _ x y => ?_
    simp only [card_le_one, mem_filter, mk_mem_sym2_iff]
    rintro Q₁ ⟨hQ₁, hx₁, hy₁⟩ Q₂ ⟨hQ₂, hx₂, hy₂⟩
    exact h𝒞.eq_of_mem_of_mem hQ₁ hQ₂ (by simpa using hE _ he) hx₁ hy₁ hx₂ hy₂
  · intro Q
    simp
    grind

private lemma sum_card_offDiag_le {s : Finset (Finset (Fin N))} (hs : ∀ Q ∈ s, #Q = κ) :
    ∑ Q ∈ s, #Q.offDiag ≤ #s * κ ^ 2 := by
  grw [sum_le_card_nsmul _ _ (κ ^ 2), smul_eq_mul]
  intro Q hQ
  grind [offDiag_card]

/-- The members of a clique decomposition of the complete graph on `Fin N` cover its `N * N - N`
ordered pairs of distinct vertices. -/
private lemma mul_le_card_mul_add
    (h𝒞 : (⊤ : SimpleGraph (Fin N)).IsCliqueDecomposition κ 𝒞) : N * N ≤ #𝒞 * κ ^ 2 + N := by
  classical
  grw [← sum_card_offDiag_le fun Q hQ ↦ card_eq_of_isCliqueDecomposition h𝒞 hQ,
    ← card_biUnion_le, ← card_le_card (s := (univ : Finset (Fin N)).offDiag)]
  · simp [offDiag_card, Nat.sub_add_cancel (Nat.le_mul_self N)]
  rintro ⟨x, y⟩ h
  obtain ⟨-, hcover⟩ := h𝒞
  obtain ⟨Q, ⟨hQ, hx, hy⟩, -⟩ := hcover (by simpa using h : (⊤ : SimpleGraph (Fin N)).Adj x y)
  simp only [mem_biUnion, mem_offDiag]
  exact ⟨Q, hQ, hx, hy, by simpa using h⟩

/-- A clique decomposition of the complete graph on `Fin N` into cliques of size at least two has
at most `N ^ 2` members. -/
private lemma card_le_sq (h𝒞 : (⊤ : SimpleGraph (Fin N)).IsCliqueDecomposition κ 𝒞)
    (hκ : 2 ≤ κ) : #𝒞 ≤ N ^ 2 := by
  classical
  rw [← filter_true_of_mem (s := 𝒞)
    (p := fun Q ↦ ∃ e ∈ (univ : Finset (Fin N)).offDiag.image Sym2.mk.uncurry, e ∈ Q.sym2)]
  · grw [card_filter_exists_mem_sym2_le h𝒞 (by simp), card_image_le]
    simp [offDiag_card, sq]
  intro Q hQ
  obtain ⟨x, hx, y, hy, hxy⟩ :=
    one_lt_card.1 (by grind [card_eq_of_isCliqueDecomposition h𝒞 hQ] : 1 < #Q)
  exact ⟨s(x, y), mem_image.2 ⟨(x, y), by simpa using hxy, rfl⟩, by simp [hx, hy]⟩

/-- All but at most `#Wᶜ ^ 2` members of a clique decomposition of the complete graph into cliques
of size `κ > r` meet `W` in at least `r` vertices, as the others contain two vertices outside
`W`. -/
private lemma card_le_card_filter_le_card_inter_add
    (h𝒞 : (⊤ : SimpleGraph (Fin N)).IsCliqueDecomposition κ 𝒞) {r : ℕ} (hr : r < κ)
    (W : Finset (Fin N)) : #𝒞 ≤ #{Q ∈ 𝒞 | r ≤ #(Q ∩ W)} + #Wᶜ ^ 2 := by
  rw [← card_filter_add_card_filter_not (s := 𝒞) (fun Q ↦ r ≤ #(Q ∩ W))]
  gcongr
  grw [card_le_card (t := {Q ∈ 𝒞 | ∃ e ∈ Wᶜ.offDiag.image Sym2.mk.uncurry, e ∈ Q.sym2}) ?_,
    card_filter_exists_mem_sym2_le h𝒞 (by simp), card_image_le, offDiag_card, sq]
  · grind
  intro Q hQ
  rw [mem_filter] at hQ ⊢
  obtain ⟨hQ, hQW⟩ := hQ
  obtain ⟨x, hx, y, hy, hxy⟩ := one_lt_card.1
    (by grind [card_eq_of_isCliqueDecomposition h𝒞 hQ, card_sdiff_add_card_inter] : 1 < #(Q \ W))
  rw [mem_sdiff] at hx hy
  obtain ⟨hxQ, hxW⟩ := hx
  obtain ⟨hyQ, hyW⟩ := hy
  exact ⟨hQ, s(x, y), mem_image.2 ⟨(x, y), by simp [hxW, hyW, hxy], rfl⟩, by simp [hxQ, hyQ]⟩

/-- At most `e(R)` members of a clique decomposition of the complete graph contain an edge
of `R`. -/
private lemma card_filter_exists_adj_le
    (h𝒞 : (⊤ : SimpleGraph (Fin N)).IsCliqueDecomposition κ 𝒞) (R : SimpleGraph (Fin N))
    [DecidableRel R.Adj] : #{Q ∈ 𝒞 | ∃ x ∈ Q, ∃ y ∈ Q, R.Adj x y} ≤ R.edgeSet.ncard := by
  classical
  grw [card_le_card (t := {Q ∈ 𝒞 | ∃ e ∈ R.edgeFinset, e ∈ Q.sym2}) ?_,
    card_filter_exists_mem_sym2_le h𝒞 fun e he ↦ R.not_isDiag_of_mem_edgeSet (by simpa using he)]
  · simp [← Set.ncard_coe_finset]
  intro Q hQ
  simp only [mem_filter] at hQ ⊢
  obtain ⟨hQ, x, hx, y, hy, hxy⟩ := hQ
  exact ⟨hQ, s(x, y), by simpa using hxy, by simp [hx, hy]⟩

/-- The union of `s` cliques of size `κ` has at most `#s * κ ^ 2` edges. -/
private lemma ncard_edgeSet_cliqueUnion_le {s : Finset (Finset (Fin N))} (hs : ∀ Q ∈ s, #Q = κ) :
    (cliqueUnion s).edgeSet.ncard ≤ #s * κ ^ 2 := by
  classical
  grw [← sum_card_offDiag_le hs, ← card_biUnion_le, ← card_image_le (f := Sym2.mk.uncurry),
    ← Set.ncard_coe_finset]
  refine Set.ncard_le_ncard ?_ (Finset.finite_toSet _)
  intro e he
  induction e using Sym2.ind with | _ x y => ?_
  obtain ⟨hxy, Q, hQ, hx, hy⟩ := he
  simp only [coe_image, coe_biUnion]
  refine ⟨(x, y), ?_, rfl⟩
  simp
  grind

/-- If `2 * κ * t * n ≤ N`, then at least `N ^ 2 / (4 * κ ^ 2)` cliques of a decomposition of the
complete graph on `Fin N` into cliques of size `κ > r` meet a set `W` of at least `N - t * n`
vertices in at least `r` vertices. -/
private lemma le_card_filter_le_card_inter {t n : ℕ}
    (h𝒞 : (⊤ : SimpleGraph (Fin N)).IsCliqueDecomposition κ 𝒞) {r : ℕ} (hr : r < κ)
    {W : Finset (Fin N)} (hW : N ≤ #W + t * n) (hN : 2 * κ * t * n ≤ N) (hN₂ : 2 ≤ N) :
    (N : ℝ) ^ 2 / (4 * κ ^ 2) ≤ #{Q ∈ 𝒞 | r ≤ #(Q ∩ W)} := by
  have hWc : 2 * κ * #Wᶜ ≤ N := by
    nlinarith [Nat.mul_le_mul_left (2 * κ)
      (by grind [card_add_card_compl, Fintype.card_fin] : #Wᶜ ≤ t * n)]
  have h : N ^ 2 ≤ #{Q ∈ 𝒞 | r ≤ #(Q ∩ W)} * (4 * κ ^ 2) := by
    nlinarith [mul_le_card_mul_add h𝒞, Nat.mul_le_mul_left (4 * κ ^ 2)
      (card_le_card_filter_le_card_inter_add h𝒞 hr W), Nat.mul_le_mul hWc hWc,
      Nat.mul_le_mul_left N hN₂]
  exact div_le_of_le_mul₀ (by positivity) (by positivity) (by exact_mod_cast h)

end CliqueDecomposition

section Deterministic

variable {N n Δ t : ℕ}

/-- The intersection of `t` sets, each missing at most `n` of the vertices of `Fin N`, misses at
most `t * n` of them. -/
private lemma le_card_filter_forall_mem_add (U : Fin t → Finset (Fin N))
    (hU : ∀ i, N ≤ #(U i) + n) : N ≤ #{x | ∀ i, x ∈ U i} + t * n := by
  classical
  have : #({x | ∀ i, x ∈ U i} : Finset (Fin N))ᶜ ≤ t * n := by
    grw [card_le_card (t := univ.biUnion fun i ↦ (U i)ᶜ), card_biUnion_le,
      sum_le_card_nsmul _ _ n]
    · simp
    · intro i _
      grind [card_compl, Fintype.card_fin]
    · intro x
      simp
  grind [card_add_card_compl, Fintype.card_fin]

/-- **A color class without a copy of `H`.** Let every graph on `Fin N` without a copy of the part
of `H` outside its small regular components lie in a container of `𝒳`, and let `X' X` be a
subgraph of each container `X` without `(Δ + 1)`-cliques. If `G` has no copy of `H`, then there
are a set `U` of at least `N - n` vertices and a graph `X ∈ insert ⊥ 𝒳` such that `G` restricted
to `U`, minus the edges of `X \ X' X`, has no `(Δ + 2)`-clique. -/
private lemma exists_cliqueFree_restrict_sdiff_of_free (H : SimpleGraph (Fin n))
    [DecidableRel H.Adj] [DecidableEq (SimpleGraph (Fin N))] {𝒳 : Finset (SimpleGraph (Fin N))}
    (X' : SimpleGraph (Fin N) → SimpleGraph (Fin N))
    (h𝒳 : ∀ G : SimpleGraph (Fin N),
      (H.induce ((H.smallRegularPart Δ (Δ + 1))ᶜ : Set (Fin n))).Free G → ∃ X ∈ 𝒳, G ≤ X)
    (hX' : ∀ X ∈ 𝒳, (X' X).CliqueFree (Δ + 1)) {G : SimpleGraph (Fin N)} (hG : H.Free G) :
    ∃ U : Finset (Fin N), N ≤ #U + n ∧ ∃ X ∈ insert ⊥ 𝒳,
      ((G \ (X \ X' X)).restrict U).CliqueFree (Δ + 2) := by
  classical
  obtain h | ⟨U, hU, hUc⟩ :=
    SimpleGraph.free_induce_compl_or_exists_cliqueFree_restrict Δ (Δ + 1) (by grind) hG
  · obtain ⟨X, hX, hGX⟩ := h𝒳 _ h
    refine ⟨univ, by simp, X, mem_insert_of_mem hX, ((hX' X hX).mono (by grind)).anti ?_⟩
    intro x y h
    simp only [SimpleGraph.restrict_adj, SimpleGraph.sdiff_adj, not_and, not_not] at h
    obtain ⟨⟨hxy, hX'xy⟩, -⟩ := h
    exact hX'xy (hGX hxy)
  · refine ⟨U, by simpa using hU, ⊥, mem_insert_self _ _, hUc.anti ?_⟩
    intro x y h
    simp only [SimpleGraph.restrict_adj, SimpleGraph.sdiff_adj] at h ⊢
    obtain ⟨⟨hxy, -⟩, hxU⟩ := h
    exact ⟨hxy, hxU⟩

/-- **The deterministic step.** Under the assumptions of
`exists_cliqueFree_restrict_sdiff_of_free`, if no color class of a coloring of `G` with `t ≥ 1`
colors contains a copy of `H`, then there are a set `W` of at least `N - t * n` vertices and
graphs `Xs i ∈ insert ⊥ 𝒳` such that `G` restricted to `W`, minus the edges of the graphs
`Xs i \ X' (Xs i)`, has no clique on `ramseyBound t (Δ + 2)` vertices. -/
private lemma exists_cliqueFree_restrict_sdiff (ht : 1 ≤ t) (H : SimpleGraph (Fin n))
    [DecidableRel H.Adj] [DecidableEq (SimpleGraph (Fin N))] {𝒳 : Finset (SimpleGraph (Fin N))}
    (X' : SimpleGraph (Fin N) → SimpleGraph (Fin N))
    (h𝒳 : ∀ G : SimpleGraph (Fin N),
      (H.induce ((H.smallRegularPart Δ (Δ + 1))ᶜ : Set (Fin n))).Free G → ∃ X ∈ 𝒳, G ≤ X)
    (hX' : ∀ X ∈ 𝒳, (X' X).CliqueFree (Δ + 1)) {G : SimpleGraph (Fin N)}
    (χ : G.EdgeLabeling (Fin t)) (hχ : ∀ i, H.Free (χ.labelGraph i)) :
    ∃ W : Finset (Fin N), N ≤ #W + t * n ∧ ∃ Xs ∈ Fintype.piFinset fun _ : Fin t ↦ insert ⊥ 𝒳,
      (G.restrict W \ ⨆ i, Xs i \ X' (Xs i)).CliqueFree (ramseyBound t (Δ + 2)) := by
  classical
  choose U hU Xs hXs hUX using fun i ↦ exists_cliqueFree_restrict_sdiff_of_free H X' h𝒳 hX' (hχ i)
  refine ⟨({x | ∀ i, x ∈ U i} : Finset (Fin N)), le_card_filter_forall_mem_add U hU, Xs,
    Fintype.mem_piFinset.2 hXs,
    (SimpleGraph.cliqueFree_iSup_of_cliqueFree ht (by simp) (by grind) hUX).anti ?_⟩
  intro x y h
  simp only [SimpleGraph.sdiff_adj, SimpleGraph.restrict_adj, SimpleGraph.iSup_adj, coe_filter,
    mem_univ, true_and, not_exists] at h ⊢
  obtain ⟨⟨hxy, hx, hy⟩, hR⟩ := h
  rw [← χ.iSup_labelGraph, SimpleGraph.iSup_adj] at hxy
  obtain ⟨i, hi⟩ := hxy
  exact ⟨i, ⟨hi, hR i⟩, hx i, hy i⟩

/-- If the union of the cliques of `s` restricted to `W`, minus the edges of `R`, has no `r`-clique,
then every clique of `s` with at least `r` vertices in `W` contains an edge of `R`. -/
private lemma card_inter_filter_le_card_inter_filter {𝒞 s : Finset (Finset (Fin N))}
    {W : Finset (Fin N)} {R : SimpleGraph (Fin N)} [DecidableRel R.Adj] {r : ℕ}
    (h : ((cliqueUnion s).restrict W \ R).CliqueFree r) :
    #(s ∩ {Q ∈ 𝒞 | r ≤ #(Q ∩ W)}) ≤ #(s ∩ {Q ∈ 𝒞 | ∃ x ∈ Q, ∃ y ∈ Q, R.Adj x y}) := by
  apply card_le_card
  intro Q hQ
  simp only [mem_inter, mem_filter] at hQ ⊢
  obtain ⟨hQs, hQ𝒞, hr⟩ := hQ
  refine ⟨hQs, hQ𝒞, ?_⟩
  by_contra! hR
  obtain ⟨S, hSQ, hS⟩ := exists_subset_card_eq hr
  refine h S ⟨?_, hS⟩
  intro x hx y hy hxy
  obtain ⟨hxQ, hxW⟩ := mem_inter.1 (hSQ hx)
  obtain ⟨hyQ, hyW⟩ := mem_inter.1 (hSQ hy)
  simp only [SimpleGraph.sdiff_adj, SimpleGraph.restrict_adj, mem_coe]
  exact ⟨⟨⟨hxy, Q, hQs, hxQ, hyQ⟩, hxW, hyW⟩, hR x hxQ y hyQ⟩

/-- The graphs `Xs i \ X' (Xs i)` have at most `t * a` edges in total if each of them has at most
`a` edges. -/
private lemma ncard_edgeSet_iSup_sdiff_le [DecidableEq (SimpleGraph (Fin N))]
    {𝒳 : Finset (SimpleGraph (Fin N))} {X' : SimpleGraph (Fin N) → SimpleGraph (Fin N)} {a : ℝ}
    (ha : 0 ≤ a) (hX' : ∀ X ∈ 𝒳, (X.edgeSet \ (X' X).edgeSet).ncard ≤ a)
    {Xs : Fin t → SimpleGraph (Fin N)} (hXs : Xs ∈ Fintype.piFinset fun _ ↦ insert ⊥ 𝒳) :
    (⨆ i, Xs i \ X' (Xs i)).edgeSet.ncard ≤ t * a := by
  rw [SimpleGraph.edgeSet_iSup]
  grw [Set.ncard_iUnion_le_of_fintype]
  push_cast
  grw [sum_le_card_nsmul univ _ a ?_]
  · simp
  intro i _
  rw [SimpleGraph.edgeSet_sdiff]
  rcases mem_insert.1 (Fintype.mem_piFinset.1 hXs i) with h | h
  · simp [h, ha]
  · exact hX' _ h

end Deterministic

section Probability

variable {β ι : Type*} {𝒞 : Finset β} {p : ℝ}

/-- The probability of `P` is at most the sum of those of `Q` and `R` if `P` implies `Q ∨ R`. -/
private lemma sum_filter_le_sum_filter_add_sum_filter {f : β → ℝ} {s : Finset β}
    (hf : ∀ x ∈ s, 0 ≤ f x) {P Q R : β → Prop} [DecidablePred P] [DecidablePred Q]
    [DecidablePred R] (h : ∀ x ∈ s, P x → Q x ∨ R x) :
    ∑ x ∈ s with P x, f x ≤ ∑ x ∈ s with Q x, f x + ∑ x ∈ s with R x, f x := by
  rw [sum_filter, sum_filter, sum_filter, ← sum_add_distrib]
  apply sum_le_sum
  intro x hx
  grind [hf x hx, h x hx]

private lemma pow_mul_pow_nonneg (hp₀ : 0 ≤ p) (hp₁ : p ≤ 1) (s : Finset β) :
    0 ≤ p ^ #s * (1 - p) ^ (#𝒞 - #s) :=
  mul_nonneg (pow_nonneg hp₀ _) (pow_nonneg (sub_nonneg.2 hp₁) _)

/-- **Union bound.** If the event `P` has probability at most `a`, and each of the events `E i`
for `i ∈ A` has probability at most `b`, where `a + #A * b < 1`, then some value of the `p`-random
subset of `𝒞` lies in none of them. -/
private lemma exists_subset_forall_not_of_sum_le (hp₀ : 0 ≤ p) (hp₁ : p ≤ 1)
    (P : Finset β → Prop) [DecidablePred P] (A : Finset ι) (E : ι → Finset β → Prop)
    [∀ i, DecidablePred (E i)] {a b : ℝ}
    (hP : ∑ s ∈ 𝒞.powerset with P s, p ^ #s * (1 - p) ^ (#𝒞 - #s) ≤ a)
    (hE : ∀ i ∈ A, ∑ s ∈ 𝒞.powerset with E i s, p ^ #s * (1 - p) ^ (#𝒞 - #s) ≤ b)
    (h : a + #A * b < 1) :
    ∃ s ⊆ 𝒞, ¬P s ∧ ∀ i ∈ A, ¬E i s := by
  by_contra! h'
  suffices ∑ s ∈ 𝒞.powerset with ¬P s, p ^ #s * (1 - p) ^ (#𝒞 - #s) ≤
      ∑ i ∈ A, ∑ s ∈ 𝒞.powerset with E i s, p ^ #s * (1 - p) ^ (#𝒞 - #s) by
    grw [sum_le_card_nsmul A _ b hE, nsmul_eq_mul] at this
    linarith [sum_filter_add_sum_filter_not 𝒞.powerset P fun s ↦ p ^ #s * (1 - p) ^ (#𝒞 - #s),
      sum_powerset_pow_mul_pow 𝒞 p]
  simp_rw [sum_filter]
  rw [sum_comm]
  apply sum_le_sum
  intro s hs
  have := pow_mul_pow_nonneg hp₀ hp₁ (𝒞 := 𝒞) s
  by_cases hP : P s
  · simp only [hP, not_true_eq_false, ite_false]
    apply sum_nonneg
    grind
  obtain ⟨i, hi, hE⟩ := h' s (mem_powerset.1 hs) hP
  simp only [hP, not_false_eq_true, ite_true]
  grw [← single_le_sum (f := fun j ↦ if E j s then _ else 0) (by grind) hi]
  simp [hE]

/-- If `I ⊆ 𝒞` has at least `M` members and `T ⊆ 𝒞` at most `M / 16`, then the `p`-random subset
`s` of `𝒞` has `#(s ∩ I) ≤ #(s ∩ T)` with probability at most `2 * exp (-(p * M) / 8)`. -/
private lemma sum_powerset_filter_card_inter_le_le [DecidableEq β] (hp₀ : 0 ≤ p) (hp₁ : p ≤ 1)
    {I T : Finset β} (hI : I ⊆ 𝒞) (hT : T ⊆ 𝒞) {M : ℝ} (hM : M ≤ #I) (hTM : 16 * #T ≤ M) :
    ∑ s ∈ 𝒞.powerset with #(s ∩ I) ≤ #(s ∩ T), p ^ #s * (1 - p) ^ (#𝒞 - #s) ≤
      2 * exp (-(p * M) / 8) := by
  grw [sum_filter_le_sum_filter_add_sum_filter (fun s _ ↦ pow_mul_pow_nonneg hp₀ hp₁ s)
    (Q := fun s ↦ #(s ∩ I) ≤ p * M / 4) (R := fun s ↦ p * M / 4 ≤ #(s ∩ T))
    (fun s _ hs ↦ (le_or_gt _ _).imp_right fun h ↦ h.le.trans (mod_cast hs)),
    sum_powerset_filter_inter hI (fun s ↦ #s ≤ p * M / 4),
    sum_powerset_filter_inter hT (fun s ↦ p * M / 4 ≤ #s),
    sum_powerset_filter_card_le_le I hp₀ hp₁, sum_powerset_filter_le_card_le T hp₀ hp₁,
    rpow_def_of_pos two_pos, ← exp_add]
  rw [two_mul (exp _)]
  gcongr <;> nlinarith [log_two_lt_d9, mul_le_mul_of_nonneg_left hM hp₀,
    mul_le_mul_of_nonneg_left hTM hp₀, mul_nonneg hp₀ (by linarith [(#T).cast_nonneg (α := ℝ)])]

end Probability

section Analysis

variable {x θ c : ℝ}

private lemma le_rpow_mul_log_pow (hθ : 1 ≤ θ) (hx : 3 ≤ x) : x ≤ x ^ (2 - 1 / θ) * log x ^ 3 := by
  have h₁ : 1 ≤ log x := by
    rw [le_log_iff_exp_le (by linarith)]
    linarith [exp_one_lt_d9]
  have h₂ : x ≤ x ^ (2 - 1 / θ) := self_le_rpow_of_one_le (by linarith)
    (by linarith [(div_le_one (by linarith : (0 : ℝ) < θ)).2 hθ])
  nlinarith [one_le_pow₀ (n := 3) h₁]

private lemma mul_rpow_mul_log_pow_le (hθ : 0 < θ) (hc : 0 < c)
    (hx : ((6 * θ) ^ 3 * c) ^ (2 * θ) ≤ x) (hx₀ : 0 < x) :
    c * x ^ (2 - 1 / θ) * log x ^ 3 ≤ x ^ 2 := by
  have := log_pow_three_le_mul_rpow (γ := 1 / θ) (ε := 1 / c) (by positivity) (by positivity)
    (by convert hx using 2 <;> field_simp)
  calc _ ≤ c * x ^ (2 - 1 / θ) * (1 / c * x ^ (1 / θ)) := by gcongr
    _ = x ^ (2 - 1 / θ + 1 / θ) := by
        rw [rpow_add hx₀]
        field_simp
    _ = x ^ 2 := by rw [sub_add_cancel, rpow_two]

/-- The probability of the union of the bad events for the containers, `2 ^ N` choices of the set
`W` and `t` containers among the `exp (C * Φ) + 1` choices, is at most `exp (-Φ)`. -/
private lemma two_pow_mul_pow_mul_exp_le {N t : ℕ} {C Φ M p : ℝ} (hC : 0 ≤ C) (hNΦ : N ≤ Φ)
    (htN : t + 1 ≤ N) (hpM : p * M = 16 * (t * C + 2) * Φ) :
    2 ^ N * (exp (C * Φ) + 1) ^ t * (2 * exp (-(p * M) / 8)) ≤ exp (-Φ) := by
  have he : 2 ≤ exp 1 := by linarith [add_one_le_exp (1 : ℝ)]
  have hN : (t : ℝ) + 1 ≤ N := by exact_mod_cast htN
  have hCΦ : 0 ≤ C * Φ := mul_nonneg hC (by linarith [t.cast_nonneg (α := ℝ)])
  calc _ ≤ exp 1 ^ N * exp (1 + C * Φ) ^ t * (exp 1 * exp (-(p * M) / 8)) := by
        gcongr
        rw [exp_add]
        nlinarith [one_le_exp hCΦ]
    _ = exp (N + t * (1 + C * Φ) + 1 - p * M / 8) := by
        rw [exp_one_pow, ← exp_natCast_mul, ← exp_add, ← exp_add, ← exp_add]
        ring_nf
    _ ≤ exp (-Φ) := by
        rw [hpM]
        gcongr
        nlinarith [mul_nonneg (t.cast_nonneg (α := ℝ)) hCΦ]

/-- The final estimate of the union bound: the probabilities of the bad events add up to less than
one. -/
private lemma exp_add_mul_lt_one {N t : ℕ} {C Φ m M p : ℝ} (hC : 1 ≤ C) (hNΦ : N ≤ Φ)
    (htN : t + 1 ≤ N) (hpM : p * M = 16 * (t * C + 2) * Φ) (hMm : M ≤ m) (hp : 0 ≤ p) :
    exp (2 * p * m - 3 * p * m) + 2 ^ N * (exp (C * Φ) + 1) ^ t * (2 * exp (-(p * M) / 8)) < 1 := by
  have hΦ : 1 ≤ Φ := by linarith [(by exact_mod_cast htN : (t : ℝ) + 1 ≤ N), t.cast_nonneg (α := ℝ)]
  have hpm : 2 * p * m - 3 * p * m ≤ -Φ := by
    nlinarith [mul_le_mul_of_nonneg_left hMm hp, mul_nonneg (mul_nonneg t.cast_nonneg
      (zero_le_one.trans hC)) (zero_le_one.trans hΦ)]
  grw [two_pow_mul_pow_mul_exp_le (by linarith) hNΦ htN hpM, hpm, (by linarith : -Φ ≤ -1),
    exp_neg]
  linarith [(inv_lt_inv₀ (exp_pos 1) two_pos).2 (by linarith [exp_one_gt_d9] : (2 : ℝ) < exp 1)]

/-- `N ^ γ * log N ^ 3 ≤ A ^ 2 * (2 * log A + 1) ^ 3 * (n ^ γ * log n ^ 3)` for
`1 ≤ N ≤ A * n`, `n ≥ 2` and `0 ≤ γ ≤ 2`. -/
private lemma rpow_mul_log_pow_le {N n A γ : ℝ} (hn : 2 ≤ n) (hA : 1 ≤ A) (hN : 1 ≤ N)
    (hNA : N ≤ A * n) (hγ₀ : 0 ≤ γ) (hγ : γ ≤ 2) :
    N ^ γ * log N ^ 3 ≤ A ^ 2 * (2 * log A + 1) ^ 3 * (n ^ γ * log n ^ 3) := by
  have h₁ : N ^ γ ≤ A ^ 2 * n ^ γ := by
    grw [hNA, mul_rpow (by linarith) (by linarith), ← rpow_natCast,
      rpow_le_rpow_of_exponent_le hA (by norm_num; linarith : γ ≤ ((2 : ℕ) : ℝ))]
  have h₂ : log N ≤ (2 * log A + 1) * log n := by
    have := log_le_log (by linarith) hNA
    rw [log_mul (by linarith) (by linarith)] at this
    nlinarith [log_nonneg hA, log_two_gt_d9, log_le_log two_pos hn]
  grw [h₁, h₂]
  · exact le_of_eq (by ring)
  · exact log_nonneg hN
  · exact pow_nonneg (log_nonneg hN) 3

end Analysis

namespace SizeRamsey

variable {N Δ t : ℕ}

/-- The probability `C' Δ t * N ^ (2 - 1 / θ Δ) * log N ^ 3 / N ^ 2` of keeping each clique of the
decomposition in the random clique graph on `Fin N`. -/
private noncomputable def p (Δ t N : ℕ) : ℝ := C' Δ t * N ^ (2 - 1 / θ Δ) * log N ^ 3 / N ^ 2

private lemma p_nonneg : 0 ≤ p Δ t N := by
  have := C'_pos (Δ := Δ) (t := t)
  rw [p]
  positivity

private lemma p_le_one (hΔ : 3 ≤ Δ) (hN : ((6 * θ Δ) ^ 3 * C' Δ t) ^ (2 * θ Δ) ≤ N)
    (hN₀ : 0 < N) : p Δ t N ≤ 1 := by
  rw [p, div_le_one (by positivity)]
  exact mul_rpow_mul_log_pow_le (by linarith [one_le_θ hΔ]) C'_pos hN (by positivity)

private lemma p_mul_sq (hN : N ≠ 0) :
    p Δ t N * N ^ 2 = C' Δ t * N ^ (2 - 1 / θ Δ) * log N ^ 3 :=
  div_mul_cancel₀ _ (by positivity)

private lemma p_mul_div (hN : N ≠ 0) :
    p Δ t N * (N ^ 2 / (4 * k Δ t ^ 2)) =
      16 * (t * Containers.C Δ (α Δ t) + 2) * (N ^ (2 - 1 / θ Δ) * log N ^ 3) := by
  have : (k Δ t : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (by grind [two_le_k])
  rw [← mul_div_assoc, p_mul_sq hN, C']
  field_simp
  ring

end SizeRamsey

section RandomCliqueGraph

variable {N n Δ t : ℕ} {𝒞 : Finset (Finset (Fin N))}

/-- **Containers.** The graphs on `Fin N` without a copy of the part of `H` outside its small
regular components lie in at most `exp (Containers.C Δ (α Δ t) * N ^ (2 - 1 / θ Δ) * log N ^ 3)`
containers, each within `α Δ t * N ^ 2` edges of a graph without `(Δ + 1)`-cliques. -/
private lemma exists_containers (hΔ : 3 ≤ Δ) (ht : 1 ≤ t) (H : SimpleGraph (Fin n))
    [DecidableRel H.Adj] (hH : H.maxDegree ≤ Δ) (hN : Containers.C Δ (α Δ t) * n ≤ N) :
    ∃ 𝒳 : Finset (SimpleGraph (Fin N)),
      #𝒳 ≤ exp (Containers.C Δ (α Δ t) * (N ^ (2 - 1 / θ Δ) * log N ^ 3)) ∧
      (∀ G : SimpleGraph (Fin N),
        (H.induce ((H.smallRegularPart Δ (Δ + 1))ᶜ : Set (Fin n))).Free G → ∃ X ∈ 𝒳, G ≤ X) ∧
      ∃ X' : SimpleGraph (Fin N) → SimpleGraph (Fin N), ∀ X ∈ 𝒳, (X' X).CliqueFree (Δ + 1) ∧
        (X.edgeSet \ (X' X).edgeSet).ncard ≤ α Δ t * N ^ 2 := by
  have hdeg (x) : (H.induce ((H.smallRegularPart Δ (Δ + 1))ᶜ : Set (Fin n))).degree x ≤ Δ :=
    ((SimpleGraph.Copy.induce H _).degree_le x).trans ((H.degree_le_maxDegree _).trans hH)
  have hcard : Containers.C Δ (α Δ t) * Fintype.card ((H.smallRegularPart Δ (Δ + 1))ᶜ : Set (Fin n))
      ≤ Fintype.card (Fin N) := by
    grw [Fintype.card_fin, ← hN, Fintype.card_subtype_le, Fintype.card_fin]
    linarith [Containers.one_le_C Δ (α Δ t)]
  obtain ⟨𝒳, h𝒳card, h𝒳, hX⟩ := SimpleGraph.exists_containers_of_degree_le (V := Fin N)
    (by grind) (α_pos ht) (one_le_θ hΔ) hdeg (SimpleGraph.nonempty_hom_top_of_degree_le hdeg).some
    (fun s hs ↦ SimpleGraph.card_filter_mem_edgeSet_induce_compl_le_of_three_le hΔ
      (fun x ↦ (H.degree_le_maxDegree x).trans hH) s hs) hcard
  choose! X' _ hX'free hX'card using hX
  refine ⟨𝒳, by simpa [mul_assoc] using h𝒳card, h𝒳, X', ?_⟩
  intro X hX
  refine ⟨SimpleGraph.cliqueFree_iff_free_top_fin.2 (hX'free X hX), ?_⟩
  grw [hX'card X hX, Fintype.card_fin, (by exact_mod_cast Nat.choose_le_pow N 2 :
    (N.choose 2 : ℝ) ≤ N ^ 2)]
  exact (α_pos ht).le

/-- A union `s` of at most `3 * p * #𝒞` cliques of a decomposition `𝒞` of the complete graph on
`Fin N` into cliques of size `κ ≥ 2` has at most `3 * κ ^ 2 * (p * N ^ 2)` edges. -/
private lemma ncard_edgeSet_cliqueUnion_le_of_card_le {κ : ℕ}
    (h𝒞 : (⊤ : SimpleGraph (Fin N)).IsCliqueDecomposition κ 𝒞) (hκ : 2 ≤ κ)
    {s : Finset (Finset (Fin N))} (hs : s ⊆ 𝒞) {p : ℝ} (hp : 0 ≤ p) (hsp : #s ≤ 3 * p * #𝒞) :
    (cliqueUnion s).edgeSet.ncard ≤ 3 * κ ^ 2 * (p * N ^ 2) := by
  grw [ncard_edgeSet_cliqueUnion_le fun Q hQ ↦ card_eq_of_isCliqueDecomposition h𝒞 (hs hQ)]
  push_cast
  grw [hsp, card_le_sq h𝒞 hκ]
  exact le_of_eq (by push_cast; ring)

/-- Let `W` have at least `N - t * n` vertices, where `2 * κ * t * n ≤ N`, and let `R` have at most
`N ^ 2 / (64 * κ ^ 2)` edges. The `p`-random subset `s` of a decomposition of the complete graph on
`Fin N` into cliques of size `κ > r` has at most as many cliques meeting `W` in at least `r`
vertices as cliques containing an edge of `R` with probability at most
`2 * exp (-(p * (N ^ 2 / (4 * κ ^ 2))) / 8)`. -/
private lemma sum_powerset_filter_card_inter_le_card_inter_le {κ : ℕ}
    (h𝒞 : (⊤ : SimpleGraph (Fin N)).IsCliqueDecomposition κ 𝒞) {r : ℕ} (hr : r < κ)
    {W : Finset (Fin N)} (hW : N ≤ #W + t * n) (hN : 2 * κ * t * n ≤ N) (hN₂ : 2 ≤ N)
    {R : SimpleGraph (Fin N)} [DecidableRel R.Adj]
    (hR : R.edgeSet.ncard ≤ 1 / (64 * κ ^ 2) * (N : ℝ) ^ 2) {p : ℝ} (hp₀ : 0 ≤ p) (hp₁ : p ≤ 1) :
    ∑ s ∈ 𝒞.powerset with #(s ∩ {Q ∈ 𝒞 | r ≤ #(Q ∩ W)}) ≤
        #(s ∩ {Q ∈ 𝒞 | ∃ x ∈ Q, ∃ y ∈ Q, R.Adj x y}), p ^ #s * (1 - p) ^ (#𝒞 - #s) ≤
      2 * exp (-(p * (N ^ 2 / (4 * κ ^ 2))) / 8) := by
  apply sum_powerset_filter_card_inter_le_le hp₀ hp₁ (filter_subset _ _) (filter_subset _ _)
    (le_card_filter_le_card_inter h𝒞 hr hW hN hN₂)
  grw [card_filter_exists_adj_le h𝒞, hR]
  exact le_of_eq (by field_simp; ring)

/-- The upper bound `2 ^ N * (#𝒳 + 1) ^ t` on the number of choices of a set `W` of vertices and
`t` graphs of `insert ⊥ 𝒳`. -/
private lemma card_product_piFinset_le [DecidableEq (SimpleGraph (Fin N))]
    (𝒳 : Finset (SimpleGraph (Fin N))) :
    (#(({W | N ≤ #W + t * n} : Finset (Finset (Fin N))) ×ˢ
      Fintype.piFinset fun _ : Fin t ↦ insert ⊥ 𝒳) : ℝ) ≤ 2 ^ N * (#𝒳 + 1) ^ t := by
  rw [card_product, Fintype.card_piFinset, prod_const, card_univ, Fintype.card_fin]
  push_cast
  grw [card_filter_le, card_insert_le]
  simp

/-- **The random clique graph.** Let `𝒞` be a decomposition of the complete graph on `Fin N` into
cliques of size `k Δ t`, where `N ≥ k Δ t * K Δ t * n`, and let `𝒳` and `X'` be as given by
`exists_containers`. Some subset `s` of `𝒞` has fewer than `3 * p Δ t N * #𝒞` members, and for
every set `W` of at least `N - t * n` vertices and all graphs `Xs i ∈ insert ⊥ 𝒳`, more of the
cliques of `s` meet `W` in at least `ramseyBound t (Δ + 2)` vertices than contain an edge of some
`Xs i \ X' (Xs i)`. -/
private lemma exists_subset_card_lt_forall_card_inter_lt (hΔ : 3 ≤ Δ) (ht : 2 ≤ t)
    (hn : 1 ≤ n) (hN : k Δ t * K Δ t * n ≤ N)
    (h𝒞 : (⊤ : SimpleGraph (Fin N)).IsCliqueDecomposition (k Δ t) 𝒞)
    [DecidableEq (SimpleGraph (Fin N))] [∀ R : SimpleGraph (Fin N), DecidableRel R.Adj]
    {𝒳 : Finset (SimpleGraph (Fin N))}
    (h𝒳 : #𝒳 ≤ exp (Containers.C Δ (α Δ t) * (N ^ (2 - 1 / θ Δ) * log N ^ 3)))
    {X' : SimpleGraph (Fin N) → SimpleGraph (Fin N)}
    (hX' : ∀ X ∈ 𝒳, (X.edgeSet \ (X' X).edgeSet).ncard ≤ α Δ t * N ^ 2) :
    ∃ s ⊆ 𝒞, #s < 3 * p Δ t N * #𝒞 ∧ ∀ W : Finset (Fin N), N ≤ #W + t * n →
      ∀ Xs ∈ Fintype.piFinset fun _ : Fin t ↦ insert ⊥ 𝒳,
        #(s ∩ {Q ∈ 𝒞 | ∃ x ∈ Q, ∃ y ∈ Q, (⨆ i, Xs i \ X' (Xs i)).Adj x y}) <
          #(s ∩ {Q ∈ 𝒞 | ramseyBound t (Δ + 2) ≤ #(Q ∩ W)}) := by
  classical
  obtain ⟨hN₁, hN₂, -, hN₄⟩ := le_of_k_mul_K_mul_le hn hN
  have hr : ramseyBound t (Δ + 2) < k Δ t := by simp [k]
  have hp₁ := p_le_one hΔ hN₄ (by grind)
  refine (exists_subset_forall_not_of_sum_le p_nonneg hp₁
    (fun s ↦ 3 * p Δ t N * #𝒞 ≤ #s)
    (({W | N ≤ #W + t * n} : Finset (Finset (Fin N))) ×ˢ
      Fintype.piFinset fun _ : Fin t ↦ insert ⊥ 𝒳)
    (fun (W, Xs) s ↦ #(s ∩ {Q ∈ 𝒞 | ramseyBound t (Δ + 2) ≤ #(Q ∩ W)}) ≤
      #(s ∩ {Q ∈ 𝒞 | ∃ x ∈ Q, ∃ y ∈ Q, (⨆ j, Xs j \ X' (Xs j)).Adj x y}))
    (sum_powerset_filter_le_card_le 𝒞 p_nonneg hp₁ _)
    (b := 2 * exp (-(p Δ t N * (N ^ 2 / (4 * k Δ t ^ 2))) / 8)) ?_ ?_).imp ?_
  · rintro ⟨W, Xs⟩ hi
    rw [mem_product, mem_filter] at hi
    obtain ⟨⟨-, hW⟩, hXs⟩ := hi
    refine sum_powerset_filter_card_inter_le_card_inter_le h𝒞 hr hW hN₂ (by grind) ?_ p_nonneg hp₁
    grw [ncard_edgeSet_iSup_sdiff_le (by positivity [α_pos (Δ := Δ) (t := t) (by grind)]) hX' hXs,
      ← mul_assoc, t_mul_α (by grind)]
  · grw [card_product_piFinset_le, h𝒳]
    exact exp_add_mul_lt_one (Containers.one_le_C _ _)
      (le_rpow_mul_log_pow (one_le_θ hΔ) (by exact_mod_cast (by grind : 3 ≤ N))) (by grind)
      (p_mul_div (by grind))
      ((le_card_filter_le_card_inter h𝒞 hr (W := univ) (by simp) hN₂ (by grind)).trans
        (by exact_mod_cast card_filter_le _ _)) p_nonneg
  · rintro s ⟨hs, hsP, hsE⟩
    refine ⟨hs, not_le.1 hsP, ?_⟩
    intro W hW Xs hXs
    exact not_le.1 (hsE (W, Xs) (by simp [hW, hXs]))

/-- Some union of cliques of a decomposition `𝒞` of the complete graph on `Fin N` into cliques of
size `k Δ t`, where `N ≥ k Δ t * K Δ t * n`, has at most
`3 * k Δ t ^ 2 * C' Δ t * N ^ (2 - 1 / θ Δ) * log N ^ 3` edges and a color class containing a copy
of `H` in each of its colorings with `t` colors. -/
private lemma exists_ncard_edgeSet_cliqueUnion_le (hΔ : 3 ≤ Δ) (ht : 2 ≤ t)
    (H : SimpleGraph (Fin n)) [DecidableRel H.Adj] (hH : H.maxDegree ≤ Δ) (hn : 1 ≤ n)
    (hN : k Δ t * K Δ t * n ≤ N)
    (h𝒞 : (⊤ : SimpleGraph (Fin N)).IsCliqueDecomposition (k Δ t) 𝒞) :
    ∃ s : Finset (Finset (Fin N)), (cliqueUnion s).edgeSet.ncard ≤
        3 * k Δ t ^ 2 * C' Δ t * N ^ (2 - 1 / θ Δ) * log N ^ 3 ∧
      ∀ χ : (cliqueUnion s).EdgeLabeling (Fin t), ∃ i, H ⊑ χ.labelGraph i := by
  classical
  obtain ⟨hN₁, -, hN₃, -⟩ := le_of_k_mul_K_mul_le hn hN
  obtain ⟨𝒳, h𝒳card, h𝒳, X', hX'⟩ := exists_containers hΔ (by grind) H hH hN₃
  choose hX'free hX'card using hX'
  obtain ⟨s, hs𝒞, hs, hsW⟩ :=
    exists_subset_card_lt_forall_card_inter_lt hΔ ht hn hN h𝒞 h𝒳card hX'card
  refine ⟨s, ?_, ?_⟩
  · grw [ncard_edgeSet_cliqueUnion_le_of_card_le h𝒞 two_le_k hs𝒞 p_nonneg hs.le,
      p_mul_sq (by grind)]
    exact le_of_eq (by ring)
  · intro χ
    by_contra hχ
    obtain ⟨W, hW, Xs, hXs, hfree⟩ :=
      exists_cliqueFree_restrict_sdiff (by grind) H X' h𝒳 hX'free χ (not_exists.1 hχ)
    exact (card_inter_filter_le_card_inter_filter hfree).not_gt (hsW W hW Xs hXs)

end RandomCliqueGraph

section Final

variable {n Δ t : ℕ}

/-- The divisibility conditions `κ - 1 ∣ N - 1` and `κ.choose 2 ∣ N.choose 2` for a decomposition of
the complete graph on `N = κ * (κ - 1) * L + 1` vertices into cliques of size `κ`. -/
private lemma sub_one_dvd_and_choose_two_dvd (κ L : ℕ) :
    κ - 1 ∣ κ * (κ - 1) * L + 1 - 1 ∧ κ.choose 2 ∣ (κ * (κ - 1) * L + 1).choose 2 := by
  refine ⟨Dvd.intro (κ * L) ?_,
    Dvd.intro ((κ * (κ - 1) * L + 1) * L) (Nat.eq_of_mul_eq_mul_left two_pos ?_)⟩
  · rw [Nat.add_sub_cancel]
    ring
  rw [Nat.choose_two_right, Nat.choose_two_right, ← mul_assoc,
    Nat.mul_div_cancel' (Nat.even_mul_pred_self _).two_dvd,
    Nat.mul_div_cancel' (Nat.even_mul_pred_self _).two_dvd, Nat.add_sub_cancel]
  ring

/-- The complete graph on `k Δ t * (k Δ t - 1) * K Δ t * n + 1` vertices decomposes into cliques
of size `k Δ t`. -/
private lemma exists_isCliqueDecomposition_top (hn : 1 ≤ n) :
    ∃ 𝒞 : Finset (Finset (Fin (k Δ t * (k Δ t - 1) * K Δ t * n + 1))),
      (⊤ : SimpleGraph (Fin (k Δ t * (k Δ t - 1) * K Δ t * n + 1))).IsCliqueDecomposition
        (k Δ t) 𝒞 := by
  have hK : 2 ^ 2 ^ (2 ^ 10 * k Δ t ^ 3) ≤ k Δ t * (k Δ t - 1) * K Δ t * n + 1 := by
    grw [← k_mul_K_mul_le, ← (by grind [two_le_k] : 1 ≤ k Δ t), ← hn, one_mul, mul_one, K]
    grind
  obtain ⟨𝒞, h𝒞⟩ := (SimpleGraph.exists_isCliqueDecomposition_iff_dvd two_le_k hK).2
    (by simpa [mul_assoc] using sub_one_dvd_and_choose_two_dvd (k Δ t) (K Δ t * n))
  exact ⟨(Set.toFinite 𝒞).toFinset, by rwa [Set.Finite.coe_toFinset]⟩

/-- The bound on the number of edges of the random clique graph on
`k Δ t * (k Δ t - 1) * K Δ t * n + 1` vertices in terms of `n`. -/
private lemma mul_rpow_mul_log_pow_le_C₁_mul (hΔ : 3 ≤ Δ) (hn : 2 ≤ n) :
    3 * k Δ t ^ 2 * C' Δ t * ((k Δ t * (k Δ t - 1) * K Δ t * n + 1 : ℕ) : ℝ) ^ (2 - 1 / θ Δ) *
        log ((k Δ t * (k Δ t - 1) * K Δ t * n + 1 : ℕ) : ℝ) ^ 3 ≤
      C₁ Δ t * n ^ (2 - 2 * (Δ - 1) / (Δ ^ 2 + Δ - 4) : ℝ) * log n ^ 3 := by
  have hθ := one_le_θ hΔ
  have hNA : k Δ t * (k Δ t - 1) * K Δ t * n + 1 ≤ (k Δ t ^ 2 * K Δ t + 1) * n := by
    grw [Nat.sub_le]
    grind
  rw [← one_div_div _ (2 * ((Δ : ℝ) - 1)), ← θ, C₁, mul_assoc (3 * (k Δ t : ℝ) ^ 2 * C' Δ t)]
  grw [rpow_mul_log_pow_le (n := n) (A := k Δ t ^ 2 * K Δ t + 1) (by exact_mod_cast hn)
    (le_add_of_nonneg_left (by positivity)) (by exact_mod_cast Nat.le_add_left 1 _)
    (by exact_mod_cast hNA)
    (sub_nonneg.2 ((div_le_one_of_le₀ hθ (by linarith)).trans one_le_two))
    (sub_le_self _ (one_div_nonneg.2 (by linarith)))]
  · exact le_of_eq (by ring)
  · positivity [C'_pos (Δ := Δ) (t := t)]

/-- A graph on at most one vertex is contained in every graph on `Fin 1`. -/
private lemma isContained_of_le_one (hn : n ≤ 1) (H : SimpleGraph (Fin n))
    (G : SimpleGraph (Fin 1)) : H ⊑ G := by
  refine ⟨⟨⟨Fin.castLE hn, ?_⟩, Fin.castLE_injective hn⟩⟩
  intro a b h
  exact absurd (Fin.ext (by grind)) (H.ne_of_adj h)

end Final

/-- **Size-Ramsey numbers of graphs of bounded degree** (Theorem 1.1). For `Δ ≥ 3` and `t ≥ 2`,
the `t`-color size-Ramsey number of a graph `H` on `Fin n` with maximum degree at most `Δ` is at
most `C Δ t * n ^ (2 - 2 * (Δ - 1) / (Δ ^ 2 + Δ - 4)) * log n ^ 3`: some graph `G` with at most
this many edges has the property that every coloring of its edges with `t` colors has a color class
that contains a copy of `H`. -/
theorem multicolour_sizeRamsey_bdd_deg_le {Δ t n : ℕ} (hΔ : 3 ≤ Δ) (ht : 2 ≤ t)
    (H : SimpleGraph (Fin n)) [DecidableRel H.Adj] (hH : H.maxDegree ≤ Δ) :
    ∃ (N : ℕ) (G : SimpleGraph (Fin N)), G.edgeSet.ncard ≤
        C Δ t * n ^ (2 - 2 * (Δ - 1) / (Δ ^ 2 + Δ - 4) : ℝ) * log n ^ 3 ∧
      ∀ χ : G.EdgeLabeling (Fin t), ∃ i, H ⊑ χ.labelGraph i := by
  rcases le_or_gt n 1 with hn | hn
  · exact ⟨1, ⊥, by interval_cases n <;> simp,
      fun χ ↦ ⟨⟨0, by grind⟩, isContained_of_le_one hn H _⟩⟩
  obtain ⟨𝒞, h𝒞⟩ := exists_isCliqueDecomposition_top (Δ := Δ) (t := t) hn.le
  obtain ⟨s, hs, hχ⟩ := exists_ncard_edgeSet_cliqueUnion_le hΔ ht H hH hn.le k_mul_K_mul_le h𝒞
  refine ⟨_, cliqueUnion s, ?_, hχ⟩
  grw [hs, mul_rpow_mul_log_pow_le_C₁_mul hΔ hn, C₁_le_C hΔ (by omega)]

/-- **Size-Ramsey numbers of graphs of bounded degree** (Theorem 1.1), for the size-Ramsey number.
For `Δ ≥ 3` and `t ≥ 2`, a graph `H` on `Fin n` with maximum degree at most `Δ` has
`r̂_t(H) ≤ C Δ t * n ^ (2 - 2 * (Δ - 1) / (Δ ^ 2 + Δ - 4)) * log n ^ 3`. -/
theorem multicolour_sizeRamseyNumber_bdd_deg_le {Δ t n : ℕ} (hΔ : 3 ≤ Δ) (ht : 2 ≤ t)
    (H : SimpleGraph (Fin n)) [DecidableRel H.Adj] (hH : H.maxDegree ≤ Δ) :
    (H.sizeRamseyNumber t : ℝ) ≤
      C Δ t * n ^ (2 - 2 * (Δ - 1) / (Δ ^ 2 + Δ - 4) : ℝ) * log n ^ 3 := by
  obtain ⟨N, G, hG, hχ⟩ := multicolour_sizeRamsey_bdd_deg_le hΔ ht H hH
  grw [← hG]
  exact_mod_cast SimpleGraph.Arrows.sizeRamseyNumber_le hχ

end BddDegreeSizeRamseyViaContainers
