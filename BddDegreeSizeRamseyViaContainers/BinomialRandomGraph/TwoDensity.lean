/-
Copyright (c) 2026 Gabriel Dahia. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Gabriel Dahia
-/
module

public import BddDegreeSizeRamseyViaContainers.Basic
public import BddDegreeSizeRamseyViaContainers.SimpleGraph.TwoDensity
public import Mathlib.Combinatorics.SimpleGraph.Coloring.EdgeLabeling
public import Mathlib.Combinatorics.SimpleGraph.Copy
public import Mathlib.Probability.Combinatorics.BinomialRandomGraph.Defs
import BddDegreeSizeRamseyViaContainers.Container.BoundedDegree
import BddDegreeSizeRamseyViaContainers.Probability.Binomial
import BddDegreeSizeRamseyViaContainers.SimpleGraph.Count
import BddDegreeSizeRamseyViaContainers.SimpleGraph.Ramsey
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Combinatorics.SimpleGraph.DegreeSum
import Mathlib.Data.Nat.Choose.Cast
import Mathlib.Tactic.Lemma
import Mathlib.Tactic.TypeStar

/-!
# Partition universality for graphs of bounded 2-density

Theorem 1.3 of the paper, which extends the random Ramsey theorem of Rödl and Ruciński. If
`N ≥ C * n` and `p ≥ C * N ^ (-1 / θ) * log N ^ 3`, then with probability at least
`1 - exp (-c * p * n ^ 2)` every coloring of the edges of `G(N, p)` with `t` colors has a color
class that contains every graph on `n` vertices with maximum degree at most `Δ` and maximum
2-density at most `θ`.

The proof takes, for each such graph `H`, the containers of Theorem 1.4 for the graphs without a
copy of `H`. If no color class of a coloring of `G` contains every such graph, then `G` lies in
the union of `t` containers, one for each color. By Lemma 2.1 this union misses a fixed fraction
of the `N.choose 2` pairs of vertices, and a union bound over the choices of `t` containers bounds
the probability of this event.

The constants `TwoDensity.C` and `TwoDensity.c` of the statement are defined in
`BddDegreeSizeRamseyViaContainers.Basic`.

## Main statements

* `SimpleGraph.one_sub_exp_le_binomialRandom_real_of_m₂Density_le`: Theorem 1.3 of the paper.
-/

public section

open Real unitInterval
open scoped SimpleGraph

namespace BddDegreeSizeRamseyViaContainers.TwoDensity

/-- If `t ≥ 1`, then `0 < (ramseyBound t (Δ + 1)).choose 2`. -/
private lemma choose_two_ramseyBound_pos {Δ t : ℕ} (ht : 1 ≤ t) :
    0 < ((ramseyBound t (Δ + 1)).choose 2 : ℝ) := by
  exact_mod_cast Nat.choose_pos (Nat.one_lt_pow (by positivity) (by grind))

/-- If `t ≥ 1`, then `0 < α Δ t`. -/
private lemma α_pos {Δ t : ℕ} (ht : 1 ≤ t) : 0 < α Δ t := by
  have := choose_two_ramseyBound_pos (Δ := Δ) ht
  unfold α
  positivity

/-- `ramseyBound t (Δ + 1) + Containers.C Δ (α Δ t) ≤ C Δ t`. -/
private lemma ramseyBound_add_le_C (Δ t : ℕ) :
    ramseyBound t (Δ + 1) + Containers.C Δ (α Δ t) ≤ C Δ t := by
  have := Containers.one_le_C Δ (α Δ t)
  exact le_add_of_nonneg_right (by positivity)

/-- `16 * r * t * (3 * Δ + Containers.C Δ (α Δ t)) ≤ C Δ t`, where
`r = (ramseyBound t (Δ + 1)).choose 2`. -/
private lemma sixteen_mul_le_C (Δ t : ℕ) :
    16 * (ramseyBound t (Δ + 1)).choose 2 * t * (3 * Δ + Containers.C Δ (α Δ t)) ≤ C Δ t := by
  have := Containers.one_le_C Δ (α Δ t)
  exact le_add_of_nonneg_left (by positivity)

/-- If `n ≥ 3` and `⌈C Δ t * n⌉₊ ≤ N`, then `N` is at least `Containers.C Δ (α Δ t) * n`,
`ramseyBound t (Δ + 1)`, `n` and `3`. -/
private lemma le_of_ceil_C_mul_le {Δ t n N : ℕ} (hn : 3 ≤ n) (hN : ⌈C Δ t * n⌉₊ ≤ N) :
    Containers.C Δ (α Δ t) * n ≤ N ∧ ramseyBound t (Δ + 1) ≤ N ∧ n ≤ N ∧ 3 ≤ N := by
  have hCN := Nat.ceil_le.1 hN
  have hRK := ramseyBound_add_le_C Δ t
  have hK := Containers.one_le_C Δ (α Δ t)
  have hn' : (3 : ℝ) ≤ n := by exact_mod_cast hn
  have hnN : n ≤ N := by exact_mod_cast (by nlinarith : (n : ℝ) ≤ N)
  refine ⟨by nlinarith, ?_, hnN, by grind⟩
  exact_mod_cast (by nlinarith [(ramseyBound t (Δ + 1)).cast_nonneg (α := ℝ)] :
    (ramseyBound t (Δ + 1) : ℝ) ≤ N)

/-! ### Estimates for the union bound -/

/-- If `N ≥ 3`, then `1 ≤ log N`. -/
private lemma one_le_log {N : ℕ} (hN : 3 ≤ N) : 1 ≤ log N := by
  rw [le_log_iff_exp_le (by positivity)]
  linarith [exp_one_lt_d9, (Nat.ofNat_le_cast.2 hN : (3 : ℝ) ≤ N)]

/-- If `N ≥ 2`, then `N ^ 2 / 4 ≤ N.choose 2`. -/
private lemma sq_div_four_le_choose_two {N : ℕ} (hN : 2 ≤ N) : (N : ℝ) ^ 2 / 4 ≤ N.choose 2 := by
  rw [Nat.cast_choose_two]
  nlinarith [(Nat.ofNat_le_cast.2 hN : (2 : ℝ) ≤ N)]

/-- If `n ≤ N`, `N ≥ 3` and `θ ≥ 1`, then
`(n ^ 2 + 1) ^ (Δ * n) ≤ exp (3 * Δ * (N ^ (2 - 1 / θ) * log N ^ 3))`. -/
private lemma pow_le_exp {Δ n N : ℕ} {θ : ℝ} (hθ : 1 ≤ θ) (hnN : n ≤ N) (hN : 3 ≤ N) :
    ((n : ℝ) ^ 2 + 1) ^ (Δ * n) ≤ exp (3 * Δ * (N ^ (2 - 1 / θ) * log N ^ 3)) := by
  have hn : (n : ℝ) ≤ N := by exact_mod_cast hnN
  have hN' : (3 : ℝ) ≤ N := by exact_mod_cast hN
  calc ((n : ℝ) ^ 2 + 1) ^ (Δ * n) ≤ ((N : ℝ) ^ 3) ^ (Δ * n) := by
        gcongr
        nlinarith [mul_self_le_mul_self (Nat.cast_nonneg n) hn]
    _ = exp (3 * Δ * (n * log N)) := by
        rw [← exp_log (by positivity : (0 : ℝ) < N ^ 3), log_pow, ← exp_natCast_mul]
        push_cast
        ring_nf
    _ ≤ exp (3 * Δ * (N ^ (2 - 1 / θ) * log N ^ 3)) := by
        gcongr exp (3 * Δ * ?_)
        refine mul_le_mul (hn.trans (self_le_rpow_of_one_le (by linarith) ?_))
          (le_self_pow₀ (one_le_log hN) (by norm_num)) (by positivity) (by positivity)
        linarith [div_le_one_of_le₀ hθ (by linarith)]

/-- The number `((n ^ 2 + 1) ^ (Δ * n) * exp (K * N ^ (2 - 1 / θ) * log N ^ 3)) ^ t` of choices of
`t` containers is at most `exp (t * (3 * Δ + K) * (N ^ (2 - 1 / θ) * log N ^ 3))`. -/
private lemma pow_mul_exp_le_exp {Δ t n N : ℕ} {θ K : ℝ} (hθ : 1 ≤ θ) (hnN : n ≤ N)
    (hN : 3 ≤ N) :
    (((n : ℝ) ^ 2 + 1) ^ (Δ * n) * exp (K * N ^ (2 - 1 / θ) * log N ^ 3)) ^ t ≤
      exp (t * (3 * Δ + K) * (N ^ (2 - 1 / θ) * log N ^ 3)) := by
  grw [pow_le_exp hθ hnN hN, ← exp_add, ← exp_natCast_mul, exp_le_exp]
  exact le_of_eq (by ring)

/-- If `a * N ^ (-1 / θ) * log N ^ 3 ≤ p` and `N > 0`, then
`a * (N ^ (2 - 1 / θ) * log N ^ 3) ≤ p * N ^ 2`. -/
private lemma mul_rpow_two_sub_le {N : ℕ} {θ a p : ℝ} (hN : 0 < N)
    (hp : a * N ^ (-1 / θ) * log N ^ 3 ≤ p) : a * (N ^ (2 - 1 / θ) * log N ^ 3) ≤ p * N ^ 2 := by
  rw [sub_eq_add_neg, rpow_add (by positivity), rpow_two, ← neg_div]
  linarith [mul_le_mul_of_nonneg_right hp (sq_nonneg (N : ℝ))]

/-- The union bound of Theorem 1.3: if `p ≥ 16 * r * t * (3 * Δ + K) * N ^ (-1 / θ) * log N ^ 3`,
then the number of choices of `t` containers times the probability
`exp (-(p * (N.choose 2 / (2 * r))))` that `G(N, p)` lies in their union is at most
`exp (-(1 / (16 * (r + 1))) * p * n ^ 2)`. -/
private lemma pow_mul_exp_mul_exp_le {Δ t n N : ℕ} {θ K r p : ℝ} (hθ : 1 ≤ θ) (hnN : n ≤ N)
    (hN : 3 ≤ N) (hK : 0 ≤ K) (hr : 0 < r)
    (hp : 16 * r * t * (3 * Δ + K) * N ^ (-1 / θ) * log N ^ 3 ≤ p) :
    (((n : ℝ) ^ 2 + 1) ^ (Δ * n) * exp (K * N ^ (2 - 1 / θ) * log N ^ 3)) ^ t *
        exp (-(p * (N.choose 2 / (2 * r)))) ≤ exp (-(1 / (16 * (r + 1))) * p * n ^ 2) := by
  have hp₀ : 0 ≤ p := hp.trans' (by positivity)
  grw [pow_mul_exp_le_exp hθ hnN hN, ← exp_add, exp_le_exp]
  calc t * (3 * Δ + K) * ((N : ℝ) ^ (2 - 1 / θ) * log N ^ 3) + -(p * (N.choose 2 / (2 * r)))
      ≤ p * N ^ 2 / (16 * r) + -(p * (N ^ 2 / 4 / (2 * r))) := by
        gcongr
        · rw [le_div_iff₀ (by positivity)]
          linarith [mul_rpow_two_sub_le (by grind) hp]
        · exact sq_div_four_le_choose_two (by grind)
    _ = -(p * N ^ 2 / (16 * r)) := by ring
    _ ≤ -(p * n ^ 2 / (16 * (r + 1))) := by
        gcongr
        linarith
    _ = -(1 / (16 * (r + 1))) * p * n ^ 2 := by ring

end BddDegreeSizeRamseyViaContainers.TwoDensity

namespace SimpleGraph

open BddDegreeSizeRamseyViaContainers hiding C c
open BddDegreeSizeRamseyViaContainers.TwoDensity Finset

/-! ### Containers for the graphs of bounded degree and 2-density -/

/-- A graph on `Fin n` of maximum degree at most `Δ` has at most `Δ * n` edges. -/
private lemma ncard_edgeSet_le_of_maxDegree_le {Δ n : ℕ} {H : SimpleGraph (Fin n)}
    [DecidableRel H.Adj] (hH : H.maxDegree ≤ Δ) : H.edgeSet.ncard ≤ Δ * n := by
  have : ∑ v, H.degree v ≤ ∑ _v : Fin n, Δ := by
    gcongr with v
    exact (H.degree_le_maxDegree v).trans hH
  simp only [sum_const, card_univ, Fintype.card_fin, smul_eq_mul] at this
  rw [← coe_edgeFinset, Set.ncard_coe_finset]
  grind [H.sum_degrees_eq_twice_card_edges]

/-- There are at most `(n ^ 2 + 1) ^ (Δ * n)` graphs on `Fin n` of maximum degree at most `Δ`. -/
private lemma exists_finset_forall_maxDegree_le_mem (Δ n : ℕ) :
    ∃ Hs : Finset (SimpleGraph (Fin n)), #Hs ≤ ((n : ℝ) ^ 2 + 1) ^ (Δ * n) ∧
      ∀ (H : SimpleGraph (Fin n)) [DecidableRel H.Adj], H.maxDegree ≤ Δ → H ∈ Hs := by
  classical
  refine ⟨({H | H.edgeSet.ncard ≤ Δ * n} : Finset (SimpleGraph (Fin n))), ?_,
    fun H _ hH ↦ by simpa using ncard_edgeSet_le_of_maxDegree_le hH⟩
  rw [← Set.ncard_coe_finset, coe_filter_univ]
  exact_mod_cast (by simpa using ncard_setOf_ncard_edgeSet_le_le (V := Fin n) (Δ * n))

/-- Theorem 1.4 for a graph `H` on `Fin n`, with containers that become free of
`(Δ + 1)`-cliques. The family is empty if `H` has maximum degree above `Δ` or maximum 2-density
above `θ`. -/
private lemma exists_containers {Δ n N : ℕ} {θ a : ℝ} (hΔ : 1 ≤ Δ) (ha : 0 < a) (hθ : 1 ≤ θ)
    (hn : 3 ≤ n) (hN : Containers.C Δ a * n ≤ N) (H : SimpleGraph (Fin n)) :
    ∃ 𝒳 : Finset (SimpleGraph (Fin N)),
      #𝒳 ≤ exp (Containers.C Δ a * N ^ (2 - 1 / θ) * log N ^ 3) ∧
      (∀ X ∈ 𝒳, ∃ X' ≤ X, X'.CliqueFree (Δ + 1) ∧
        ((X.edgeSet \ X'.edgeSet).ncard : ℝ) ≤ a * (Fintype.card (Fin N)).choose 2) ∧
      ∀ [DecidableRel H.Adj], H.maxDegree ≤ Δ → H.m₂Density (by simpa) ≤ θ →
        ∀ G : SimpleGraph (Fin N), H.Free G → ∃ X ∈ 𝒳, G ≤ X := by
  by_cases h : ∃ _ : DecidableRel H.Adj, H.maxDegree ≤ Δ ∧ H.m₂Density (by simpa) ≤ θ
  · obtain ⟨_, hH, hHθ⟩ := h
    have hdeg (x : Fin n) : H.degree x ≤ Δ := (H.degree_le_maxDegree x).trans hH
    obtain ⟨φ⟩ := nonempty_hom_top_of_degree_le hdeg
    obtain ⟨𝒳, h𝒳, hcover, hclose⟩ := exists_containers_of_degree_le (V := Fin N) hΔ ha hθ hdeg φ
      ((m₂Density_le_iff _).1 hHθ) (by simpa using hN)
    refine ⟨𝒳, by simpa using h𝒳, ?_, fun _ _ ↦ hcover⟩
    intro X hX
    obtain ⟨X', hX', hfree, hcard⟩ := hclose X hX
    refine ⟨X', hX', ?_, hcard⟩
    rwa [← Fintype.card_fin (Δ + 1), cliqueFree_card_iff_free_top]
  · refine ⟨∅, by simp [(exp_pos _).le], by simp, ?_⟩
    intro _ hH hHθ
    exact (h ⟨_, hH, hHθ⟩).elim

/-- If some coloring of `G` with `t` colors has no color class that contains every graph on
`Fin n` of maximum degree at most `Δ` and maximum 2-density at most `θ`, then `G` lies in the
union of `t` containers `Z i`, one for each color. -/
private lemma exists_mem_piFinset_le_iSup {Δ t n N : ℕ} {θ : ℝ} (hn : 3 ≤ n)
    [DecidableEq (SimpleGraph (Fin N))] {Hs : Finset (SimpleGraph (Fin n))}
    (hHs : ∀ (H : SimpleGraph (Fin n)) [DecidableRel H.Adj], H.maxDegree ≤ Δ → H ∈ Hs)
    {𝒳 : SimpleGraph (Fin n) → Finset (SimpleGraph (Fin N))}
    (h𝒳 : ∀ (H : SimpleGraph (Fin n)) [DecidableRel H.Adj], H.maxDegree ≤ Δ →
      H.m₂Density (by simpa) ≤ θ → ∀ G : SimpleGraph (Fin N), H.Free G → ∃ X ∈ 𝒳 H, G ≤ X)
    {G : SimpleGraph (Fin N)}
    (hG : G ∉ {G : SimpleGraph (Fin N) | ∀ χ : G.EdgeLabeling (Fin t), ∃ i,
      ∀ (H : SimpleGraph (Fin n)) [DecidableRel H.Adj],
        H.maxDegree ≤ Δ ∧ H.m₂Density (by simpa) ≤ θ → H ⊑ χ.labelGraph i}) :
    ∃ Z ∈ Fintype.piFinset fun _ : Fin t ↦ Hs.biUnion 𝒳, ⊥ ≤ G ∧ G ≤ ⨆ i, Z i := by
  rw [Set.mem_ofPred_eq] at hG
  push Not at hG
  obtain ⟨χ, hχ⟩ := hG
  have (i : Fin t) : ∃ X ∈ Hs.biUnion 𝒳, χ.labelGraph i ≤ X := by
    obtain ⟨H, hdec, ⟨hH, hHθ⟩, hfree⟩ := hχ i
    obtain ⟨X, hX, hle⟩ := @h𝒳 H hdec hH hHθ _ (not_nonempty_iff.2 hfree)
    exact ⟨X, mem_biUnion.2 ⟨H, @hHs H hdec hH, hX⟩, hle⟩
  choose Z hZ hle using this
  refine ⟨Z, Fintype.mem_piFinset.2 hZ, bot_le, ?_⟩
  rw [← χ.iSup_labelGraph]
  exact iSup_mono hle

/-- Lemma 2.1 for the containers: if `N ≥ ramseyBound t (Δ + 1)` and each of `t` graphs `Z i`
becomes free of `(Δ + 1)`-cliques after removing at most `α Δ t * N.choose 2` edges, then their
union has at most `(1 - 1 / (2 * r)) * N.choose 2` edges, where
`r = (ramseyBound t (Δ + 1)).choose 2`. -/
private lemma ncard_edgeSet_iSup_le_of_cliqueFree {Δ t N : ℕ} (ht : 1 ≤ t)
    (hN : ramseyBound t (Δ + 1) ≤ N) {Z : Fin t → SimpleGraph (Fin N)}
    (hZ : ∀ i, ∃ Z' ≤ Z i, Z'.CliqueFree (Δ + 1) ∧
      ((Z i).edgeSet \ Z'.edgeSet).ncard ≤ α Δ t * (Fintype.card (Fin N)).choose 2) :
    (⨆ i, Z i).edgeSet.ncard ≤
      (1 - 1 / (2 * (ramseyBound t (Δ + 1)).choose 2) : ℝ) * N.choose 2 := by
  have hr := choose_two_ramseyBound_pos (Δ := Δ) ht
  have ht' : (t : ℝ) ≠ 0 := by positivity
  convert ncard_edgeSet_iSup_le (t := t) (k := Δ + 1) (by simp) (by grind) (by simpa using hN)
    (α_pos ht).le hZ using 2
  · unfold α
    field_simp
    ring
  · simp

/-- If a graph `Z` on `Fin N` has at most `(1 - 1 / (2 * r)) * N.choose 2` edges, then `G(N, p)`
is contained in `Z` with probability at most `exp (-(p * (N.choose 2 / (2 * r))))`. -/
private lemma pow_mul_one_sub_pow_le {N : ℕ} {r : ℝ} (hr : 0 < r) (p : I)
    {Z : SimpleGraph (Fin N)} (hZ : Z.edgeSet.ncard ≤ (1 - 1 / (2 * r)) * N.choose 2) :
    (p : ℝ) ^ (⊥ : SimpleGraph (Fin N)).edgeSet.ncard *
        (1 - p) ^ ((Fintype.card (Fin N)).choose 2 - Z.edgeSet.ncard) ≤
      exp (-(p * (N.choose 2 / (2 * r)))) := by
  have hle : Z.edgeSet.ncard ≤ N.choose 2 := by
    exact_mod_cast hZ.trans (mul_le_of_le_one_left (by positivity) (sub_le_self _ (by positivity)))
  have : (N.choose 2 : ℝ) / (2 * r) ≤ N.choose 2 - Z.edgeSet.ncard := by
    rw [div_eq_mul_one_div]
    linarith
  simp only [edgeSet_bot, Set.ncard_empty, pow_zero, one_mul, Fintype.card_fin]
  grw [pow_le_pow_left₀ (sub_nonneg.2 (le_one p)) (one_sub_le_exp_neg p), ← exp_natCast_mul]
  gcongr
  push_cast [hle]
  nlinarith [nonneg p]

/-- If `#s ≤ a` and `#(f i) ≤ b` for every `i`, then `#(s.biUnion f) ≤ a * b`. -/
private lemma card_biUnion_le_mul {ι β : Type*} [DecidableEq β] {s : Finset ι}
    {f : ι → Finset β} {a b : ℝ} (hs : #s ≤ a) (hf : ∀ i, #(f i) ≤ b) (hb : 0 ≤ b) :
    #(s.biUnion f) ≤ a * b := by
  calc (#(s.biUnion f) : ℝ) ≤ ∑ i ∈ s, (#(f i) : ℝ) := by exact_mod_cast card_biUnion_le
    _ ≤ ∑ _i ∈ s, b := by
        gcongr with i
        exact hf i
    _ ≤ a * b := by
        rw [sum_const, nsmul_eq_mul]
        gcongr

/-- **Theorem 1.3.** Let `Δ ≥ 2`, `t ≥ 2`, `θ ≥ 1` and `n ≥ 3`. If `N ≥ ⌈C Δ t * n⌉₊` and
`p ≥ C Δ t * N ^ (-1 / θ) * log N ^ 3`, then, with probability at least
`1 - exp (-c Δ t * p * n ^ 2)`, every coloring of the edges of `G(Fin N, p)` with `t` colors has
a color class that contains a copy of every graph on `Fin n` with maximum degree at most `Δ` and
maximum 2-density at most `θ`. -/
lemma one_sub_exp_le_binomialRandom_real_of_m₂Density_le {Δ t n N : ℕ} {θ : ℝ} (hΔ : 2 ≤ Δ)
    (ht : 2 ≤ t) (hn : 3 ≤ n) (hθ : 1 ≤ θ) (hN : ⌈C Δ t * n⌉₊ ≤ N) {p : I}
    (hp : C Δ t * N ^ (-1 / θ) * log N ^ 3 ≤ p) :
    1 - exp (-c Δ t * p * n ^ 2) ≤ (G(Fin N, p)).real
      {G | ∀ χ : G.EdgeLabeling (Fin t), ∃ i, ∀ (H : SimpleGraph (Fin n)) [DecidableRel H.Adj],
        H.maxDegree ≤ Δ ∧ H.m₂Density (by simpa) ≤ θ → H ⊑ χ.labelGraph i} := by
  classical
  obtain ⟨hKN, hRN, hnN, hN3⟩ := le_of_ceil_C_mul_le hn hN
  obtain ⟨Hs, hHs, hHsmem⟩ := exists_finset_forall_maxDegree_le_mem Δ n
  choose 𝒳 h𝒳card h𝒳close h𝒳 using exists_containers (by grind) (α_pos (by grind)) hθ hn hKN
  grw [← one_sub_sum_le_binomialRandom_real (Fintype.piFinset fun _ : Fin t ↦ Hs.biUnion 𝒳) p
    (S := fun _ ↦ ⊥) (X := fun Z ↦ ⨆ i, Z i) (fun _ _ ↦ bot_le)
    fun G hG ↦ exists_mem_piFinset_le_iSup hn hHsmem h𝒳 hG]
  gcongr 1 - ?_
  calc _ ≤ ∑ _Z ∈ Fintype.piFinset fun _ : Fin t ↦ Hs.biUnion 𝒳,
        exp (-(p * (N.choose 2 / (2 * ((ramseyBound t (Δ + 1)).choose 2 : ℝ))))) := by
        gcongr with Z hZ
        apply pow_mul_one_sub_pow_le (choose_two_ramseyBound_pos (by grind)) p
        apply ncard_edgeSet_iSup_le_of_cliqueFree (by grind) hRN
        intro i
        obtain ⟨H, -, hZi⟩ := mem_biUnion.1 (Fintype.mem_piFinset.1 hZ i)
        exact h𝒳close H _ hZi
    _ ≤ (((n : ℝ) ^ 2 + 1) ^ (Δ * n) *
          exp (Containers.C Δ (α Δ t) * N ^ (2 - 1 / θ) * log N ^ 3)) ^ t *
        exp (-(p * (N.choose 2 / (2 * ((ramseyBound t (Δ + 1)).choose 2 : ℝ))))) := by
        rw [sum_const, nsmul_eq_mul, Fintype.card_piFinset_const]
        push_cast
        gcongr
        exact card_biUnion_le_mul hHs h𝒳card (exp_pos _).le
    _ ≤ exp (-c Δ t * p * n ^ 2) :=
        pow_mul_exp_mul_exp_le hθ hnN hN3 (by linarith [Containers.one_le_C Δ (α Δ t)])
          (choose_two_ramseyBound_pos (by grind))
          (by grw [← hp, sixteen_mul_le_C])

end SimpleGraph
