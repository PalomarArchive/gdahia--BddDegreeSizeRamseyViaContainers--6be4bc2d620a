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
import Aesop.Main
import BddDegreeSizeRamseyViaContainers.BinomialRandomGraph.TwoDensity
import BddDegreeSizeRamseyViaContainers.BinomialRandomGraph.Universality
import BddDegreeSizeRamseyViaContainers.RandomRamsey.ZeroStatement
import Mathlib.Tactic.Lemma

/-!
# Partition universality of sparse binomial random graphs

A graph `G` is `t`-partition universal for a family of graphs if every coloring of the edges of
`G` with `t` colors has a color class that contains a copy of every graph of the family. The law of
the binomial random graph on `V` with edge probability `p` is `G(V, p)`, that is
`SimpleGraph.binomialRandom V p`.

The constants `C Δ t = ack (2 * Δ + 128) (Δ + t)` and `c Δ = 1 / ack 64 Δ` of the statements are
defined in `BddDegreeSizeRamseyViaContainers.Basic`.

## Main statements

* `BddDegreeSizeRamseyViaContainers.bin_random_graph_bdd_deg_partition_univ_thr_le`: Theorem 1.2
  of the paper, Conlon's conjecture. If `N ≥ C Δ t * n` and `p ≥ C Δ t * N ^ (-2 / (Δ + 2))`, then
  `G(Fin N, p)` is `t`-partition universal for the graphs on `Fin n` with maximum degree at most
  `Δ` with probability at least `1 - exp (-p * n ^ 2 / C Δ t)`.
* `BddDegreeSizeRamseyViaContainers.bin_random_graph_m₂_dens_bdd_deg_partition_univ_thr_le`:
  Theorem 1.3 of the paper. If `N ≥ C Δ t * n` and `p ≥ C Δ t * N ^ (-1 / θ) * log N ^ 3`, then
  `G(Fin N, p)` is `t`-partition universal for the graphs on `Fin n` with maximum degree at most
  `Δ` and maximum 2-density at most `θ` with probability at least
  `1 - exp (-p * n ^ 2 / C Δ t)`.
* `BddDegreeSizeRamseyViaContainers.le_bin_random_graph_bdd_deg_partition_univ_thr`: the lower
  bound for Conlon's conjecture. If `n ≥ Δ + 1` and `p ≤ c Δ * N ^ (-2 / (Δ + 2))`, then
  `G(Fin N, p)` is `t`-partition universal for the graphs on `Fin n` with maximum degree at most
  `Δ` with probability at most `N ^ (-1 / (Δ + 2)) / c Δ`. The graph made of a
  `(Δ + 1)`-clique and isolated vertices is such a graph, and by the 0-statement of the random
  Ramsey theorem for `K_(Δ + 1)` the edges of `G(Fin N, p)` usually have a `2`-coloring without
  monochromatic `(Δ + 1)`-cliques.
-/

public section

open MeasureTheory Real SimpleGraph unitInterval

namespace BddDegreeSizeRamseyViaContainers

/-- If `1 / C Δ t ≤ c'`, then `1 - exp (-p * n ^ 2 / C Δ t) ≤ 1 - exp (-c' * p * n ^ 2)`. -/
private lemma one_sub_exp_le_one_sub_exp {Δ t n : ℕ} {c' : ℝ} {p : I}
    (h : 1 / C Δ t ≤ c') : 1 - exp (-p * n ^ 2 / C Δ t) ≤ 1 - exp (-c' * p * n ^ 2) := by
  have := nonneg p
  rw [(by ring : -(p : ℝ) * n ^ 2 / C Δ t = -(1 / C Δ t * (p * n ^ 2))),
    (by ring : -c' * p * n ^ 2 = -(c' * (p * n ^ 2)))]
  gcongr

/-- If `C Δ t * n ≤ N` and `C' ≤ C Δ t`, then `⌈C' * n⌉₊ ≤ N`. -/
private lemma ceil_mul_le {Δ t n N : ℕ} {C' : ℝ} (hC : C' ≤ C Δ t) (hN : C Δ t * n ≤ N) :
    ⌈C' * n⌉₊ ≤ N := by
  apply Nat.ceil_le.2
  grw [hC]
  exact_mod_cast hN

/-- **Conlon's conjecture** (Theorem 1.2). Let `Δ ≥ 2`, `t ≥ 2` and `n : ℕ`. If `N ≥ C Δ t * n`
and `p ≥ C Δ t * N ^ (-2 / (Δ + 2))`, then, with probability at least
`1 - exp (-p * n ^ 2 / C Δ t)`, every coloring of the edges of the binomial random graph
`G(Fin N, p)` with `t` colors has a color class that contains a copy of every graph on `Fin n` with
maximum degree at most `Δ`. -/
theorem bin_random_graph_bdd_deg_partition_univ_thr_le {Δ t n N : ℕ} (hΔ : 2 ≤ Δ) (ht : 2 ≤ t)
    (hN : C Δ t * n ≤ N) {p : I} (hp : (C Δ t : ℝ) * N ^ (-2 / (Δ + 2) : ℝ) ≤ p) :
    1 - exp (-p * n ^ 2 / C Δ t) ≤ (G(Fin N, p)).real {G | ∀ χ : G.EdgeLabeling (Fin t),
      ∃ i, ∀ (H : SimpleGraph (Fin n)) [DecidableRel H.Adj],
        H.maxDegree ≤ Δ → H ⊑ χ.labelGraph i} := by
  grw [one_sub_exp_le_one_sub_exp (Universality.one_div_C_le_c (by omega))]
  apply SimpleGraph.one_sub_exp_le_binomialRandom_real_of_maxDegree_le hΔ ht
  · exact ceil_mul_le (Universality.C_le_C hΔ (by omega)) hN
  · grw [← hp, Universality.C_le_C hΔ (by omega)]

/-- **Extended Rödl–Ruciński** (Theorem 1.3). Let `Δ ≥ 2`, `t ≥ 2`, `θ ≥ 1` and `n ≥ 3`. If
`N ≥ C Δ t * n` and `p ≥ C Δ t * N ^ (-1 / θ) * log N ^ 3`, then, with probability at least
`1 - exp (-p * n ^ 2 / C Δ t)`, every coloring of the edges of the binomial random graph
`G(Fin N, p)` with `t` colors has a color class that contains a copy of every graph on `Fin n` with
maximum degree at most `Δ` and maximum 2-density at most `θ`. -/
theorem bin_random_graph_m₂_dens_bdd_deg_partition_univ_thr_le {Δ t n N : ℕ} {θ : ℝ}
    (hΔ : 2 ≤ Δ) (ht : 2 ≤ t) (hn : 3 ≤ n) (hθ : 1 ≤ θ) (hN : C Δ t * n ≤ N) {p : I}
    (hp : C Δ t * N ^ (-1 / θ) * log N ^ 3 ≤ p) :
    1 - exp (-p * n ^ 2 / C Δ t) ≤ (G(Fin N, p)).real
      {G | ∀ χ : G.EdgeLabeling (Fin t), ∃ i, ∀ (H : SimpleGraph (Fin n)) [DecidableRel H.Adj],
        H.maxDegree ≤ Δ ∧ H.m₂Density (by simpa) ≤ θ → H ⊑ χ.labelGraph i} := by
  grw [one_sub_exp_le_one_sub_exp (TwoDensity.one_div_C_le_c (by omega))]
  apply SimpleGraph.one_sub_exp_le_binomialRandom_real_of_m₂Density_le hΔ ht hn hθ
  · exact ceil_mul_le (TwoDensity.C_le_C hΔ (by omega)) hN
  · grw [← hp, TwoDensity.C_le_C hΔ (by omega)]

/-- The image of the complete graph on `Fin (Δ + 1)` under an embedding has maximum degree at most
`Δ`. -/
private lemma maxDegree_map_completeGraph_le {Δ n : ℕ} (e : Fin (Δ + 1) ↪ Fin n)
    [DecidableRel ((completeGraph (Fin (Δ + 1))).map e).Adj] :
    ((completeGraph (Fin (Δ + 1))).map e).maxDegree ≤ Δ := by
  apply SimpleGraph.maxDegree_le_of_forall_degree_le
  intro v
  by_cases hv : v ∈ Set.range e
  · obtain ⟨a, rfl⟩ := hv
    classical
    rw [SimpleGraph.degree_map_apply]
    simp
  · rw [← SimpleGraph.card_neighborFinset_eq_degree, Finset.card_eq_zero.2]
    · exact Nat.zero_le _
    ext w
    simp only [SimpleGraph.mem_neighborFinset, SimpleGraph.map_adj, Finset.notMem_empty,
      iff_false]
    rintro ⟨a, b, -, rfl, -⟩
    exact hv ⟨a, rfl⟩

/-- A graph containing a `(Δ + 1)`-clique colored `i` by `χ` has no `2`-coloring without
monochromatic `(Δ + 1)`-cliques whose colors, read in `Fin t`, are those of `χ`. -/
private lemma not_monoCliqueFree_of_isNClique_labelGraph {Δ t N : ℕ} (ht : 2 ≤ t)
    {G : SimpleGraph (Fin N)} {f : Sym2 (Fin N) → Fin 2} {i : Fin t} {s : Finset (Fin N)}
    (hs : (EdgeLabeling.labelGraph (fun e ↦ Fin.castLE ht (f e) : G.EdgeLabeling (Fin t))
      i).IsNClique (Δ + 1) s) : ¬ G.MonoCliqueFree (Δ + 1) f := by
  intro hf
  obtain ⟨x, hx, y, hy, hxy, hfxy⟩ := hf s (hs.mono (EdgeLabeling.labelGraph_le _))
    (if h : (i : ℕ) < 2 then ⟨i, h⟩ else 0)
  obtain ⟨_, hi⟩ := (EdgeLabeling.labelGraph_adj x y).1 (hs.isClique hx hy hxy)
  have hfi : (f s(x, y) : ℕ) = i := by simpa [Fin.ext_iff] using hi
  apply hfxy
  ext
  split <;> grind

/-- **The lower bound for Conlon's conjecture.** Let `Δ ≥ 2`, `t ≥ 2` and `n ≥ Δ + 1`. If
`p ≤ c Δ * N ^ (-2 / (Δ + 2))`, then, with probability at most `N ^ (-1 / (Δ + 2)) / c Δ`, every
coloring of the edges of the binomial random graph `G(Fin N, p)` with `t` colors has a color class
that contains a copy of every graph on `Fin n` with maximum degree at most `Δ`. -/
theorem le_bin_random_graph_bdd_deg_partition_univ_thr {Δ t n N : ℕ} (hΔ : 2 ≤ Δ) (ht : 2 ≤ t)
    (hn : Δ + 1 ≤ n) {p : I} (hp : p ≤ c Δ * N ^ (-2 / (Δ + 2) : ℝ)) :
    (G(Fin N, p)).real {G | ∀ χ : G.EdgeLabeling (Fin t), ∃ i, ∀ (H : SimpleGraph (Fin n))
      [DecidableRel H.Adj], H.maxDegree ≤ Δ → H ⊑ χ.labelGraph i} ≤
      N ^ (-1 / (Δ + 2) : ℝ) / c Δ := by
  classical
  refine (measureReal_mono ?_).trans (binomialRandom_real_not_exists_monoCliqueFree_le hΔ hp)
  rintro G hG ⟨f, hf⟩
  obtain ⟨i, hi⟩ := hG fun e ↦ Fin.castLE ht (f e)
  have hK := hi _ (maxDegree_map_completeGraph_le (Fin.castLEEmb hn))
  obtain ⟨s, hs⟩ : ∃ s, (EdgeLabeling.labelGraph (fun e ↦ Fin.castLE ht (f e) :
      G.EdgeLabeling (Fin t)) i).IsNClique (Δ + 1) s := by
    simpa [SimpleGraph.CliqueFree] using
      ((SimpleGraph.Embedding.map (Fin.castLEEmb hn) _).toCopy.isContained.trans hK).not_cliqueFree
  exact not_monoCliqueFree_of_isNClique_labelGraph ht hs hf

end BddDegreeSizeRamseyViaContainers
