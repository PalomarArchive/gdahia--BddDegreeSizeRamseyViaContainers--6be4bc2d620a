/-
Copyright (c) 2026 Gabriel Dahia. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Gabriel Dahia
-/
module

public import Mathlib.Combinatorics.SimpleGraph.Clique
import Mathlib.Tactic.Lemma
import Mathlib.Tactic.TypeStar

/-!
# Colorings without monochromatic cliques

A coloring `f : Sym2 V → κ` of the pairs of vertices of a graph `G` has no monochromatic `k`-clique
if every `k`-clique of `G` has two edges of different colors. Following Nenadov and Steger, a pair
`{x, y}` is closed in `G` if two `k`-cliques of `G` meet exactly in `{x, y}`, and open otherwise.

## Main definitions

* `SimpleGraph.MonoCliqueFree G k f`: no `k`-clique of `G` has all its edges of one color under
  `f`.
* `SimpleGraph.IsClosedPair G k x y`: two `k`-cliques of `G` meet exactly in `{x, y}`.
* `SimpleGraph.IsCliqueConnected G k`: any two `k`-cliques of `G` are joined by a chain of
  `k`-cliques of `G` in which consecutive cliques share at least two vertices.
-/

@[expose] public section

open Finset

namespace SimpleGraph

variable {V κ : Type*} {G H : SimpleGraph V} {k : ℕ} {f : Sym2 V → κ}

/-- The coloring `f` of the pairs of vertices has no monochromatic `k`-clique of `G`: every
`k`-clique of `G` has, for each color `i`, an edge whose color is not `i`. -/
def MonoCliqueFree (G : SimpleGraph V) (k : ℕ) (f : Sym2 V → κ) : Prop :=
  ∀ s, G.IsNClique k s → ∀ i, ∃ x ∈ s, ∃ y ∈ s, x ≠ y ∧ f s(x, y) ≠ i

lemma MonoCliqueFree.anti (hf : G.MonoCliqueFree k f) (hHG : H ≤ G) : H.MonoCliqueFree k f :=
  fun s hs ↦ hf s (hs.mono hHG)

variable [DecidableEq V] {x y : V}

/-- The pair `{x, y}` is closed in `G`: two `k`-cliques of `G` meet exactly in `{x, y}`. -/
def IsClosedPair (G : SimpleGraph V) (k : ℕ) (x y : V) : Prop :=
  ∃ s t, G.IsNClique k s ∧ G.IsNClique k t ∧ s ∩ t = {x, y}

lemma IsClosedPair.mono (h : G.IsClosedPair k x y) (hGH : G ≤ H) : H.IsClosedPair k x y := by
  obtain ⟨s, t, hs, ht, hst⟩ := h
  exact ⟨s, t, hs.mono hGH, ht.mono hGH, hst⟩

/-- Any two `k`-cliques of `G` are joined by a chain of `k`-cliques of `G` in which consecutive
cliques share at least two vertices, that is, an edge. -/
def IsCliqueConnected (G : SimpleGraph V) (k : ℕ) : Prop :=
  ∀ s t, G.IsNClique k s → G.IsNClique k t →
    Relation.ReflTransGen (fun a b ↦ G.IsNClique k a ∧ G.IsNClique k b ∧ 2 ≤ #(a ∩ b)) s t

end SimpleGraph
