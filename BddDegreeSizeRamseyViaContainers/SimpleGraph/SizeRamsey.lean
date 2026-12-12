/-
Copyright (c) 2026 Gabriel Dahia. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Gabriel Dahia
-/
module

public import Mathlib.Combinatorics.SimpleGraph.Coloring.EdgeLabeling
public import Mathlib.Combinatorics.SimpleGraph.Copy
public import Mathlib.Order.Lattice.Nat
public import Mathlib.Data.Set.Card
import Mathlib.Tactic.TypeStar

/-!
# Size-Ramsey numbers

A graph `G` arrows a graph `H` in `t` colors, written `G → (H)_t`, if every coloring of the edges
of `G` with `t` colors has a color class that contains a copy of `H`. The `t`-color size-Ramsey
number `r̂_t(H)` of `H` is the least number of edges of a graph that arrows `H` in `t` colors.

A coloring of the edges of `G` with `t` colors is a `SimpleGraph.EdgeLabeling G (Fin t)`, and its
color classes are the graphs `χ.labelGraph i`.

## Main definitions

* `SimpleGraph.Arrows G t H`: `G` arrows `H` in `t` colors.
* `SimpleGraph.sizeRamseyNumber H t`: the `t`-color size-Ramsey number of `H`.

## Main statements

* `SimpleGraph.Arrows.sizeRamseyNumber_le`: the size-Ramsey number of `H` is at most the number of
  edges of each graph on `Fin N` that arrows `H`.
-/

@[expose] public section

namespace SimpleGraph

variable {V W : Type*} {N t : ℕ}

/-- `G` arrows `H` in `t` colors, written `G → (H)_t`: every coloring of the edges of `G` with `t`
colors has a color class that contains a copy of `H`. -/
def Arrows (G : SimpleGraph V) (t : ℕ) (H : SimpleGraph W) : Prop :=
  ∀ χ : G.EdgeLabeling (Fin t), ∃ i, H ⊑ χ.labelGraph i

/-- The `t`-color size-Ramsey number `r̂_t(H)`: the least number of edges of a graph that arrows
`H` in `t` colors. The graphs range over the graphs on `Fin N` for every `N`, which up to
isomorphism are the finite graphs. It is `0` when no such graph exists. -/
noncomputable def sizeRamseyNumber (H : SimpleGraph W) (t : ℕ) : ℕ :=
  sInf {m | ∃ (N : ℕ) (G : SimpleGraph (Fin N)), G.edgeSet.ncard = m ∧ G.Arrows t H}

/-- The size-Ramsey number of `H` is at most the number of edges of each graph on `Fin N` that
arrows `H`. -/
theorem Arrows.sizeRamseyNumber_le {G : SimpleGraph (Fin N)} {H : SimpleGraph W}
    (h : G.Arrows t H) : H.sizeRamseyNumber t ≤ G.edgeSet.ncard :=
  Nat.sInf_le ⟨N, G, rfl, h⟩

end SimpleGraph
