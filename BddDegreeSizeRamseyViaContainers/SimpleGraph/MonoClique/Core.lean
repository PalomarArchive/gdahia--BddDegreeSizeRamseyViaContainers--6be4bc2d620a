/-
Copyright (c) 2026 Gabriel Dahia. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Gabriel Dahia
-/
module

public import BddDegreeSizeRamseyViaContainers.SimpleGraph.MonoClique.Basic
import Mathlib.Tactic.Lemma
import Mathlib.Tactic.TypeStar

/-!
# Reduction to graphs whose pairs are all closed

Section 3 of Nenadov and Steger. A coloring of `G - e` without monochromatic `k`-cliques extends
to `G` if the pair `e` is open in `G`: otherwise `e` would complete a red and a blue `k`-clique,
which meet exactly in `e`. Removing open edges one at a time therefore reduces the coloring of `G`
to the coloring of its subgraphs all of whose edges are closed. Such a subgraph splits into
classes of `k`-cliques joined by shared edges, which can be colored separately.

## Main statements

* `SimpleGraph.exists_monoCliqueFree_of_forall_isClosedPair`: for `2 ≤ k`, if every subgraph
  `H ≤ G` whose edges are all closed in `H` and whose `k`-cliques are connected has a
  `2`-coloring without monochromatic `k`-cliques, then so has `G`.
-/

public section

open Finset

namespace SimpleGraph

variable {V : Type*} [DecidableEq V] {G H : SimpleGraph V} {k : ℕ}

/-! ### Extension over an open pair -/

omit [DecidableEq V] in
/-- A `k`-clique of `G` that does not contain both `a` and `b` is a `k`-clique of `G` minus the
edge `s(a, b)`. -/
private lemma IsNClique.deleteEdges_pair {a b : V} {s : Finset V} (hs : G.IsNClique k s)
    (hab : ¬ (a ∈ s ∧ b ∈ s)) : (G.deleteEdges {s(a, b)}).IsNClique k s := by
  refine ⟨fun p hp q hq hpq ↦ deleteEdges_adj.2 ⟨hs.isClique hp hq hpq, fun he ↦ hab ?_⟩,
    hs.card_eq⟩
  simp only [Set.mem_singleton_iff, Sym2.eq_iff] at he
  grind

/-- If `f` has no monochromatic `k`-clique of `G` minus the edge `s(a, b)`, but recoloring
`s(a, b)` with `i` creates one in `G`, then some `k`-clique of `G` contains `a` and `b` and has
all its other pairs colored `i` by `f`. -/
private lemma exists_isNClique_of_not_monoCliqueFree_update {a b : V} (hab : a ≠ b)
    {f : Sym2 V → Fin 2} {i : Fin 2} (hf : (G.deleteEdges {s(a, b)}).MonoCliqueFree k f)
    (h : ¬ G.MonoCliqueFree k (Function.update f s(a, b) i)) :
    ∃ s, G.IsNClique k s ∧ a ∈ s ∧ b ∈ s ∧
      ∀ x ∈ s, ∀ y ∈ s, x ≠ y → s(x, y) ≠ s(a, b) → f s(x, y) = i := by
  simp only [MonoCliqueFree, not_forall, not_exists, not_and, not_not] at h
  obtain ⟨s, hs, j, hj⟩ := h
  have habs : a ∈ s ∧ b ∈ s := by
    by_contra habs
    obtain ⟨x, hx, y, hy, hxy, hfxy⟩ := hf s (hs.deleteEdges_pair habs) j
    refine hfxy ?_
    rw [← hj x hx y hy hxy, Function.update_of_ne]
    grind [Sym2.eq_iff]
  have hji : j = i := by rw [← hj a habs.1 b habs.2 hab, Function.update_self]
  refine ⟨s, hs, habs.1, habs.2, fun x hx y hy hxy hne ↦ ?_⟩
  rw [← hji, ← hj x hx y hy hxy, Function.update_of_ne hne]

/-- A coloring without monochromatic `k`-cliques of `G` minus an edge `s(a, b)` that is open in
`G` extends to a coloring without monochromatic `k`-cliques of `G`. -/
private lemma exists_monoCliqueFree_update {a b : V} (hab : G.Adj a b)
    (hG : ¬ G.IsClosedPair k a b) {f : Sym2 V → Fin 2}
    (hf : (G.deleteEdges {s(a, b)}).MonoCliqueFree k f) :
    ∃ i, G.MonoCliqueFree k (Function.update f s(a, b) i) := by
  by_contra! hcon
  obtain ⟨s, hs, has, hbs, hs'⟩ :=
    exists_isNClique_of_not_monoCliqueFree_update hab.ne hf (hcon 0)
  obtain ⟨t, ht, hat, hbt, ht'⟩ :=
    exists_isNClique_of_not_monoCliqueFree_update hab.ne hf (hcon 1)
  refine hG ⟨s, t, hs, ht, ?_⟩
  ext c
  simp only [mem_inter, mem_insert, mem_singleton]
  refine ⟨fun ⟨hcs, hct⟩ ↦ ?_, by rintro (rfl | rfl) <;> simp [*]⟩
  by_contra! hc
  have hne : s(a, c) ≠ s(a, b) := by grind [Sym2.eq_iff]
  have h0 := hs' a has c hcs (Ne.symm hc.1) hne
  have h1 := ht' a hat c hct (Ne.symm hc.1) hne
  simp [h0] at h1

/-! ### Graphs whose edges are all closed -/

/-- Two `k`-cliques of `H` sharing at least two vertices. -/
private def SharesPair (H : SimpleGraph V) (k : ℕ) (a b : Finset V) : Prop :=
  H.IsNClique k a ∧ H.IsNClique k b ∧ 2 ≤ #(a ∩ b)

/-- The edges of `H` inside the `k`-cliques of `H` reachable from `s₀` through `k`-cliques of `H`
sharing at least two vertices. -/
private def cliqueClass (H : SimpleGraph V) (k : ℕ) (s₀ : Finset V) : SimpleGraph V where
  Adj x y := H.Adj x y ∧ ∃ u, Relation.ReflTransGen (SharesPair H k) s₀ u ∧ x ∈ u ∧ y ∈ u
  symm := ⟨fun _ _ ⟨h, u, hu, hx, hy⟩ ↦ ⟨h.symm, u, hu, hy, hx⟩⟩
  loopless := ⟨fun _ h ↦ h.1.ne rfl⟩

variable {s₀ u : Finset V}

/-- Chains of `k`-cliques sharing at least two vertices can be reversed. -/
private lemma reflTransGen_sharesPair_symm {a b : Finset V}
    (h : Relation.ReflTransGen (SharesPair H k) a b) :
    Relation.ReflTransGen (SharesPair H k) b a := by
  induction h with
  | refl => rfl
  | tail _ hbc ih => exact ih.head ⟨hbc.2.1, hbc.1, by rw [inter_comm]; exact hbc.2.2⟩

/-- A set reachable from the `k`-clique `s₀` is a `k`-clique. -/
private lemma isNClique_of_reflTransGen (hs₀ : H.IsNClique k s₀)
    (hu : Relation.ReflTransGen (SharesPair H k) s₀ u) : H.IsNClique k u := by
  induction hu with
  | refl => exact hs₀
  | tail _ hab _ => exact hab.2.1

/-- The class of `s₀` is a subgraph of `H`. -/
private lemma cliqueClass_le : cliqueClass H k s₀ ≤ H := fun _ _ h ↦ h.1

/-- A `k`-clique of `H` containing an edge of the class of `s₀` is reachable from `s₀`. -/
private lemma reflTransGen_of_cliqueClass_adj (hs₀ : H.IsNClique k s₀) (hu : H.IsNClique k u)
    {x y : V} (hx : x ∈ u) (hy : y ∈ u) (hxy : (cliqueClass H k s₀).Adj x y) :
    Relation.ReflTransGen (SharesPair H k) s₀ u := by
  obtain ⟨hxy, t, ht, hxt, hyt⟩ := hxy
  refine ht.tail ⟨isNClique_of_reflTransGen hs₀ ht, hu, ?_⟩
  calc 2 = #{x, y} := (card_pair hxy.ne).symm
    _ ≤ #(t ∩ u) := card_le_card (by simp [insert_subset_iff, *])

/-- A `k`-clique of `H` reachable from `s₀` is a `k`-clique of the class of `s₀`. -/
private lemma isNClique_cliqueClass (hu : Relation.ReflTransGen (SharesPair H k) s₀ u)
    (hu' : H.IsNClique k u) : (cliqueClass H k s₀).IsNClique k u :=
  ⟨fun _ hp _ hq hpq ↦ ⟨hu'.isClique hp hq hpq, u, hu, hp, hq⟩, hu'.card_eq⟩

/-- For `2 ≤ k`, the `k`-cliques of the class of `s₀` are the sets reachable from `s₀`. -/
private lemma isNClique_cliqueClass_iff (hk : 2 ≤ k) (hs₀ : H.IsNClique k s₀) :
    (cliqueClass H k s₀).IsNClique k u ↔ Relation.ReflTransGen (SharesPair H k) s₀ u := by
  refine ⟨fun hu ↦ ?_, fun hu ↦ isNClique_cliqueClass hu (isNClique_of_reflTransGen hs₀ hu)⟩
  obtain ⟨x, hx, y, hy, hxy⟩ := one_lt_card.1 (by rw [hu.card_eq]; omega)
  exact reflTransGen_of_cliqueClass_adj hs₀ (hu.mono cliqueClass_le) hx hy
    (hu.isClique hx hy hxy)

/-- A `k`-clique of `H` not reachable from `s₀` is a `k`-clique of `H` minus the class of
`s₀`. -/
private lemma isNClique_sdiff_cliqueClass (hs₀ : H.IsNClique k s₀) (hu : H.IsNClique k u)
    (hu' : ¬ Relation.ReflTransGen (SharesPair H k) s₀ u) :
    (H \ cliqueClass H k s₀).IsNClique k u :=
  ⟨fun _ hp _ hq hpq ↦ (sdiff_adj _ _ _ _).2
    ⟨hu.isClique hp hq hpq, fun h ↦ hu' (reflTransGen_of_cliqueClass_adj hs₀ hu hp hq h)⟩,
    hu.card_eq⟩

/-- If all edges of `H` are closed in `H`, then all edges of the class of `s₀` are closed in it. -/
private lemma cliqueClass_isClosedPair (hs₀ : H.IsNClique k s₀)
    (hH : ∀ x y, H.Adj x y → H.IsClosedPair k x y) {x y : V}
    (hxy : (cliqueClass H k s₀).Adj x y) : (cliqueClass H k s₀).IsClosedPair k x y := by
  obtain ⟨s, t, hs, ht, hst⟩ := hH x y hxy.1
  have hx : x ∈ s ∩ t := by simp [hst]
  have hy : y ∈ s ∩ t := by simp [hst]
  rw [mem_inter] at hx hy
  exact ⟨s, t, isNClique_cliqueClass (reflTransGen_of_cliqueClass_adj hs₀ hs hx.1 hy.1 hxy) hs,
    isNClique_cliqueClass (reflTransGen_of_cliqueClass_adj hs₀ ht hx.2 hy.2 hxy) ht, hst⟩

/-- If all edges of `H` are closed in `H`, then all edges of `H` minus the class of `s₀` are
closed in it. -/
private lemma sdiff_cliqueClass_isClosedPair (hs₀ : H.IsNClique k s₀)
    (hH : ∀ x y, H.Adj x y → H.IsClosedPair k x y) {x y : V}
    (hxy : (H \ cliqueClass H k s₀).Adj x y) : (H \ cliqueClass H k s₀).IsClosedPair k x y := by
  rw [sdiff_adj] at hxy
  obtain ⟨s, t, hs, ht, hst⟩ := hH x y hxy.1
  have hx : x ∈ s ∩ t := by simp [hst]
  have hy : y ∈ s ∩ t := by simp [hst]
  rw [mem_inter] at hx hy
  exact ⟨s, t, isNClique_sdiff_cliqueClass hs₀ hs fun h ↦ hxy.2 ⟨hxy.1, s, h, hx.1, hy.1⟩,
    isNClique_sdiff_cliqueClass hs₀ ht fun h ↦ hxy.2 ⟨hxy.1, t, h, hx.2, hy.2⟩, hst⟩

/-- For `2 ≤ k`, the `k`-cliques of the class of `s₀` are connected. -/
private lemma cliqueClass_isCliqueConnected (hk : 2 ≤ k) (hs₀ : H.IsNClique k s₀) :
    (cliqueClass H k s₀).IsCliqueConnected k := by
  have key : ∀ u, Relation.ReflTransGen (SharesPair H k) s₀ u →
      Relation.ReflTransGen (SharesPair (cliqueClass H k s₀) k) s₀ u := by
    intro u hu
    induction hu with
    | refl => rfl
    | tail ha hab ih =>
      exact ih.tail ⟨isNClique_cliqueClass ha hab.1,
        isNClique_cliqueClass (ha.tail hab) hab.2.1, hab.2.2⟩
  intro u v hu hv
  exact (reflTransGen_sharesPair_symm (key u ((isNClique_cliqueClass_iff hk hs₀).1 hu))).trans
    (key v ((isNClique_cliqueClass_iff hk hs₀).1 hv))

variable [Finite V]

/-- If `2 ≤ k` and every subgraph of `G` whose edges are all closed and whose `k`-cliques are
connected has a coloring without monochromatic `k`-cliques, then so has every subgraph of `G`
whose edges are all closed. -/
private lemma exists_monoCliqueFree_of_forall_adj_isClosedPair (hk : 2 ≤ k)
    (h : ∀ H ≤ G, (∀ x y, H.Adj x y → H.IsClosedPair k x y) → H.IsCliqueConnected k →
      ∃ f : Sym2 V → Fin 2, H.MonoCliqueFree k f) :
    ∀ H ≤ G, (∀ x y, H.Adj x y → H.IsClosedPair k x y) →
      ∃ f : Sym2 V → Fin 2, H.MonoCliqueFree k f := by
  intro H
  induction H using WellFoundedLT.induction with
  | _ H ih =>
  intro hHG hH
  by_cases hE : ∃ x y, H.Adj x y
  swap
  · refine ⟨0, fun s hs _ ↦ ?_⟩
    obtain ⟨x, hx, y, hy, hxy⟩ := one_lt_card.1 (by rw [hs.card_eq]; omega)
    exact absurd ⟨x, y, hs.isClique hx hy hxy⟩ hE
  obtain ⟨x, y, hxy⟩ := hE
  obtain ⟨s₀, t, hs₀, -, hst⟩ := hH x y hxy
  have hx : x ∈ s₀ ∩ t := by simp [hst]
  have hy : y ∈ s₀ ∩ t := by simp [hst]
  obtain ⟨fC, hfC⟩ := h _ (cliqueClass_le.trans hHG)
    (fun _ _ ↦ cliqueClass_isClosedPair hs₀ hH) (cliqueClass_isCliqueConnected hk hs₀)
  have hlt : H \ cliqueClass H k s₀ < H := by
    refine lt_of_le_of_ne sdiff_le fun he ↦ ?_
    have hD : (H \ cliqueClass H k s₀).Adj x y := by rw [he]; exact hxy
    exact ((sdiff_adj _ _ _ _).1 hD).2
      ⟨hxy, s₀, .refl, (mem_inter.1 hx).1, (mem_inter.1 hy).1⟩
  obtain ⟨fD, hfD⟩ := ih _ hlt (sdiff_le.trans hHG)
    (fun _ _ ↦ sdiff_cliqueClass_isClosedPair hs₀ hH)
  classical
  refine ⟨fun e ↦ if e ∈ (cliqueClass H k s₀).edgeSet then fC e else fD e, fun u hu i ↦ ?_⟩
  by_cases hR : Relation.ReflTransGen (SharesPair H k) s₀ u
  · obtain ⟨p, hp, q, hq, hpq, hf⟩ := hfC u (isNClique_cliqueClass hR hu) i
    have hC : s(p, q) ∈ (cliqueClass H k s₀).edgeSet := ⟨hu.isClique hp hq hpq, u, hR, hp, hq⟩
    exact ⟨p, hp, q, hq, hpq, by simpa only [hC, ↓reduceIte] using hf⟩
  · obtain ⟨p, hp, q, hq, hpq, hf⟩ := hfD u (isNClique_sdiff_cliqueClass hs₀ hu hR) i
    have hC : s(p, q) ∉ (cliqueClass H k s₀).edgeSet :=
      fun h ↦ hR (reflTransGen_of_cliqueClass_adj hs₀ hu hp hq h)
    exact ⟨p, hp, q, hq, hpq, by simpa only [hC, ↓reduceIte] using hf⟩

/-! ### Reduction -/

/-- If `2 ≤ k` and every subgraph `H ≤ G` whose edges are all closed in `H` and whose
`k`-cliques are connected has a `2`-coloring without monochromatic `k`-cliques, then so has `G`.
The hypothesis `2 ≤ k` is needed: for `k = 1` every graph on at least two vertices has two
`1`-cliques that are not connected, while no coloring avoids monochromatic `1`-cliques. -/
theorem exists_monoCliqueFree_of_forall_isClosedPair (hk : 2 ≤ k)
    (h : ∀ H ≤ G, (∀ x y, H.Adj x y → H.IsClosedPair k x y) → H.IsCliqueConnected k →
      ∃ f : Sym2 V → Fin 2, H.MonoCliqueFree k f) :
    ∃ f : Sym2 V → Fin 2, G.MonoCliqueFree k f := by
  induction G using WellFoundedLT.induction with
  | _ G ih =>
  by_cases hG : ∀ x y, G.Adj x y → G.IsClosedPair k x y
  · exact exists_monoCliqueFree_of_forall_adj_isClosedPair hk h G le_rfl hG
  push Not at hG
  obtain ⟨a, b, hab, hopen⟩ := hG
  have hlt : G.deleteEdges {s(a, b)} < G := by
    refine lt_of_le_of_ne (deleteEdges_le _) fun he ↦ ?_
    have hD : (G.deleteEdges {s(a, b)}).Adj a b := by rw [he]; exact hab
    simp at hD
  obtain ⟨f, hf⟩ := ih _ hlt fun H hH ↦ h H (hH.trans hlt.le)
  exact ⟨_, (exists_monoCliqueFree_update hab hopen hf).choose_spec⟩

end SimpleGraph
