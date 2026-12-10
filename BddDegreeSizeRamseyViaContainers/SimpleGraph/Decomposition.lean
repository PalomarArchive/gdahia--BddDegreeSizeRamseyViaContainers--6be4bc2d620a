/-
Copyright (c) 2026 Gabriel Dahia. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Gabriel Dahia
-/
module

public import Mathlib.Combinatorics.SimpleGraph.Clique
public import Mathlib.Basic.Real.Basic
import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected
import Mathlib.Combinatorics.SimpleGraph.DegreeSum
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Lemma
import Mathlib.Tactic.Linarith.Frontend
import Mathlib.Tactic.NormNum.Abs
import Mathlib.Tactic.NormNum.DivMod
import Mathlib.Tactic.NormNum.OfScientific
import Mathlib.Tactic.Positivity.Finset
import Mathlib.Tactic.Rify
import Mathlib.Tactic.TypeStar

/-!
# Splitting off small regular components

Let `H` be a graph on `α` and let `R` be the union of the connected components of `H` that are
`Δ`-regular and have at most `k + 1` vertices. If `H` has no copy in a graph `G` on `V`, then
either `H` restricted to the complement of `R` has no copy in `G`, or `G` has no `(k + 1)`-clique
inside some set `U` with `#U ≥ card V - card α` (Lemma 5.2 of the paper). The rest of `H` has
small maximum 2-density (Observations 5.1 and 6.3 of the paper).

## Main definitions

* `SimpleGraph.smallRegularPart H Δ k`: the vertices of the components of `H` that are
  `Δ`-regular and have at most `k + 1` vertices.
* `SimpleGraph.restrict G U`: the graph on `V` with the edges of `G` inside `U`.

## Main statements

* `SimpleGraph.free_induce_compl_or_exists_cliqueFree_restrict`: Lemma 5.2 of the paper.
* `SimpleGraph.card_filter_mem_edgeSet_induce_compl_le`: Observation 5.1 of the paper.
* `SimpleGraph.card_filter_mem_edgeSet_induce_compl_le_of_three_le`: Observation 6.3 of the
  paper.
-/

public section

open Finset

namespace SimpleGraph

variable {α V : Type*} [Fintype α]

/-- The vertices of the connected components of `H` that are `Δ`-regular and have at most `k + 1`
vertices. -/
noncomputable def smallRegularPart (H : SimpleGraph α) [DecidableRel H.Adj] (Δ k : ℕ) :
    Finset α := by
  classical
  exact {v | (∀ w, H.Reachable v w → H.degree w = Δ) ∧ #{w | H.Reachable v w} ≤ k + 1}

/-- The graph on `V` with the edges of `G` between vertices of `U`. -/
def restrict (G : SimpleGraph V) (U : Set V) : SimpleGraph V where
  Adj x y := G.Adj x y ∧ x ∈ U ∧ y ∈ U
  symm := ⟨fun _ _ ⟨h, hx, hy⟩ ↦ ⟨h.symm, hy, hx⟩⟩
  loopless := ⟨fun _ ⟨h, _⟩ ↦ h.ne rfl⟩

@[simp]
lemma restrict_adj {G : SimpleGraph V} {U : Set V} {x y : V} :
    (G.restrict U).Adj x y ↔ G.Adj x y ∧ x ∈ U ∧ y ∈ U :=
  Iff.rfl

/-- The vertices of a clique of at least two vertices in `G.restrict U` lie in `U`. -/
private lemma mem_of_mem_isNClique_restrict {G : SimpleGraph V} {U : Set V} {K : Finset V}
    {n : ℕ} (hn : 2 ≤ n) (hK : (G.restrict U).IsNClique n K) {z : V} (hz : z ∈ K) : z ∈ U := by
  obtain ⟨z', hz', hne⟩ := exists_mem_ne (hK.card_eq ▸ hn) z
  obtain ⟨-, h, -⟩ := hK.isClique hz hz' hne.symm
  exact h

variable {H : SimpleGraph α} [DecidableRel H.Adj] {Δ k : ℕ}

/-- A vertex lies in the small regular part if and only if every vertex of its component has
degree `Δ` and its component has at most `k + 1` vertices. -/
private lemma mem_smallRegularPart {x : α} :
    x ∈ H.smallRegularPart Δ k ↔
      (∀ w, H.Reachable x w → H.degree w = Δ) ∧ ∃ C : Finset α,
        (∀ w, H.Reachable x w ↔ w ∈ C) ∧ #C ≤ k + 1 := by
  classical
  simp only [smallRegularPart, mem_filter, mem_univ, true_and]
  apply and_congr_right
  intro
  refine ⟨fun h ↦ ⟨_, fun w ↦ by simp, h⟩, ?_⟩
  rintro ⟨C, hC, hCk⟩
  simpa [hC] using hCk

omit [Fintype α] [DecidableRel H.Adj] in
/-- A set closed under adjacency is closed under reachability. -/
private lemma mem_of_reachable {t : Finset α} (ht : ∀ x ∈ t, ∀ y, H.Adj x y → y ∈ t)
    {x y : α} (hx : x ∈ t) (hxy : H.Reachable x y) : y ∈ t := by
  obtain ⟨p⟩ := hxy
  induction p with
  | nil => exact hx
  | cons h _ ih => exact ih (ht _ hx _ h)

/-- The small regular part is closed under adjacency. -/
private lemma mem_smallRegularPart_of_adj {x y : α} (hy : y ∈ H.smallRegularPart Δ k)
    (hxy : H.Adj x y) : x ∈ H.smallRegularPart Δ k := by
  have h (w : α) : H.Reachable x w ↔ H.Reachable y w :=
    ⟨hxy.symm.reachable.trans, hxy.reachable.trans⟩
  simpa [mem_smallRegularPart, h] using hy

/-- The inductive step of Lemma 5.2: a map that embeds `H` on a set `S` closed under adjacency,
whose complement lies in the small regular part, extends component by component. -/
private lemma exists_cliqueFree_restrict_of_injOn [Fintype V] [Nonempty V] {G : SimpleGraph V}
    (hk : 1 ≤ k) (hHG : H.Free G) (S : Finset α) (hS : ∀ x ∈ S, ∀ y, H.Adj x y → y ∈ S)
    (hSR : ∀ x ∉ S, x ∈ H.smallRegularPart Δ k) (φ : α → V) (hφ : Set.InjOn φ S)
    (hφG : ∀ x ∈ S, ∀ y ∈ S, H.Adj x y → G.Adj (φ x) (φ y)) :
    ∃ U : Finset V, Fintype.card V ≤ #U + Fintype.card α ∧
      (G.restrict U).CliqueFree (k + 1) := by
  classical
  by_cases hU : (G.restrict ↑(S.image φ)ᶜ).CliqueFree (k + 1)
  · refine ⟨(S.image φ)ᶜ, ?_, hU⟩
    grind [card_compl, card_image_le (s := S) (f := φ), card_le_univ S,
      card_le_univ (S.image φ)]
  obtain ⟨x, hx⟩ : ∃ x, x ∉ S := by
    by_contra! h
    exact hHG ⟨⟨⟨φ, hφG _ (h _) _ (h _)⟩, fun a b hab ↦ hφ (h a) (h b) hab⟩⟩
  obtain ⟨K, hK⟩ := not_forall_not.1 hU
  have hKU (z : V) (hz : z ∈ K) : z ∉ S.image φ := by
    simpa using mem_of_mem_isNClique_restrict (by grind) hK hz
  obtain ⟨-, C, hC, hCk⟩ := mem_smallRegularPart.1 (hSR x hx)
  obtain ⟨f, hfK, hf⟩ := C.finite_toSet.exists_injOn_of_encard_le (t := (K : Set V))
    (by simpa [hK.card_eq] using (Nat.cast_le (α := ℕ∞)).2 hCk)
  have hCS (w : α) (hw : w ∈ C) : w ∉ S := fun hwS ↦
    hx (mem_of_reachable hS hwS ((hC w).2 hw).symm)
  refine exists_cliqueFree_restrict_of_injOn hk hHG (S ∪ C) ?_ (fun y hy ↦ hSR y (by grind))
    (C.piecewise f φ) ?_ ?_
  · intro a ha b hab
    grind [Adj.reachable, Reachable.trans]
  · intro a ha b hb hab
    grind [piecewise_eq_of_mem, piecewise_eq_of_notMem, mem_image_of_mem, Set.InjOn, Set.MapsTo]
  · intro a ha b hb hab
    rcases mem_union.1 ha with ha | ha
    · grind [piecewise_eq_of_notMem]
    · have hb : b ∈ C := (hC b).1 (((hC a).2 ha).trans hab.reachable)
      rw [piecewise_eq_of_mem _ _ _ ha, piecewise_eq_of_mem _ _ _ hb]
      obtain ⟨h, -⟩ := hK.isClique (hfK ha) (hfK hb) ((hf.ne_iff ha hb).2 hab.ne)
      exact h
termination_by Fintype.card α - #S
decreasing_by
  classical
  grind [card_le_univ (S ∪ C), card_lt_card ((ssubset_iff_of_subset subset_union_left).2
    ⟨x, mem_union_right _ ((hC x).1 .rfl), hx⟩)]

/-- **Lemma 5.2.** If `H` has no copy in `G`, then either the restriction of `H` to the complement
of its small regular part has no copy in `G`, or `G` restricted to some set `U` of at least
`card V - card α` vertices has no `(k + 1)`-clique. -/
lemma free_induce_compl_or_exists_cliqueFree_restrict [Fintype V] {G : SimpleGraph V} (Δ k : ℕ)
    (hk : 1 ≤ k) (hHG : H.Free G) :
    (H.induce ((H.smallRegularPart Δ k)ᶜ : Set α)).Free G ∨
      ∃ U : Finset V, Fintype.card V ≤ #U + Fintype.card α ∧
        (G.restrict U).CliqueFree (k + 1) := by
  classical
  rw [or_iff_not_imp_left]
  intro hf
  obtain ⟨f⟩ := not_not.1 hf
  cases isEmpty_or_nonempty V
  · exact ⟨∅, by simp, cliqueFree_of_card_lt (by simp)⟩
  refine exists_cliqueFree_restrict_of_injOn (Δ := Δ) hk hHG (H.smallRegularPart Δ k)ᶜ ?_ (by simp)
    (fun x ↦ if hx : x ∈ H.smallRegularPart Δ k then Classical.arbitrary V else f ⟨x, hx⟩)
    ?_ ?_
  · intro x hx y hxy
    grind [mem_compl, mem_smallRegularPart_of_adj]
  · intro x hx y hy h
    simp only [coe_compl, Set.mem_compl_iff, mem_coe] at hx hy
    exact congrArg Subtype.val (f.injective (by simpa [hx, hy] using h))
  · intro x hx y hy hxy
    rw [mem_compl] at hx hy
    simp only [hx, hy, ↓reduceDIte]
    exact f.toHom.map_adj hxy

omit [Fintype α] in
/-- The edges inside `t` are the edges of the graph that `H` induces on `t`. -/
private lemma card_filter_mem_edgeSet_eq_card_edgeFinset_induce [Finite α] (t : Finset α) :
    #{e ∈ t.sym2 | e ∈ H.edgeSet} = #(H.induce (t : Set α)).edgeFinset := by
  classical
  have := Fintype.ofFinite α
  rw [← card_map (Function.Embedding.subtype (· ∈ (t : Set α))).sym2Map]
  convert congrArg card (map_edgeFinset_induce (G := H) (s := (t : Set α))).symm using 3 <;>
    ext <;> simp [and_comm]

/-- Twice the number of edges inside `t` is the sum over `t` of the degrees inside `t`. -/
private lemma two_mul_card_filter_mem_edgeSet [DecidableEq α] (t : Finset α) :
    2 * #{e ∈ t.sym2 | e ∈ H.edgeSet} = ∑ x ∈ t, #(H.neighborFinset x ∩ t) := by
  rw [card_filter_mem_edgeSet_eq_card_edgeFinset_induce, ← sum_degrees_eq_twice_card_edges,
    sum_subtype t (p := (· ∈ (t : Set α))) fun _ ↦ Iff.rfl]
  congr with x
  rw [← card_neighborFinset_eq_degree, ← card_map (Function.Embedding.subtype _)]
  convert congrArg card (map_neighborFinset_induce (G := H) (s := (t : Set α)) x) using 3 <;>
    ext <;> simp

/-- If `H` has maximum degree at most `Δ`, then every vertex has at most `Δ` neighbors in `t`. -/
private lemma card_neighborFinset_inter_le [DecidableEq α] (hH : ∀ x, H.degree x ≤ Δ) (x : α)
    (t : Finset α) : #(H.neighborFinset x ∩ t) ≤ Δ := by
  grw [card_le_card inter_subset_left, card_neighborFinset_eq_degree, hH]

omit [Fintype α] in
/-- Twice the number of edges inside `t` is less than `#t * #t` by at least `#t`. -/
private lemma two_mul_card_filter_mem_edgeSet_add_card_le [Finite α] (t : Finset α) :
    2 * #{e ∈ t.sym2 | e ∈ H.edgeSet} + #t ≤ #t * #t := by
  classical
  have := Fintype.ofFinite α
  rw [two_mul_card_filter_mem_edgeSet, card_eq_sum_ones t, ← sum_add_distrib, ← card_eq_sum_ones,
    ← smul_eq_mul]
  apply sum_le_card_nsmul
  intro x hx
  exact card_lt_card ((ssubset_iff_of_subset inter_subset_right).2 ⟨x, hx, by simp⟩)

/-- If `H` has maximum degree at most `Δ`, then twice the number of edges inside `t` is at most
`Δ * #t`. -/
private lemma two_mul_card_filter_mem_edgeSet_le (hH : ∀ x, H.degree x ≤ Δ) (t : Finset α) :
    2 * #{e ∈ t.sym2 | e ∈ H.edgeSet} ≤ Δ * #t := by
  classical
  rw [two_mul_card_filter_mem_edgeSet, mul_comm, ← smul_eq_mul]
  apply sum_le_card_nsmul
  intro x _
  exact card_neighborFinset_inter_le hH x t

/-- A set `t` of at most `k + 1` vertices spanning `Δ * #t / 2` edges lies in the small regular
part. -/
private lemma subset_smallRegularPart_of_two_mul_card_filter_mem_edgeSet_eq
    (hH : ∀ x, H.degree x ≤ Δ) {t : Finset α} (ht : #t ≤ k + 1)
    (h : 2 * #{e ∈ t.sym2 | e ∈ H.edgeSet} = Δ * #t) : t ⊆ H.smallRegularPart Δ k := by
  classical
  rw [two_mul_card_filter_mem_edgeSet, mul_comm, ← smul_eq_mul, ← sum_const,
    sum_eq_sum_iff_of_le fun x _ ↦ card_neighborFinset_inter_le hH x t] at h
  have hN (x : α) (hx : x ∈ t) : H.neighborFinset x ⊆ t := inter_eq_left.1 <|
    eq_of_subset_of_card_le inter_subset_left (by grw [card_neighborFinset_eq_degree, hH, h x hx])
  have ht' (x : α) (hx : x ∈ t) (y : α) (hxy : H.Adj x y) : y ∈ t := hN x hx (by simpa)
  intro x hx
  rw [mem_smallRegularPart]
  refine ⟨?_, ({w | H.Reachable x w} : Finset α), by simp, ?_⟩
  · intro w hw
    have hwt := mem_of_reachable ht' hx hw
    simpa [inter_eq_left.2 (hN w hwt)] using h w hwt
  · grw [← ht]
    exact card_le_card fun w hw ↦ mem_of_reachable ht' hx (by simpa using hw)

/-- A nonempty set `t` of at most `k + 1` vertices outside the small regular part spans fewer than
`Δ * #t / 2` edges. -/
private lemma two_mul_card_filter_mem_edgeSet_lt (hH : ∀ x, H.degree x ≤ Δ) {t : Finset α}
    (ht : t.Nonempty) (htk : #t ≤ k + 1) (htR : Disjoint t (H.smallRegularPart Δ k)) :
    2 * #{e ∈ t.sym2 | e ∈ H.edgeSet} < Δ * #t := by
  refine (two_mul_card_filter_mem_edgeSet_le hH t).lt_of_ne ?_
  intro h
  obtain ⟨x, hx⟩ := ht
  exact Finset.disjoint_left.1 htR hx
    (subset_smallRegularPart_of_two_mul_card_filter_mem_edgeSet_eq hH htk h hx)

omit [Fintype α] in
/-- The edges of an induced graph inside `s` are the edges inside the image of `s`. -/
private lemma card_filter_mem_edgeSet_induce (B : Set α) (s : Finset B) :
    #{e ∈ s.sym2 | e ∈ (H.induce B).edgeSet} =
      #{e ∈ (s.map (Function.Embedding.subtype _)).sym2 | e ∈ H.edgeSet} := by
  rw [sym2_map, filter_map, card_map]
  congr 1
  apply filter_congr
  intro e _
  induction e using Sym2.ind
  simp

omit [Fintype α] in
/-- A set of vertices outside `R`, viewed as a set of vertices of `α`, is disjoint from `R`. -/
private lemma disjoint_map_subtype {R : Finset α} (s : Finset ↥(R : Set α)ᶜ) :
    Disjoint (s.map (Function.Embedding.subtype _)) R := by
  simp +contextual [Finset.disjoint_left]

omit [Fintype α] [DecidableRel H.Adj] in
/-- The arithmetic of Observation 5.1: if `Δ ≥ 2`, `v ≥ 3`, `2 * e + v ≤ v * v`,
`2 * e ≤ Δ * v`, and `2 * e < Δ * v` with `v = Δ + 1`, then
`e ≤ ((Δ + 2) / 2 - 1 / Δ) * (v - 2) + 1`. -/
private lemma le_mul_sub_two_add_one_of_two_le {e v : ℕ} (hΔ : 2 ≤ Δ) (hv : 3 ≤ v)
    (h₁ : 2 * e + v ≤ v * v) (h₂ : 2 * e ≤ Δ * v) (h₃ : v = Δ + 1 → 2 * e + 2 ≤ Δ * v) :
    e ≤ ((Δ + 2) / 2 - 1 / Δ : ℝ) * (v - 2) + 1 := by
  rify at hΔ hv
  have key : 2 * Δ * e ≤ (Δ ^ 2 + 2 * Δ - 2 : ℝ) * (v - 2) + 2 * Δ := by
    obtain hvΔ | rfl | hvΔ : v ≤ Δ ∨ v = Δ + 1 ∨ Δ + 2 ≤ v := by grind
    · rify at h₁ hvΔ
      nlinarith [mul_nonneg (by linarith : (0 : ℝ) ≤ Δ) (by linarith : (0 : ℝ) ≤ v * v - v - 2 * e),
        mul_nonneg (mul_nonneg (by linarith : (0 : ℝ) ≤ v - 2) (by linarith : (0 : ℝ) ≤ Δ))
          (by linarith : (0 : ℝ) ≤ Δ - v),
        mul_nonneg (by linarith : (0 : ℝ) ≤ v - 2) (by linarith : (0 : ℝ) ≤ Δ - 2)]
    · have h₃' : (2 * e + 2 : ℝ) ≤ Δ * (Δ + 1) := by exact_mod_cast h₃ rfl
      push_cast
      nlinarith [mul_nonneg (by linarith : (0 : ℝ) ≤ Δ)
        (by linarith : (0 : ℝ) ≤ Δ * (Δ + 1) - 2 * e - 2)]
    · rify at h₂ hvΔ
      nlinarith [mul_nonneg (by linarith : (0 : ℝ) ≤ Δ) (by linarith : (0 : ℝ) ≤ Δ * v - 2 * e),
        mul_nonneg (by linarith : (0 : ℝ) ≤ Δ - 1) (by linarith : (0 : ℝ) ≤ v - Δ - 2)]
  rw [(by field_simp : ((Δ + 2) / 2 - 1 / Δ : ℝ) = (Δ ^ 2 + 2 * Δ - 2) / (2 * Δ)),
    div_mul_eq_mul_div, div_add_one (by positivity), le_div_iff₀ (by positivity)]
  linarith

omit [Fintype α] [DecidableRel H.Adj] in
/-- The arithmetic of Observation 6.3: if `Δ ≥ 3`, `v ≥ 3`, `2 * e + v ≤ v * v`,
`2 * e ≤ Δ * v`, and `2 * e < Δ * v` with `v ∈ {Δ + 1, Δ + 2}`, then
`e ≤ (Δ ^ 2 + Δ - 4) / (2 * (Δ - 1)) * (v - 2) + 1`. -/
private lemma le_mul_sub_two_add_one_of_three_le {e v : ℕ} (hΔ : 3 ≤ Δ) (hv : 3 ≤ v)
    (h₁ : 2 * e + v ≤ v * v) (h₂ : 2 * e ≤ Δ * v) (h₃ : v = Δ + 1 → 2 * e + 2 ≤ Δ * v)
    (h₄ : v = Δ + 2 → 2 * e + 1 ≤ Δ * v) :
    e ≤ ((Δ ^ 2 + Δ - 4) / (2 * (Δ - 1)) : ℝ) * (v - 2) + 1 := by
  rify at hΔ hv
  have key : 2 * (Δ - 1) * e ≤ (Δ ^ 2 + Δ - 4 : ℝ) * (v - 2) + 2 * (Δ - 1) := by
    obtain hvΔ | rfl | rfl | hvΔ : v ≤ Δ ∨ v = Δ + 1 ∨ v = Δ + 2 ∨ Δ + 3 ≤ v := by grind
    · rify at h₁ hvΔ
      nlinarith [mul_nonneg (by linarith : (0 : ℝ) ≤ Δ - 1)
          (by linarith : (0 : ℝ) ≤ v * v - v - 2 * e),
        mul_nonneg (mul_nonneg (by linarith : (0 : ℝ) ≤ v - 2) (by linarith : (0 : ℝ) ≤ Δ - 1))
          (by linarith : (0 : ℝ) ≤ Δ - v),
        mul_nonneg (by linarith : (0 : ℝ) ≤ v - 2) (by linarith : (0 : ℝ) ≤ Δ - 3)]
    · have h₃' : (2 * e + 2 : ℝ) ≤ Δ * (Δ + 1) := by exact_mod_cast h₃ rfl
      push_cast
      nlinarith [mul_nonneg (by linarith : (0 : ℝ) ≤ Δ - 1)
        (by linarith : (0 : ℝ) ≤ Δ * (Δ + 1) - 2 * e - 2)]
    · have h₄' : (2 * e + 1 : ℝ) ≤ Δ * (Δ + 2) := by exact_mod_cast h₄ rfl
      push_cast
      nlinarith [mul_nonneg (by linarith : (0 : ℝ) ≤ Δ - 1)
        (by linarith : (0 : ℝ) ≤ Δ * (Δ + 2) - 2 * e - 1)]
    · rify at h₂ hvΔ
      nlinarith [mul_nonneg (by linarith : (0 : ℝ) ≤ Δ - 1)
          (by linarith : (0 : ℝ) ≤ Δ * v - 2 * e),
        mul_nonneg (by linarith : (0 : ℝ) ≤ Δ - 2) (by linarith : (0 : ℝ) ≤ v - Δ - 3)]
  rw [div_mul_eq_mul_div, div_add_one (by nlinarith), le_div_iff₀ (by nlinarith)]
  linarith

/-- **Observation 5.1.** Let `Δ ≥ 2` and let `H` have maximum degree at most `Δ`. Outside the
`K_(Δ + 1)` components of `H`, every set `s` of at least three vertices spans at most
`((Δ + 2) / 2 - 1 / Δ) * (#s - 2) + 1` edges. -/
lemma card_filter_mem_edgeSet_induce_compl_le (hΔ : 2 ≤ Δ) (hH : ∀ x, H.degree x ≤ Δ)
    (s : Finset ↥((H.smallRegularPart Δ Δ)ᶜ : Set α)) (hs : 3 ≤ #s) :
    #{e ∈ s.sym2 | e ∈ (H.induce ((H.smallRegularPart Δ Δ)ᶜ : Set α)).edgeSet} ≤
      ((Δ + 2) / 2 - 1 / Δ : ℝ) * (#s - 2) + 1 := by
  rw [card_filter_mem_edgeSet_induce]
  rw [← card_map (Function.Embedding.subtype _) (s := s)] at hs ⊢
  refine le_mul_sub_two_add_one_of_two_le hΔ hs (two_mul_card_filter_mem_edgeSet_add_card_le _)
    (two_mul_card_filter_mem_edgeSet_le hH _) ?_
  intro hv
  obtain ⟨r, hr⟩ := Nat.even_mul_succ_self Δ
  grind [two_mul_card_filter_mem_edgeSet_lt hH (card_pos.1 (by grind)) hv.le
    (disjoint_map_subtype s)]

/-- **Observation 6.3.** Let `Δ ≥ 3` and let `H` have maximum degree at most `Δ`. Outside the
`Δ`-regular components of `H` with at most `Δ + 2` vertices, every set `s` of at least three
vertices spans at most `(Δ ^ 2 + Δ - 4) / (2 * (Δ - 1)) * (#s - 2) + 1` edges. -/
lemma card_filter_mem_edgeSet_induce_compl_le_of_three_le (hΔ : 3 ≤ Δ)
    (hH : ∀ x, H.degree x ≤ Δ) (s : Finset ↥((H.smallRegularPart Δ (Δ + 1))ᶜ : Set α))
    (hs : 3 ≤ #s) :
    #{e ∈ s.sym2 | e ∈ (H.induce ((H.smallRegularPart Δ (Δ + 1))ᶜ : Set α)).edgeSet} ≤
      ((Δ ^ 2 + Δ - 4) / (2 * (Δ - 1)) : ℝ) * (#s - 2) + 1 := by
  rw [card_filter_mem_edgeSet_induce]
  rw [← card_map (Function.Embedding.subtype _) (s := s)] at hs ⊢
  refine le_mul_sub_two_add_one_of_three_le hΔ hs (two_mul_card_filter_mem_edgeSet_add_card_le _)
    (two_mul_card_filter_mem_edgeSet_le hH _) ?_ ?_
  · intro hv
    obtain ⟨r, hr⟩ := Nat.even_mul_succ_self Δ
    grind [two_mul_card_filter_mem_edgeSet_lt hH (card_pos.1 (by grind)) (by grind)
      (disjoint_map_subtype s)]
  · intro hv
    exact two_mul_card_filter_mem_edgeSet_lt hH (card_pos.1 (by grind)) hv.le
      (disjoint_map_subtype s)

end SimpleGraph
