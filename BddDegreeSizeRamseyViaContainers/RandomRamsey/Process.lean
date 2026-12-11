/-
Copyright (c) 2026 Gabriel Dahia. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Gabriel Dahia
-/
module

public import BddDegreeSizeRamseyViaContainers.RandomRamsey.BuildingSequence
import BddDegreeSizeRamseyViaContainers.SimpleGraph.MonoClique.Core
import BddDegreeSizeRamseyViaContainers.SimpleGraph.MonoClique.Sparse
import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.Tactic.Lemma
import Mathlib.Tactic.TypeStar

/-!
# Colorings of graphs without dense building sequences

The deterministic part of the proof of Lemma 6 of Nenadov and Steger, for `F = K_(Δ + 1)`. A graph
`H` whose pairs are all closed and whose `k`-cliques are connected is built clique by clique by a
building sequence: starting from a `k`-clique, the process adds a `k`-clique of `H` that contains
an open pair of the first clique with one, or, if there is none, a `k`-clique that shares an edge
with the cliques added so far. The process runs until it has added `m + 1` cliques or produced
`H`.

If `G` contains neither a building sequence whose `ξ (Δ + 1)`-th step is degenerate nor a long
building sequence with fewer degenerate steps, then each class of cliques of a subgraph of `G`
whose pairs are all closed is the union of fewer than `L (Δ + 1)` cliques. If moreover the small
sets of vertices of `G` span few edges, then these classes, and therefore `G`, have `2`-colorings
without monochromatic `(Δ + 1)`-cliques.

## Main statements

* `BddDegreeSizeRamseyViaContainers.RandomRamsey.exists_isBuildingSeq`: the process.
* `BddDegreeSizeRamseyViaContainers.RandomRamsey.exists_monoCliqueFree_of_not_containsSeq`: a
  graph without the two kinds of building sequences, whose sets of at most
  `(Δ + 1) * L (Δ + 1)` vertices span few edges, has a `2`-coloring without monochromatic
  `(Δ + 1)`-cliques.
-/

public section

open Finset

namespace BddDegreeSizeRamseyViaContainers.RandomRamsey

variable {V : Type*} [DecidableEq V] {k : ℕ}

/-- If a reflexive-transitive chain of `r` starts at an element satisfying `p` and ends at one
that does not, then some link of the chain goes from an element satisfying `p` to one that does
not. -/
private lemma exists_rel_of_reflTransGen {α : Type*} {r : α → α → Prop} {p : α → Prop}
    {a b : α} (h : Relation.ReflTransGen r a b) (ha : p a) (hb : ¬ p b) :
    ∃ c d, r c d ∧ p c ∧ ¬ p d := by
  induction h with
  | refl => exact absurd ha hb
  | @tail c d _ hcd ih =>
    by_cases hc : p c
    exacts [⟨c, d, hcd, hc, hb⟩, ih hc]

omit [DecidableEq V] in
/-- The graph `unionGraph F i` only depends on the sets `F j` with `j < i`. -/
private lemma unionGraph_congr {F F' : ℕ → Finset V} {i : ℕ} (h : ∀ j < i, F j = F' j) :
    unionGraph F i = unionGraph F' i := by
  ext x y
  simp only [unionGraph]
  constructor
  · rintro ⟨hxy, j, hj, hx, hy⟩
    exact ⟨hxy, j, hj, h j hj ▸ hx, h j hj ▸ hy⟩
  · rintro ⟨hxy, j, hj, hx, hy⟩
    exact ⟨hxy, j, hj, (h j hj).symm ▸ hx, (h j hj).symm ▸ hy⟩

omit [DecidableEq V] in
/-- The graph `unionGraph F i` grows with `i`. -/
private lemma unionGraph_mono {F : ℕ → Finset V} {i i' : ℕ} (h : i ≤ i') :
    unionGraph F i ≤ unionGraph F i' :=
  fun _ _ ⟨hxy, j, hj, hx, hy⟩ ↦ ⟨hxy, j, hj.trans_le h, hx, hy⟩

/-- Whether `F j` has an open pair in `unionGraph F i`, for `j < i`, only depends on the sets
`F j'` with `j' < i`. -/
private lemma hasOpenPair_congr {F F' : ℕ → Finset V} {i j : ℕ} (h : ∀ j' < i, F j' = F' j')
    (hj : j < i) : HasOpenPair k F i j ↔ HasOpenPair k F' i j := by
  simp only [HasOpenPair, unionGraph_congr h, h j hj]

/-- The step `i` of a sequence only depends on the sets `F j` with `j ≤ i`. -/
private lemma IsStep.congr {F F' : ℕ → Finset V} {i : ℕ} (hs : IsStep k F i)
    (h : ∀ j ≤ i, F j = F' j) : IsStep k F' i := by
  have h' : ∀ j < i, F j = F' j := fun j hj ↦ h j hj.le
  obtain ⟨h₁, h₂, h₃, h₄⟩ := hs
  rw [unionGraph_congr h', h i le_rfl] at h₂ h₃
  refine ⟨h i le_rfl ▸ h₁, h₂, h₃, fun j hj ho hmin ↦ ?_⟩
  obtain ⟨x, hx, y, hy, hxy, hxi, hyi, hc⟩ := h₄ j hj ((hasOpenPair_congr h' hj).2 ho)
    fun j' hj' ↦ (hasOpenPair_congr h' (hj'.trans hj)).not.2 (hmin j' hj')
  rw [unionGraph_congr h', h i le_rfl, h j hj.le] at *
  exact ⟨x, hx, y, hy, hxy, hxi, hyi, hc⟩

/-- A `k`-set `u` that shares an edge with `unionGraph F i`, is not a clique of it, and contains
an open pair of the first earlier set with one, is a valid step `i` after `F 0, …, F (i - 1)`. -/
private lemma isStep_update {F : ℕ → Finset V} {i : ℕ} {u : Finset V} (hu : #u = k)
    (h₂ : ∃ x ∈ u, ∃ y ∈ u, (unionGraph F i).Adj x y)
    (h₃ : ¬ (unionGraph F i).IsClique (u : Set V))
    (h₄ : ∀ j < i, HasOpenPair k F i j → (∀ j' < j, ¬ HasOpenPair k F i j') →
      ∃ x ∈ F j, ∃ y ∈ F j, x ≠ y ∧ x ∈ u ∧ y ∈ u ∧ ¬ (unionGraph F i).IsClosedPair k x y) :
    IsStep k (Function.update F i u) i := by
  have h : ∀ j < i, F j = Function.update F i u j := fun j hj ↦
    (Function.update_of_ne hj.ne _ _).symm
  refine ⟨by simpa using hu, by simpa [← unionGraph_congr h] using h₂, ?_, ?_⟩
  · rw [Function.update_self, ← unionGraph_congr h]
    simpa [SimpleGraph.isClique_iff, Set.Pairwise] using h₃
  · intro j hj ho hmin
    obtain ⟨x, hx, y, hy, hxy, hxi, hyi, hc⟩ := h₄ j hj ((hasOpenPair_congr h hj).2 ho)
      fun j' hj' ↦ (hasOpenPair_congr h (hj'.trans hj)).not.2 (hmin j' hj')
    rw [Function.update_self, ← unionGraph_congr h, ← h j hj]
    exact ⟨x, hx, y, hy, hxy, hxi, hyi, hc⟩

/-- One step of the process: if the sets `F 0, …, F (i - 1)` are `k`-cliques of `H` whose union
is not `H`, then some `k`-clique of `H` is a valid step `i`. -/
private lemma exists_isStep_update {H : SimpleGraph V}
    (hcl : ∀ x y, H.Adj x y → H.IsClosedPair k x y) (hcon : H.IsCliqueConnected k)
    {F : ℕ → Finset V} {i : ℕ} (hi : 0 < i) (hF : ∀ j < i, H.IsNClique k (F j))
    (hle : unionGraph F i ≤ H) (hne : unionGraph F i ≠ H) :
    ∃ u, H.IsNClique k u ∧ IsStep k (Function.update F i u) i := by
  classical
  by_cases ho : ∃ j, j < i ∧ HasOpenPair k F i j
  · obtain ⟨hj, hoj⟩ := Nat.find_spec ho
    obtain ⟨x, hx, y, hy, hxy, hc⟩ := hoj
    obtain ⟨s, t, hs, ht, hst⟩ := hcl x y ((hF _ hj).isClique hx hy hxy)
    have hxst : x ∈ s ∩ t := by simp [hst]
    have hyst : y ∈ s ∩ t := by simp [hst]
    obtain ⟨u, hu, hnu, hxu, hyu⟩ : ∃ u, H.IsNClique k u ∧
        ¬ (unionGraph F i).IsClique (u : Set V) ∧ x ∈ u ∧ y ∈ u := by
      by_cases h : (unionGraph F i).IsClique (s : Set V)
      · refine ⟨t, ht, fun h' ↦ hc ⟨s, t, ⟨h, hs.card_eq⟩, ⟨h', ht.card_eq⟩, hst⟩, ?_, ?_⟩
        exacts [mem_of_mem_inter_right hxst, mem_of_mem_inter_right hyst]
      · exact ⟨s, hs, h, mem_of_mem_inter_left hxst, mem_of_mem_inter_left hyst⟩
    refine ⟨u, hu, isStep_update hu.card_eq ⟨x, hxu, y, hyu, hxy, _, hj, hx, hy⟩ hnu ?_⟩
    intro j' hj' ho' hmin
    obtain rfl : j' = Nat.find ho := le_antisymm
      (not_lt.1 fun h ↦ hmin _ h (Nat.find_spec ho).2) (Nat.find_min' ho ⟨hj', ho'⟩)
    exact ⟨x, hx, y, hy, hxy, hxu, hyu, hc⟩
  · push Not at ho
    obtain ⟨a, b, hab, hnab⟩ : ∃ a b, H.Adj a b ∧ ¬ (unionGraph F i).Adj a b := by
      by_contra! h
      exact hne (le_antisymm hle fun a b hab ↦ h a b hab)
    obtain ⟨s, t, hs, -, hst⟩ := hcl a b hab
    have has : a ∈ s := mem_of_mem_inter_left (by simp [hst] : a ∈ s ∩ t)
    have hbs : b ∈ s := mem_of_mem_inter_left (by simp [hst] : b ∈ s ∩ t)
    obtain ⟨c, d, ⟨-, hd, hcd⟩, hc, hdc⟩ := exists_rel_of_reflTransGen
      (p := fun u : Finset V ↦ (unionGraph F i).IsClique (u : Set V)) (hcon _ _ (hF 0 hi) hs)
      (fun x hx y hy hxy ↦ ⟨hxy, 0, hi, hx, hy⟩) fun h ↦ hnab (h has hbs hab.ne)
    obtain ⟨x, hx, y, hy, hxy⟩ := one_lt_card.1 hcd
    rw [mem_inter] at hx hy
    exact ⟨d, hd, isStep_update hd.card_eq ⟨x, hx.2, y, hy.2, hc hx.1 hy.1 hxy⟩ hdc
      fun j hj h ↦ (ho j hj h).elim⟩

/-- The sets of a building sequence `F 0, …, F m` are `k`-sets. -/
private lemma IsBuildingSeq.card_eq {F : ℕ → Finset V} {m j : ℕ} (hF : IsBuildingSeq k F m)
    (hj : j ≤ m) : #(F j) = k := by
  rcases j.eq_zero_or_pos with rfl | hj₀
  exacts [hF.1, (hF.2 j (mem_Icc.2 ⟨hj₀, hj⟩)).1]

/-- The sets of a building sequence `F 0, …, F m` are `k`-cliques of `unionGraph F (m + 1)`. -/
private lemma IsBuildingSeq.isNClique {F : ℕ → Finset V} {m j : ℕ} (hF : IsBuildingSeq k F m)
    (hj : j ≤ m) : (unionGraph F (m + 1)).IsNClique k (F j) :=
  ⟨fun _ hx _ hy hxy ↦ ⟨hxy, j, Nat.lt_succ_of_le hj, hx, hy⟩, hF.card_eq hj⟩

/-- A prefix of a building sequence is a building sequence. -/
private lemma IsBuildingSeq.mono {F : ℕ → Finset V} {m i : ℕ} (hF : IsBuildingSeq k F m)
    (hi : i ≤ m) : IsBuildingSeq k F i :=
  ⟨hF.1, fun j hj ↦ hF.2 j (Icc_subset_Icc_right hi hj)⟩

/-- The sets of a building sequence `F 0, …, F m` have at most `(m + 1) * k` vertices in total. -/
private lemma IsBuildingSeq.card_verts_le {F : ℕ → Finset V} {m : ℕ}
    (hF : IsBuildingSeq k F m) : #(verts F (m + 1)) ≤ (m + 1) * k :=
  calc #(verts F (m + 1)) ≤ ∑ j ∈ range (m + 1), #(F j) := card_biUnion_le
    _ = ∑ _j ∈ range (m + 1), k :=
      sum_congr rfl fun j hj ↦ hF.card_eq (Nat.lt_succ_iff.1 (mem_range.1 hj))
    _ = (m + 1) * k := by simp

/-- **The process of Lemma 6 of Nenadov and Steger.** If all pairs of `H` are closed and the
`k`-cliques of `H` are connected, then for every `m` some building sequence `F 0, …, F m'` of
`k`-cliques of `H` with `m' ≤ m` has length `m + 1` or produces `H`. -/
theorem exists_isBuildingSeq {H : SimpleGraph V}
    (hcl : ∀ x y, H.Adj x y → H.IsClosedPair k x y) (hcon : H.IsCliqueConnected k)
    {s : Finset V} (hs : H.IsNClique k s) (m : ℕ) :
    ∃ F m', m' ≤ m ∧ IsBuildingSeq k F m' ∧ unionGraph F (m' + 1) ≤ H ∧
      (m' = m ∨ unionGraph F (m' + 1) = H) := by
  induction m with
  | zero =>
    refine ⟨fun _ ↦ s, 0, le_rfl, ⟨hs.card_eq, fun i hi ↦ ?_⟩, ?_, Or.inl rfl⟩
    · simp at hi
    · exact fun x y ⟨hxy, _, _, hx, hy⟩ ↦ hs.isClique hx hy hxy
  | succ m ih =>
    obtain ⟨F, m', hm', hF, hle, hor⟩ := ih
    by_cases hH : unionGraph F (m' + 1) = H
    · exact ⟨F, m', by omega, hF, hle, Or.inr hH⟩
    obtain rfl : m' = m := hor.resolve_right hH
    obtain ⟨u, hu, hstep⟩ := exists_isStep_update hcl hcon m'.succ_pos
      (fun j hj ↦ (hF.isNClique (Nat.lt_succ_iff.1 hj)).mono hle) hle hH
    have h : ∀ j ≤ m', F j = Function.update F (m' + 1) u j := fun j hj ↦
      (Function.update_of_ne (by omega) _ _).symm
    refine ⟨Function.update F (m' + 1) u, m' + 1, le_rfl, ⟨?_, fun i hi ↦ ?_⟩, ?_, Or.inl rfl⟩
    · rw [← h 0 m'.zero_le]
      exact hF.1
    · obtain ⟨hi₁, hi₂⟩ := mem_Icc.1 hi
      rcases hi₂.lt_or_eq with hi₂ | rfl
      · exact (hF.2 i (mem_Icc.2 ⟨hi₁, by omega⟩)).congr fun j hj ↦ h j (by omega)
      · exact hstep
    · rintro x y ⟨hxy, j, hj, hx, hy⟩
      rcases (Nat.lt_succ_iff.1 hj).lt_or_eq with hj | rfl
      · rw [← h j (by omega)] at hx hy
        exact hle ⟨hxy, j, hj, hx, hy⟩
      · rw [Function.update_self] at hx hy
        exact hu.isClique hx hy hxy

/-- The number of degenerate steps grows by one at a degenerate step and is unchanged at a
regular step. -/
private lemma degCount_succ (F : ℕ → Finset V) (i : ℕ) :
    degCount F (i + 1) =
      degCount F i + if 3 ≤ #(F (i + 1) ∩ verts F (i + 1)) then 1 else 0 := by
  simp only [degCount, card_filter]
  exact sum_Icc_succ_top (by omega) _

/-- A building sequence with at least `ξ'` degenerate steps, `ξ' ≥ 1`, has a prefix whose last
step is its `ξ'`-th degenerate step. -/
private lemma exists_degCount_eq {F : ℕ → Finset V} {m ξ' : ℕ} (hξ' : 0 < ξ')
    (h : ξ' ≤ degCount F m) : ∃ i ≤ m, degCount F i = ξ' ∧ IsDegenerate F i := by
  classical
  have hex : ∃ i, ξ' ≤ degCount F i := ⟨m, h⟩
  obtain ⟨i, hi⟩ : ∃ i, Nat.find hex = i + 1 := by
    refine Nat.exists_eq_succ_of_ne_zero fun h₀ ↦ ?_
    have := h₀ ▸ Nat.find_spec hex
    simp [degCount] at this
    omega
  have hlt : degCount F i < ξ' := not_le.1 (Nat.find_min hex (by omega))
  have hle := hi ▸ Nat.find_spec hex
  rw [degCount_succ] at hle
  split_ifs at hle with hd
  · refine ⟨i + 1, hi ▸ Nat.find_min' hex h, ?_, hd⟩
    simp only [degCount_succ, hd, ↓reduceIte]
    omega
  · omega

/-- A graph `G` that contains neither a building sequence of `(Δ + 1)`-sets of length at most
`ℓ + 1` whose last step is its `ξ (Δ + 1)`-th degenerate step, nor one of length `ℓ + 1` with
fewer degenerate steps, and whose sets `s` of at most `(Δ + 1) * L (Δ + 1)` vertices span at most
`(Δ + 2) * #s / 2` edges, has a `2`-coloring without monochromatic `(Δ + 1)`-cliques. -/
theorem exists_monoCliqueFree_of_not_containsSeq [Finite V] {Δ ℓ : ℕ} (hΔ : 2 ≤ Δ)
    {G : SimpleGraph V} [DecidableRel G.Adj] (hℓ : L (Δ + 1) ≤ ℓ)
    (hG : ∀ s : Finset V, #s ≤ (Δ + 1) * L (Δ + 1) →
      2 * #{e ∈ s.sym2 | e ∈ G.edgeSet} ≤ (Δ + 2) * #s)
    (h₁ : ¬ ContainsDegenerateSeq (Δ + 1) (ξ (Δ + 1)) ℓ G)
    (h₂ : ¬ ContainsLongSeq (Δ + 1) (ξ (Δ + 1)) ℓ G) :
    ∃ f : Sym2 V → Fin 2, G.MonoCliqueFree (Δ + 1) f := by
  refine SimpleGraph.exists_monoCliqueFree_of_forall_isClosedPair (by omega)
    fun H hHG hcl hcon ↦ ?_
  by_cases hc : ∃ s, H.IsNClique (Δ + 1) s
  swap
  · exact ⟨fun _ ↦ 0, fun s hs ↦ (hc ⟨s, hs⟩).elim⟩
  obtain ⟨s, hs⟩ := hc
  obtain ⟨F, m', hm', hF, hFH, hor⟩ := exists_isBuildingSeq hcl hcon hs ℓ
  by_cases hd : ξ (Δ + 1) ≤ degCount F m'
  · have hξ : 0 < ξ (Δ + 1) := pow_pos (Nat.succ_pos _) 2
    obtain ⟨i, hi, hdi, hdeg⟩ := exists_degCount_eq hξ hd
    exact (h₁ ⟨F, i, hi.trans hm', hF.mono hi, hdi, hdeg,
      (unionGraph_mono (by omega)).trans (hFH.trans hHG)⟩).elim
  rw [not_le] at hd
  obtain rfl | hU := hor
  · exact (h₂ ⟨F, hF, hd, hFH.trans hHG⟩).elim
  by_cases hL : L (Δ + 1) ≤ m'
  · obtain ⟨x, y, hxy, hc⟩ := exists_not_isClosedPair (by omega) hF hL hd
    rw [hU] at hxy hc
    exact (hc (hcl x y hxy)).elim
  classical
  refine SimpleGraph.exists_monoCliqueFree_of_two_mul_le hΔ fun t ↦ ?_
  set T := verts F (m' + 1)
  have hT : #(t ∩ T) ≤ (Δ + 1) * L (Δ + 1) :=
    calc #(t ∩ T) ≤ #T := card_le_card inter_subset_right
      _ ≤ (m' + 1) * (Δ + 1) := hF.card_verts_le
      _ ≤ (Δ + 1) * L (Δ + 1) := by rw [mul_comm]; exact Nat.mul_le_mul_left _ (by omega)
  have hsub : {e ∈ t.sym2 | e ∈ H.edgeSet} ⊆ {e ∈ (t ∩ T).sym2 | e ∈ G.edgeSet} := by
    intro e he
    induction e using Sym2.ind with | h x y => ?_
    simp only [mem_filter, mk_mem_sym2_iff, SimpleGraph.mem_edgeSet, mem_inter] at he ⊢
    obtain ⟨⟨hx, hy⟩, hxy⟩ := he
    obtain ⟨-, j, hj, hxj, hyj⟩ : (unionGraph F (m' + 1)).Adj x y := by rwa [hU]
    exact ⟨⟨⟨hx, mem_biUnion.2 ⟨j, mem_range.2 hj, hxj⟩⟩, hy,
      mem_biUnion.2 ⟨j, mem_range.2 hj, hyj⟩⟩, hHG hxy⟩
  calc 2 * #{e ∈ t.sym2 | e ∈ H.edgeSet} ≤ 2 * #{e ∈ (t ∩ T).sym2 | e ∈ G.edgeSet} :=
        Nat.mul_le_mul_left _ (card_le_card hsub)
    _ ≤ (Δ + 2) * #(t ∩ T) := hG _ hT
    _ ≤ (Δ + 2) * #t := Nat.mul_le_mul_left _ (card_le_card inter_subset_left)

end BddDegreeSizeRamseyViaContainers.RandomRamsey
