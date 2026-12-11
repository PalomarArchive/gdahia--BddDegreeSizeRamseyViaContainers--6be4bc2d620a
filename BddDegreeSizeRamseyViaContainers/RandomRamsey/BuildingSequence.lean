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
# Building sequences of cliques

Section 3.1 of Nenadov and Steger, for the clique `F = K_k`. A building sequence is a sequence of
`k`-sets `F 0, F 1, …, F m` in which each `F i` with `i ≥ 1` shares an edge with the union
`unionGraph F i` of the complete graphs on the earlier sets, adds an edge to it, and, if this union
has an open pair, contains an open pair of the first set with one. The step `i` is regular if
`F i` meets the earlier sets in exactly two vertices, and degenerate otherwise.

A regular step adds a copy of `K_k` whose new vertices lie in no later set while the copy stays
fully open, and all pairs of this copy that contain a new vertex are open. Counting fully open
copies, as in Claims 10 and 11 of Nenadov and Steger, shows that a building sequence with at
least `L k` steps, fewer than `ξ k` of them degenerate, ends with an open pair.

## Main definitions

* `BddDegreeSizeRamseyViaContainers.RandomRamsey.unionGraph F i`: the union of the complete graphs
  on `F 0, …, F (i - 1)`.
* `BddDegreeSizeRamseyViaContainers.RandomRamsey.IsBuildingSeq k F m`: `F 0, …, F m` is a building
  sequence of `k`-sets.
* `BddDegreeSizeRamseyViaContainers.RandomRamsey.degCount F m`: the number of degenerate steps
  among the steps `1, …, m`.
* `BddDegreeSizeRamseyViaContainers.RandomRamsey.ContainsDegenerateSeq`,
  `BddDegreeSizeRamseyViaContainers.RandomRamsey.ContainsLongSeq`: the two kinds of building
  sequences that the first moment method excludes from the binomial random graph.

## Main statements

* `BddDegreeSizeRamseyViaContainers.RandomRamsey.exists_not_isClosedPair`: a building sequence of
  `k`-sets with at least `L k` steps, fewer than `ξ k` of them degenerate, ends with an open pair.
-/

@[expose] public section

open Finset

namespace BddDegreeSizeRamseyViaContainers.RandomRamsey

/-- The number `ξ k = (k + 1) ^ 2` of degenerate steps that the first moment method excludes. -/
def ξ (k : ℕ) : ℕ := (k + 1) ^ 2

/-- The length `L k` after which a building sequence with fewer than `ξ k` degenerate steps has an
open pair. -/
def L (k : ℕ) : ℕ := ξ k * (1 + (k.choose 2 - 1) * (k + 1))

variable {V : Type*} [DecidableEq V] {k m : ℕ} {F : ℕ → Finset V}

/-- The vertices of the sets `F 0, …, F (i - 1)`. -/
def verts (F : ℕ → Finset V) (i : ℕ) : Finset V := (range i).biUnion F

/-- The union of the complete graphs on the sets `F 0, …, F (i - 1)`. -/
def unionGraph (F : ℕ → Finset V) (i : ℕ) : SimpleGraph V where
  Adj x y := x ≠ y ∧ ∃ j < i, x ∈ F j ∧ y ∈ F j
  symm := ⟨fun _ _ ⟨hxy, j, hj, hx, hy⟩ ↦ ⟨hxy.symm, j, hj, hy, hx⟩⟩
  loopless := ⟨fun _ h ↦ h.1 rfl⟩

/-- The set `F j` has two vertices whose pair is open, that is, not closed for `k`-cliques, in
`unionGraph F i`. -/
def HasOpenPair (k : ℕ) (F : ℕ → Finset V) (i j : ℕ) : Prop :=
  ∃ x ∈ F j, ∃ y ∈ F j, x ≠ y ∧ ¬ (unionGraph F i).IsClosedPair k x y

/-- The step `i` of a building sequence of `k`-sets: `F i` is a `k`-set, shares an edge with
`unionGraph F i`, adds an edge to it, and contains an open pair of `F j` whenever `F j` is the
first of `F 0, …, F (i - 1)` with an open pair in `unionGraph F i`. -/
def IsStep (k : ℕ) (F : ℕ → Finset V) (i : ℕ) : Prop :=
  #(F i) = k ∧ (∃ x ∈ F i, ∃ y ∈ F i, (unionGraph F i).Adj x y) ∧
    (∃ x ∈ F i, ∃ y ∈ F i, x ≠ y ∧ ¬ (unionGraph F i).Adj x y) ∧
    ∀ j < i, HasOpenPair k F i j → (∀ j' < j, ¬ HasOpenPair k F i j') →
      ∃ x ∈ F j, ∃ y ∈ F j, x ≠ y ∧ x ∈ F i ∧ y ∈ F i ∧ ¬ (unionGraph F i).IsClosedPair k x y

/-- `F 0, …, F m` is a building sequence of `k`-sets. -/
def IsBuildingSeq (k : ℕ) (F : ℕ → Finset V) (m : ℕ) : Prop :=
  #(F 0) = k ∧ ∀ i ∈ Icc 1 m, IsStep k F i

/-- The step `i` is degenerate: `F i` meets the earlier sets in at least three vertices. -/
def IsDegenerate (F : ℕ → Finset V) (i : ℕ) : Prop := 3 ≤ #(F i ∩ verts F i)

/-- The number of degenerate steps among the steps `1, …, m`. -/
def degCount (F : ℕ → Finset V) (m : ℕ) : ℕ := #{i ∈ Icc 1 m | 3 ≤ #(F i ∩ verts F i)}

/-- `G` contains a building sequence of `k`-sets of length at most `ℓ + 1` whose last step is its
`ξ'`-th degenerate step. -/
def ContainsDegenerateSeq (k ξ' ℓ : ℕ) (G : SimpleGraph V) : Prop :=
  ∃ F m, m ≤ ℓ ∧ IsBuildingSeq k F m ∧ degCount F m = ξ' ∧ IsDegenerate F m ∧
    unionGraph F (m + 1) ≤ G

/-- `G` contains a building sequence of `k`-sets of length `ℓ + 1` with fewer than `ξ'`
degenerate steps. -/
def ContainsLongSeq (k ξ' ℓ : ℕ) (G : SimpleGraph V) : Prop :=
  ∃ F, IsBuildingSeq k F ℓ ∧ degCount F ℓ < ξ' ∧ unionGraph F (ℓ + 1) ≤ G

/-! ### Basic facts about the union graph -/

/-- A vertex of `verts F i` lies in one of the sets `F 0, …, F (i - 1)`. -/
private lemma mem_verts {x : V} {i : ℕ} : x ∈ verts F i ↔ ∃ j < i, x ∈ F j := by
  simp [verts]

omit [DecidableEq V] in
/-- The union graph grows with the number of sets. -/
private lemma unionGraph_mono {i i' : ℕ} (h : i ≤ i') : unionGraph F i ≤ unionGraph F i' :=
  fun _ _ ⟨hxy, j, hj, hx, hy⟩ ↦ ⟨hxy, j, by omega, hx, hy⟩

/-- Closedness of a pair does not depend on the order of its vertices. -/
private lemma isClosedPair_comm {G : SimpleGraph V} {x y : V} :
    G.IsClosedPair k x y ↔ G.IsClosedPair k y x := by
  simp [SimpleGraph.IsClosedPair, Finset.pair_comm]

/-- A vertex of a `k`-clique of `unionGraph F T`, for `2 ≤ k`, lies in one of the sets
`F 0, …, F (T - 1)`. -/
private lemma mem_verts_of_mem_isNClique (hk : 2 ≤ k) {T : ℕ} {s : Finset V}
    (hs : (unionGraph F T).IsNClique k s) {x : V} (hx : x ∈ s) : x ∈ verts F T := by
  obtain ⟨z, hz, hzx⟩ := exists_mem_ne (by rw [hs.card_eq]; omega) x
  obtain ⟨-, j, hj, hxj, -⟩ := hs.isClique hx hz hzx.symm
  exact mem_verts.2 ⟨j, hj, hxj⟩

/-- A vertex `w` of `F i` that lies in no earlier set and in none of `F (i + 1), …, F (T - 1)`
has all its neighbors in `unionGraph F T` inside `F i`. -/
private lemma mem_of_adj_of_new {i T : ℕ} {w z : V} (hw : w ∈ F i) (hwv : w ∉ verts F i)
    (hlater : ∀ j, i < j → j < T → w ∉ F j) (hwz : (unionGraph F T).Adj w z) : z ∈ F i := by
  obtain ⟨-, j, hj, hwj, hzj⟩ := hwz
  rcases lt_trichotomy j i with hji | rfl | hij
  · exact absurd (mem_verts.2 ⟨j, hji, hwj⟩) hwv
  · exact hzj
  · exact absurd hwj (hlater j hij hj)

/-- Under the hypotheses of `mem_of_adj_of_new`, the only `k`-clique of `unionGraph F T`
containing `w` is the `k`-set `F i`. -/
private lemma eq_of_isNClique_of_new {i T : ℕ} {w : V} (hFi : #(F i) = k) (hw : w ∈ F i)
    (hwv : w ∉ verts F i) (hlater : ∀ j, i < j → j < T → w ∉ F j) {s : Finset V}
    (hs : (unionGraph F T).IsNClique k s) (hws : w ∈ s) : s = F i := by
  refine eq_of_subset_of_card_le (fun z hz ↦ ?_) (by rw [hFi, hs.card_eq])
  by_cases hzw : z = w
  · exact hzw ▸ hw
  · exact mem_of_adj_of_new hw hwv hlater (hs.isClique hws hz (Ne.symm hzw))

/-- Under the hypotheses of `mem_of_adj_of_new`, every pair of `F i` containing `w` is open in
`unionGraph F T`. -/
private lemma not_isClosedPair_of_new (hk : 3 ≤ k) {i T : ℕ} {w y : V} (hFi : #(F i) = k)
    (hw : w ∈ F i) (hwv : w ∉ verts F i) (hlater : ∀ j, i < j → j < T → w ∉ F j) :
    ¬ (unionGraph F T).IsClosedPair k w y := by
  rintro ⟨s, t, hs, ht, hst⟩
  have hws : w ∈ s ∩ t := by simp [hst]
  rw [mem_inter] at hws
  have h := congr_arg card hst
  rw [eq_of_isNClique_of_new hFi hw hwv hlater hs hws.1,
    eq_of_isNClique_of_new hFi hw hwv hlater ht hws.2, inter_self, hFi] at h
  have := card_le_two (a := w) (b := y)
  omega

/-- The new vertices of two sets of the sequence are disjoint. -/
private lemma eq_of_mem_new {i i' : ℕ} {w : V} (hw : w ∈ F i) (hwv : w ∉ verts F i)
    (hw' : w ∈ F i') (hwv' : w ∉ verts F i') : i = i' := by
  by_contra h
  rcases Nat.lt_or_gt_of_ne h with h | h
  · exact hwv' (mem_verts.2 ⟨i, h, hw⟩)
  · exact hwv (mem_verts.2 ⟨i', h, hw'⟩)

/-- A `k`-set meeting the earlier sets in at most two vertices has a new vertex. -/
private lemma exists_new (hk : 3 ≤ k) {i : ℕ} (hFi : #(F i) = k)
    (hreg : #(F i ∩ verts F i) ≤ 2) : ∃ w ∈ F i, w ∉ verts F i := by
  have := card_sdiff_add_card_inter (F i) (verts F i)
  obtain ⟨w, hw⟩ := card_pos.1 (show 0 < #(F i \ verts F i) by omega)
  exact ⟨w, (mem_sdiff.1 hw).1, (mem_sdiff.1 hw).2⟩

omit [DecidableEq V] in
/-- A set of at most two vertices has at most two ordered pairs of distinct vertices. -/
private lemma card_offDiag_le_two {s : Finset V} (hs : #s ≤ 2) : #s.offDiag ≤ 2 := by
  rw [offDiag_card]
  obtain h | h | h : #s = 0 ∨ #s = 1 ∨ #s = 2 := by omega
  all_goals simp [h]

/-! ### Regular steps -/

/-- If the step `T` meets the earlier sets in at most two vertices `x ≠ y`, then these are all
its old vertices. -/
private lemma inter_verts_eq_pair {T : ℕ} (hreg : #(F T ∩ verts F T) ≤ 2) {x y : V}
    (hxy : x ≠ y) (hx : x ∈ F T ∩ verts F T) (hy : y ∈ F T ∩ verts F T) :
    F T ∩ verts F T = {x, y} :=
  (eq_of_subset_of_card_le (by simp [insert_subset_iff, hx, hy])
    (by rw [card_pair_eq_two_iff.2 hxy]; exact hreg)).symm

/-- In a regular step `T`, the two old vertices of `F T` are adjacent in `unionGraph F T`. -/
private lemma adj_of_mem_inter {T : ℕ} (hT : IsStep k F T) (hreg : #(F T ∩ verts F T) ≤ 2)
    {x y : V} (hxy : x ≠ y) (hx : x ∈ F T ∩ verts F T) (hy : y ∈ F T ∩ verts F T) :
    (unionGraph F T).Adj x y := by
  obtain ⟨-, ⟨a, ha, b, hb, hne, j, hj, haj, hbj⟩, -⟩ := hT
  have hS := inter_verts_eq_pair hreg hxy hx hy
  have ha' : a ∈ F T ∩ verts F T := mem_inter.2 ⟨ha, mem_verts.2 ⟨j, hj, haj⟩⟩
  have hb' : b ∈ F T ∩ verts F T := mem_inter.2 ⟨hb, mem_verts.2 ⟨j, hj, hbj⟩⟩
  rw [hS, mem_insert, mem_singleton] at ha' hb'
  rcases ha' with rfl | rfl <;> rcases hb' with rfl | rfl
  exacts [absurd rfl hne, ⟨hne, j, hj, haj, hbj⟩, ⟨hne.symm, j, hj, hbj, haj⟩, absurd rfl hne]

/-- In a regular step `T`, the only new `k`-clique is `F T`. -/
private lemma eq_of_isNClique_succ {T : ℕ} (hT : IsStep k F T)
    (hreg : #(F T ∩ verts F T) ≤ 2) {s : Finset V} (hs : (unionGraph F (T + 1)).IsNClique k s)
    (hs' : ¬ (unionGraph F T).IsNClique k s) : s = F T := by
  have : ∃ x ∈ s, ∃ y ∈ s, x ≠ y ∧ ¬ (unionGraph F T).Adj x y := by
    by_contra! h
    exact hs' ⟨fun x hx y hy hxy ↦ h x hx y hy hxy, hs.card_eq⟩
  obtain ⟨x, hx, y, hy, hxy, hnadj⟩ := this
  obtain ⟨-, j, hj, hxj, hyj⟩ := hs.isClique hx hy hxy
  obtain rfl : j = T := by
    by_contra hjT
    exact hnadj ⟨hxy, j, by omega, hxj, hyj⟩
  have key : ∀ w ∈ s, w ∈ F j → w ∉ verts F j → s = F j := fun w hws hw hwv ↦
    eq_of_isNClique_of_new hT.1 hw hwv (fun _ _ _ ↦ by omega) hs hws
  by_cases hxv : x ∈ verts F j
  · by_cases hyv : y ∈ verts F j
    · exact absurd (adj_of_mem_inter hT hreg hxy (mem_inter.2 ⟨hxj, hxv⟩)
        (mem_inter.2 ⟨hyj, hyv⟩)) hnadj
    · exact key y hy hyj hyv
  · exact key x hx hxj hxv

/-- In a regular step `T`, a pair that becomes closed consists of the two old vertices of
`F T`. -/
private lemma mem_inter_of_isClosedPair_succ (hk : 3 ≤ k) {T : ℕ} (hT : IsStep k F T)
    (hreg : #(F T ∩ verts F T) ≤ 2) {x y : V} (h1 : (unionGraph F (T + 1)).IsClosedPair k x y)
    (h0 : ¬ (unionGraph F T).IsClosedPair k x y) :
    x ∈ F T ∩ verts F T ∧ y ∈ F T ∩ verts F T := by
  obtain ⟨s, t, hs, ht, hst⟩ := h1
  have hxy : x ∈ s ∩ t ∧ y ∈ s ∩ t := by simp [hst]
  simp only [mem_inter] at hxy
  have hcard : #(s ∩ t) ≤ 2 := hst ▸ card_le_two
  have key : ∀ s t : Finset V, (unionGraph F (T + 1)).IsNClique k s →
      (unionGraph F (T + 1)).IsNClique k t → #(s ∩ t) ≤ 2 →
      ¬ (unionGraph F T).IsNClique k s → x ∈ s → y ∈ s → x ∈ t → y ∈ t →
      x ∈ F T ∩ verts F T ∧ y ∈ F T ∩ verts F T := by
    intro s t hs ht hst hs0 hxs hys hxt hyt
    obtain rfl := eq_of_isNClique_succ hT hreg hs hs0
    have ht0 : (unionGraph F T).IsNClique k t := by
      by_contra ht0
      rw [eq_of_isNClique_succ hT hreg ht ht0, inter_self, hT.1] at hst
      omega
    exact ⟨mem_inter.2 ⟨hxs, mem_verts_of_mem_isNClique (by omega) ht0 hxt⟩,
      mem_inter.2 ⟨hys, mem_verts_of_mem_isNClique (by omega) ht0 hyt⟩⟩
  by_cases hs0 : (unionGraph F T).IsNClique k s
  · by_cases ht0 : (unionGraph F T).IsNClique k t
    · exact absurd ⟨s, t, hs0, ht0, hst⟩ h0
    · exact key t s ht hs (by rwa [inter_comm]) ht0 hxy.1.2 hxy.2.2 hxy.1.1 hxy.2.1
  · exact key s t hs ht hcard hs0 hxy.1.1 hxy.2.1 hxy.1.2 hxy.2.2

/-! ### Fully open copies -/

/-- The copy `F i` is fully open at time `T`: it is one of `F 0, …, F (T - 1)`, it meets the
earlier sets in at most two vertices, and none of its new vertices lies in a later set among
`F (i + 1), …, F (T - 1)`. -/
private def FullyOpen (F : ℕ → Finset V) (T i : ℕ) : Prop :=
  i < T ∧ #(F i ∩ verts F i) ≤ 2 ∧ ∀ j, i < j → j < T → ∀ w ∈ F i, w ∉ verts F i → w ∉ F j

open scoped Classical in
/-- The number of fully open copies at time `T`. -/
private noncomputable def foCount (F : ℕ → Finset V) (T : ℕ) : ℕ :=
  #{i ∈ range T | FullyOpen F T i}

open scoped Classical in
/-- The fully open copies at time `T` that the set `F T` destroys, by containing one of their new
vertices. -/
private noncomputable def destroyed (F : ℕ → Finset V) (T : ℕ) : Finset ℕ :=
  {i ∈ range T | FullyOpen F T i ∧ ∃ w ∈ F i, w ∉ verts F i ∧ w ∈ F T}

open scoped Classical in
/-- The number of ordered pairs of distinct vertices of `F j` that are open in
`unionGraph F T`. -/
private noncomputable def openCount (k : ℕ) (F : ℕ → Finset V) (T j : ℕ) : ℕ :=
  #{p ∈ (F j).offDiag | ¬ (unionGraph F T).IsClosedPair k p.1 p.2}

open scoped Classical in
/-- The credit at time `T`: if the first copy with an open pair is not fully open, the number of
its open ordered pairs, capped at `k * k - k - 4`, and zero otherwise. -/
private noncomputable def credit (k : ℕ) (F : ℕ → Finset V) (T : ℕ) : ℕ :=
  {j ∈ range T | (∀ j' < j, ¬ HasOpenPair k F T j') ∧ ¬ FullyOpen F T j}.sup
    fun j ↦ min (k * k - k - 4) (openCount k F T j)

/-- A copy that is fully open at time `T + 1` was fully open at time `T`. -/
private lemma FullyOpen.of_succ {T i : ℕ} (h : FullyOpen F (T + 1) i) (hi : i < T) :
    FullyOpen F T i :=
  ⟨hi, h.2.1, fun j h1 h2 ↦ h.2.2 j h1 (by omega)⟩

/-- A fully open copy stays fully open if `F T` avoids its new vertices. -/
private lemma FullyOpen.succ {T i : ℕ} (h : FullyOpen F T i)
    (hD : ∀ w ∈ F i, w ∉ verts F i → w ∉ F T) : FullyOpen F (T + 1) i := by
  refine ⟨by have := h.1; omega, h.2.1, fun j h1 h2 ↦ ?_⟩
  rcases (show j < T ∨ j = T by omega) with h3 | rfl
  exacts [h.2.2 j h1 h3, hD]

/-- A regular step adds a fully open copy. -/
private lemma fullyOpen_self {T : ℕ} (hreg : #(F T ∩ verts F T) ≤ 2) : FullyOpen F (T + 1) T :=
  ⟨by omega, hreg, fun _ h1 h2 ↦ absurd h2 (by omega)⟩

/-- The pairs of a fully open copy containing one of its new vertices are open. -/
private lemma not_isClosedPair_of_fullyOpen (hk : 3 ≤ k) {T i : ℕ} (hFi : #(F i) = k)
    (h : FullyOpen F T i) {w y : V} (hw : w ∈ F i) (hwv : w ∉ verts F i) :
    ¬ (unionGraph F T).IsClosedPair k w y :=
  not_isClosedPair_of_new hk hFi hw hwv fun j h1 h2 ↦ h.2.2 j h1 h2 w hw hwv

/-- A fully open copy has an open pair, which is an edge. -/
private lemma exists_of_fullyOpen (hk : 3 ≤ k) {T i : ℕ} (hFi : #(F i) = k)
    (h : FullyOpen F T i) : ∃ w ∈ F i, ∃ y ∈ F i, w ≠ y ∧ (unionGraph F T).Adj w y ∧
      ¬ (unionGraph F T).IsClosedPair k w y := by
  obtain ⟨w, hw, hwv⟩ := exists_new hk hFi h.2.1
  obtain ⟨y, hy, hyw⟩ := exists_mem_ne (show 1 < #(F i) by omega) w
  exact ⟨w, hw, y, hy, hyw.symm, ⟨hyw.symm, i, h.1, hw, hy⟩,
    not_isClosedPair_of_fullyOpen hk hFi h hw hwv⟩

/-- A fully open copy has an open pair. -/
private lemma hasOpenPair_of_fullyOpen (hk : 3 ≤ k) {T i : ℕ} (hFi : #(F i) = k)
    (h : FullyOpen F T i) : HasOpenPair k F T i := by
  obtain ⟨w, hw, y, hy, hwy, -, hn⟩ := exists_of_fullyOpen hk hFi h
  exact ⟨w, hw, y, hy, hwy, hn⟩

/-- A pair that is open at time `T + 1` was open at time `T`. -/
private lemma HasOpenPair.of_succ {T j : ℕ} (h : HasOpenPair k F (T + 1) j) :
    HasOpenPair k F T j := by
  obtain ⟨x, hx, y, hy, hxy, hn⟩ := h
  exact ⟨x, hx, y, hy, hxy, fun hc ↦ hn (hc.mono (unionGraph_mono (by omega)))⟩

/-- A step loses only the fully open copies that it destroys. -/
private lemma foCount_le {T : ℕ} : foCount F T ≤ foCount F (T + 1) + #(destroyed F T) := by
  classical
  unfold foCount
  grw [card_le_card_sdiff_add_card (t := destroyed F T)]
  gcongr
  intro i hi
  simp only [destroyed, mem_sdiff, mem_filter, mem_range] at hi ⊢
  exact ⟨by omega, hi.1.2.succ fun w hw hwv hwT ↦ hi.2 ⟨hi.1.1, hi.1.2, w, hw, hwv, hwT⟩⟩

/-- A regular step adds a fully open copy and loses only those that it destroys. -/
private lemma foCount_le_of_regular {T : ℕ} (hreg : #(F T ∩ verts F T) ≤ 2) :
    foCount F T + 1 ≤ foCount F (T + 1) + #(destroyed F T) := by
  classical
  unfold foCount
  grw [card_le_card_sdiff_add_card (t := destroyed F T)]
  rw [add_right_comm, ← card_insert_of_notMem (a := T) (by simp)]
  gcongr
  intro i hi
  simp only [destroyed, mem_insert, mem_sdiff, mem_filter, mem_range] at hi ⊢
  rcases hi with rfl | hi
  · exact ⟨by omega, fullyOpen_self hreg⟩
  · exact ⟨by omega, hi.1.2.succ fun w hw hwv hwT ↦ hi.2 ⟨hi.1.1, hi.1.2, w, hw, hwv, hwT⟩⟩

/-- A step destroys at most `#(F T)` fully open copies. -/
private lemma card_destroyed_le {T : ℕ} : #(destroyed F T) ≤ #(F T) := by
  classical
  have hex : ∀ i ∈ destroyed F T, ∃ w ∈ F T, w ∈ F i ∧ w ∉ verts F i := by
    intro i hi
    simp only [destroyed, mem_filter] at hi
    obtain ⟨-, -, w, hw, hwv, hwT⟩ := hi
    exact ⟨w, hwT, hw, hwv⟩
  by_cases hV : Nonempty V
  · choose! f hf using hex
    exact card_le_card_of_injOn f (fun i hi ↦ (hf i hi).1) fun i hi i' hi' h ↦
      eq_of_mem_new (hf i hi).2.1 (hf i hi).2.2 (h ▸ (hf i' hi').2.1) (h ▸ (hf i' hi').2.2)
  · have : destroyed F T = ∅ := eq_empty_of_forall_notMem fun i hi ↦
      hV (by obtain ⟨w, -⟩ := hex i hi; exact ⟨w⟩)
    simp [this]

/-- A regular step destroys at most one fully open copy. -/
private lemma card_destroyed_le_one {T : ℕ} (hT : IsStep k F T)
    (hreg : #(F T ∩ verts F T) ≤ 2) : #(destroyed F T) ≤ 1 := by
  classical
  refine card_le_one.2 fun i hi i' hi' ↦ ?_
  simp only [destroyed, mem_filter, mem_range] at hi hi'
  obtain ⟨hiT, hFO, w, hw, hwv, hwT⟩ := hi
  obtain ⟨hiT', hFO', w', hw', hwv', hwT'⟩ := hi'
  by_cases hww : w = w'
  · exact eq_of_mem_new hw hwv (hww ▸ hw') (hww ▸ hwv')
  have hadj := adj_of_mem_inter hT hreg hww (mem_inter.2 ⟨hwT, mem_verts.2 ⟨i, hiT, hw⟩⟩)
    (mem_inter.2 ⟨hwT', mem_verts.2 ⟨i', hiT', hw'⟩⟩)
  have hw'i := mem_of_adj_of_new hw hwv (fun j h1 h2 ↦ hFO.2.2 j h1 h2 w hw hwv) hadj
  rcases lt_trichotomy i i' with h | h | h
  · exact absurd (mem_verts.2 ⟨i, h, hw'i⟩) hwv'
  · exact h
  · exact absurd hw'i (hFO'.2.2 i h hiT w' hw' hwv')

/-- If a regular step destroys the fully open copy `i'`, then no earlier copy has an open pair:
by the rule of the building sequence, `F T` contains an open pair of the first copy with one. -/
private lemma not_hasOpenPair_of_mem_destroyed {T : ℕ} (hT : IsStep k F T)
    (hreg : #(F T ∩ verts F T) ≤ 2) {i' : ℕ} (hi' : i' ∈ destroyed F T) {j : ℕ}
    (hj : j < i') : ¬ HasOpenPair k F T j := by
  classical
  simp only [destroyed, mem_filter, mem_range] at hi'
  obtain ⟨hi'T, -, v, hv, hvv, hvT⟩ := hi'
  intro hj0
  have hex : ∃ j, HasOpenPair k F T j := ⟨j, hj0⟩
  have hmin := Nat.find_min' hex hj0
  obtain ⟨x, hx, y, hy, hxy, hxT, hyT, -⟩ :=
    hT.2.2.2 (Nat.find hex) (by omega) (Nat.find_spec hex) fun j' h ↦ Nat.find_min hex h
  have hS := inter_verts_eq_pair hreg hxy (mem_inter.2 ⟨hxT, mem_verts.2 ⟨_, by omega, hx⟩⟩)
    (mem_inter.2 ⟨hyT, mem_verts.2 ⟨_, by omega, hy⟩⟩)
  have hv' : v ∈ F T ∩ verts F T := mem_inter.2 ⟨hvT, mem_verts.2 ⟨i', hi'T, hv⟩⟩
  rw [hS, mem_insert, mem_singleton] at hv'
  rcases hv' with rfl | rfl
  · exact hvv (mem_verts.2 ⟨_, by omega, hx⟩)
  · exact hvv (mem_verts.2 ⟨_, by omega, hy⟩)

/-! ### Open pairs and the credit -/

/-- A copy without an open pair has no open ordered pair. -/
private lemma openCount_eq_zero {T j : ℕ} (h : ¬ HasOpenPair k F T j) :
    openCount k F T j = 0 := by
  classical
  unfold openCount
  rw [card_eq_zero, filter_eq_empty_iff]
  intro p hp hn
  rw [mem_offDiag] at hp
  exact h ⟨p.1, hp.1, p.2, hp.2.1, hp.2.2, hn⟩

/-- A regular step closes at most one pair, that is, two ordered pairs. -/
private lemma openCount_le (hk : 3 ≤ k) {T : ℕ} (hT : IsStep k F T)
    (hreg : #(F T ∩ verts F T) ≤ 2) (j : ℕ) :
    openCount k F T j ≤ openCount k F (T + 1) j + 2 := by
  classical
  unfold openCount
  calc _ ≤ #({p ∈ (F j).offDiag | ¬ (unionGraph F (T + 1)).IsClosedPair k p.1 p.2} ∪
        (F T ∩ verts F T).offDiag) := by
        refine card_le_card fun p hp ↦ ?_
        rw [mem_filter] at hp
        rw [mem_union, mem_filter]
        by_cases h1 : (unionGraph F (T + 1)).IsClosedPair k p.1 p.2
        · obtain ⟨hx, hy⟩ := mem_inter_of_isClosedPair_succ hk hT hreg h1 hp.2
          exact Or.inr (mem_offDiag.2 ⟨hx, hy, (mem_offDiag.1 hp.1).2.2⟩)
        · exact Or.inl ⟨hp.1, h1⟩
    _ ≤ _ := by
        grw [card_union_le, card_offDiag_le_two hreg]

/-- After a regular step destroys the fully open copy `i'`, at least `k * k - k - 4` ordered
pairs of `F i'` are open. -/
private lemma le_openCount (hk : 3 ≤ k) {T : ℕ} (hT : IsStep k F T)
    (hreg : #(F T ∩ verts F T) ≤ 2) {i' : ℕ} (hFi : #(F i') = k) (h : FullyOpen F T i') :
    k * k - k - 4 ≤ openCount k F (T + 1) i' := by
  classical
  unfold openCount
  have hsub : (F i').offDiag \ ((F i' ∩ verts F i').offDiag ∪ (F T ∩ verts F T).offDiag) ⊆
      {p ∈ (F i').offDiag | ¬ (unionGraph F (T + 1)).IsClosedPair k p.1 p.2} := by
    intro p hp
    simp only [mem_sdiff, mem_union, mem_offDiag, mem_inter, not_or] at hp
    obtain ⟨⟨hx, hy, hxy⟩, hO, hS⟩ := hp
    refine mem_filter.2 ⟨mem_offDiag.2 ⟨hx, hy, hxy⟩, fun hcl ↦ ?_⟩
    have hopen : ¬ (unionGraph F T).IsClosedPair k p.1 p.2 := by
      by_cases hxv : p.1 ∈ verts F i'
      · have hyv : p.2 ∉ verts F i' := fun hyv ↦ hO ⟨⟨hx, hxv⟩, ⟨hy, hyv⟩, hxy⟩
        rw [isClosedPair_comm]
        exact not_isClosedPair_of_fullyOpen hk hFi h hy hyv
      · exact not_isClosedPair_of_fullyOpen hk hFi h hx hxv
    obtain ⟨h1, h2⟩ := mem_inter_of_isClosedPair_succ hk hT hreg hcl hopen
    exact hS ⟨mem_inter.1 h1, mem_inter.1 h2, hxy⟩
  have h1 := card_union_le (F i' ∩ verts F i').offDiag (F T ∩ verts F T).offDiag
  have h2 := card_offDiag_le_two h.2.1
  have h3 := card_offDiag_le_two hreg
  have h4 := le_card_sdiff ((F i' ∩ verts F i').offDiag ∪ (F T ∩ verts F T).offDiag)
    (F i').offDiag
  have h5 := card_le_card hsub
  rw [offDiag_card, hFi] at h4
  omega

/-- The credit is at most `k * k - k - 4`. -/
private lemma credit_le {T : ℕ} : credit k F T ≤ k * k - k - 4 :=
  Finset.sup_le fun _ _ ↦ min_le_left _ _

/-- A regular step lowers the credit by at most two. -/
private lemma credit_le_credit_succ (hk : 3 ≤ k) {T : ℕ} (hT : IsStep k F T)
    (hreg : #(F T ∩ verts F T) ≤ 2) : credit k F T ≤ credit k F (T + 1) + 2 := by
  classical
  unfold credit
  refine Finset.sup_le fun j hj ↦ ?_
  simp only [mem_filter, mem_range] at hj
  have hj' : j ∈ {j ∈ range (T + 1) |
      (∀ j' < j, ¬ HasOpenPair k F (T + 1) j') ∧ ¬ FullyOpen F (T + 1) j} := by
    simp only [mem_filter, mem_range]
    exact ⟨by omega, fun j' hj'' h ↦ hj.2.1 j' hj'' h.of_succ, fun h ↦ hj.2.2 (h.of_succ hj.1)⟩
  have h1 := le_sup (f := fun j ↦ min (k * k - k - 4) (openCount k F (T + 1) j)) hj'
  have h2 := openCount_le hk hT hreg j
  omega

/-- When a regular step destroys a fully open copy, the credit goes from zero to its
maximum. -/
private lemma credit_of_mem_destroyed (hk : 3 ≤ k) {T : ℕ} (hT : IsStep k F T)
    (hreg : #(F T ∩ verts F T) ≤ 2) (hcard : ∀ i < T, #(F i) = k) {i' : ℕ}
    (hi' : i' ∈ destroyed F T) :
    credit k F T = 0 ∧ k * k - k - 4 ≤ credit k F (T + 1) := by
  classical
  have hprev : ∀ j < i', ¬ HasOpenPair k F T j := fun _ hj ↦
    not_hasOpenPair_of_mem_destroyed hT hreg hi' hj
  simp only [destroyed, mem_filter, mem_range] at hi'
  obtain ⟨hi'T, hFO, v, hv, hvv, hvT⟩ := hi'
  have hFi := hcard i' hi'T
  constructor
  · refine Nat.eq_zero_of_le_zero (Finset.sup_le fun j hj ↦ ?_)
    simp only [mem_filter, mem_range] at hj
    rcases lt_trichotomy j i' with h | rfl | h
    · simp [openCount_eq_zero (hprev _ h)]
    · exact absurd hFO hj.2.2
    · exact absurd (hasOpenPair_of_fullyOpen hk hFi hFO) (hj.2.1 i' h)
  · have hj : i' ∈ {j ∈ range (T + 1) |
        (∀ j' < j, ¬ HasOpenPair k F (T + 1) j') ∧ ¬ FullyOpen F (T + 1) j} := by
      simp only [mem_filter, mem_range]
      exact ⟨by omega, fun j' hj' h ↦ hprev j' hj' h.of_succ,
        fun h ↦ h.2.2 T hi'T (by omega) v hv hvv hvT⟩
    have h1 := le_sup (f := fun j ↦ min (k * k - k - 4) (openCount k F (T + 1) j)) hj
    have h2 := le_openCount hk hT hreg hFi hFO
    unfold credit
    omega

/-! ### Counting fully open copies -/

/-- The sets of a building sequence of `k`-sets are `k`-sets. -/
private lemma card_eq_of_isBuildingSeq (hF : IsBuildingSeq k F m) {i : ℕ} (hi : i ≤ m) :
    #(F i) = k := by
  rcases Nat.eq_zero_or_pos i with rfl | hi0
  · exact hF.1
  · exact (hF.2 i (mem_Icc.2 ⟨hi0, hi⟩)).1

/-- The step `t + 1` adds one to the number of degenerate steps if it is degenerate. -/
private lemma degCount_succ (t : ℕ) : degCount F (t + 1) =
    degCount F t + if 3 ≤ #(F (t + 1) ∩ verts F (t + 1)) then 1 else 0 := by
  unfold degCount
  have h : Icc 1 (t + 1) = insert (t + 1) (Icc 1 t) := by
    ext i
    simp only [mem_Icc, mem_insert]
    omega
  rw [h, filter_insert]
  split_ifs
  · rw [card_insert_of_notMem (by simp)]
  · rfl

/-- **Claims 10 and 11 of Nenadov and Steger**, as a lower bound on a potential: with
`B = k * k - k - 4` and `C = B + 2`, after the step `t` we have
`C + B * t ≤ C * fo + (C * (k + 1) + B) * deg + credit`, where `fo` is the number of fully open
copies and `deg` the number of degenerate steps. A regular step adds a fully open copy; if it
also destroys one, then the credit jumps from `0` to `B`. -/
private lemma potential (hk : 3 ≤ k) (hF : IsBuildingSeq k F m) {t : ℕ} (ht : t ≤ m) :
    (k * k - k - 2) + (k * k - k - 4) * t ≤ (k * k - k - 2) * foCount F (t + 1) +
      ((k * k - k - 2) * (k + 1) + (k * k - k - 4)) * degCount F t + credit k F (t + 1) := by
  obtain ⟨B, hB⟩ : ∃ B, k * k - k - 4 = B := ⟨_, rfl⟩
  have h3k : 3 * k ≤ k * k := Nat.mul_le_mul_right k hk
  have hC : k * k - k - 2 = B + 2 := by omega
  rw [hC, hB]
  induction t with
  | zero =>
    have h0 : FullyOpen F 1 0 := ⟨by omega, by simp [verts], fun _ _ _ ↦ by omega⟩
    have h1 : 0 < foCount F 1 := by
      classical
      unfold foCount
      exact card_pos.2 ⟨0, by simp [h0]⟩
    have h2 := Nat.mul_le_mul_left (B + 2) h1
    simp only [degCount, zero_add] at h2 ⊢
    grind
  | succ t ih =>
    have hT : IsStep k F (t + 1) := hF.2 _ (mem_Icc.2 ⟨by omega, ht⟩)
    have ih := ih (by omega)
    rw [degCount_succ]
    have hcr := credit_le (k := k) (F := F) (T := t + 1)
    rw [hB] at hcr
    have hfo := foCount_le (F := F) (T := t + 1)
    split_ifs with hdeg
    · have hD := card_destroyed_le (F := F) (T := t + 1)
      rw [hT.1] at hD
      have := Nat.mul_le_mul_left (B + 2) (hfo.trans (Nat.add_le_add_left hD _))
      grind
    · have hreg : #(F (t + 1) ∩ verts F (t + 1)) ≤ 2 := by omega
      have hD := card_destroyed_le_one hT hreg
      have hfo' := foCount_le_of_regular hreg
      obtain hD0 | hD1 : #(destroyed F (t + 1)) = 0 ∨ #(destroyed F (t + 1)) = 1 := by omega
      · have hcr' := credit_le_credit_succ hk hT hreg
        have := Nat.mul_le_mul_left (B + 2)
          (show foCount F (t + 1) + 1 ≤ foCount F (t + 1 + 1) by omega)
        grind
      · obtain ⟨i', hi'⟩ := card_pos.1 (by omega : 0 < #(destroyed F (t + 1)))
        obtain ⟨h1, h2⟩ := credit_of_mem_destroyed hk hT hreg
          (fun i hi ↦ card_eq_of_isBuildingSeq hF (by omega)) hi'
        rw [hB] at h2
        have := Nat.mul_le_mul_left (B + 2)
          (show foCount F (t + 1) ≤ foCount F (t + 1 + 1) by omega)
        grind

/-- **Claims 10 and 11 of Nenadov and Steger** for `K_k`. A building sequence of `k`-sets with
at least `L k` steps, fewer than `ξ k` of them degenerate, ends with an open pair. -/
theorem exists_not_isClosedPair (hk : 3 ≤ k) (hF : IsBuildingSeq k F m) (hm : L k ≤ m)
    (hd : degCount F m < ξ k) :
    ∃ x y, (unionGraph F (m + 1)).Adj x y ∧ ¬ (unionGraph F (m + 1)).IsClosedPair k x y := by
  have hpot := potential hk hF le_rfl
  have hcr := credit_le (k := k) (F := F) (T := m + 1)
  have hE : k.choose 2 * 2 = k * k - k := by
    obtain ⟨n, rfl⟩ : ∃ n, k = n + 1 := ⟨k - 1, by omega⟩
    rw [← Nat.add_one_mul_choose_eq n 1, Nat.choose_one_right, ← Nat.mul_sub_one]
    simp
  have h3k : 3 * k ≤ k * k := Nat.mul_le_mul_right k hk
  obtain ⟨e, he⟩ : ∃ e, k.choose 2 = e + 3 := ⟨k.choose 2 - 3, by omega⟩
  have hB : k * k - k - 4 = 2 * e + 2 := by omega
  have hC : k * k - k - 2 = 2 * e + 4 := by omega
  rw [hB, hC] at hpot
  rw [hB] at hcr
  have hfo : 0 < foCount F (m + 1) := by
    by_contra h0
    rw [not_lt, Nat.le_zero] at h0
    rw [h0] at hpot
    unfold L at hm
    unfold ξ at hd hm
    rw [he, show e + 3 - 1 = e + 2 by omega] at hm
    generalize (k + 1) ^ 2 = x at hd hm
    have h1 := Nat.mul_le_mul_left (2 * e + 2) hm
    have h2 := Nat.mul_le_mul_left ((2 * e + 4) * (k + 1) + (2 * e + 2))
      (show degCount F m + 1 ≤ x by omega)
    have h4 : (2 * e + 4) * (k + 1) * x ≤ (2 * e + 2) * (e + 2) * (k + 1) * x :=
      Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (by grind))
    grind
  classical
  unfold foCount at hfo
  obtain ⟨i, hi⟩ := card_pos.1 hfo
  rw [mem_filter, mem_range] at hi
  obtain ⟨w, -, y, -, -, hadj, hn⟩ :=
    exists_of_fullyOpen hk (card_eq_of_isBuildingSeq hF (by omega)) hi.2
  exact ⟨w, y, hadj, hn⟩

end BddDegreeSizeRamseyViaContainers.RandomRamsey
