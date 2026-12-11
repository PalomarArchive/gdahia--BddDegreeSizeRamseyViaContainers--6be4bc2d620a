/-
Copyright (c) 2026 Gabriel Dahia. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Gabriel Dahia
-/
module

public import BddDegreeSizeRamseyViaContainers.RandomRamsey.BuildingSequence
public import Mathlib.Probability.Combinatorics.BinomialRandomGraph.Defs
import BddDegreeSizeRamseyViaContainers.Probability.Binomial
import Mathlib.Tactic.Lemma
import Mathlib.Tactic.TypeStar

/-!
# Building sequences in the binomial random graph

The first moment calculation of the proof of Lemma 6 of Nenadov and Steger, for `F = K_k`. The
probability that `G(V, p)` contains a given building sequence is `p ^ e`, where `e` is the number
of edges of the union of its cliques. Summing over the building sequences step by step, a regular
step costs a factor `k.choose 2 * N ^ (k - 2) * p ^ (k.choose 2 - 1) ≤ 1 / 2` when the rule of
the process applies, which it does after `L k` steps while fewer than `ξ k` steps are degenerate,
and a factor `(L k * k) ^ 2` before. A degenerate step costs a factor
`k * ((ℓ + 1) * k) ^ k * D`, where `D` bounds `N ^ (k - j) * p ^ max (k.choose 2 - j.choose 2) 1`
for the number `3 ≤ j ≤ k` of old vertices of the new clique.

## Main statements

* `BddDegreeSizeRamseyViaContainers.RandomRamsey.binomialRandom_real_containsLongSeq_le`: the
  probability that `G(V, p)` contains a building sequence of length `ℓ + 1` with fewer than `ξ k`
  degenerate steps.
* `BddDegreeSizeRamseyViaContainers.RandomRamsey.binomialRandom_real_containsDegenerateSeq_le`:
  the probability that `G(V, p)` contains a building sequence of length at most `ℓ + 1` whose last
  step is its `ξ k`-th degenerate step.
-/

public section

open Finset MeasureTheory unitInterval
open scoped SimpleGraph

namespace BddDegreeSizeRamseyViaContainers.RandomRamsey

variable {V : Type*} [Fintype V] [DecidableEq V] {k ℓ : ℕ} {p : I} {D : ℝ}

section Congr

variable {F G : ℕ → Finset V} {i j m : ℕ}

omit [Fintype V] in
/-- The vertices of `F 0, …, F (i - 1)` only depend on these sets. -/
private lemma verts_congr (h : ∀ j < i, F j = G j) : verts F i = verts G i :=
  biUnion_congr rfl fun j hj ↦ h j (mem_range.1 hj)

omit [Fintype V] [DecidableEq V] in
/-- The graph `unionGraph F i` only depends on `F 0, …, F (i - 1)`. -/
private lemma unionGraph_congr (h : ∀ j < i, F j = G j) : unionGraph F i = unionGraph G i := by
  ext x y
  simp only [unionGraph]
  exact and_congr_right' (exists_congr fun j ↦ and_congr_right fun hj ↦ by rw [h j hj])

omit [Fintype V] in
/-- Whether `F j` has an open pair in `unionGraph F i` only depends on `F 0, …, F (i - 1)`. -/
private lemma hasOpenPair_congr (h : ∀ j' < i, F j' = G j') (hj : j < i) :
    HasOpenPair k F i j ↔ HasOpenPair k G i j := by
  simp only [HasOpenPair, unionGraph_congr h, h j hj]

omit [Fintype V] in
/-- Whether the step `i` is a step of a building sequence only depends on `F 0, …, F i`. -/
private lemma isStep_congr (h : ∀ j ≤ i, F j = G j) : IsStep k F i ↔ IsStep k G i := by
  have h' : ∀ j < i, F j = G j := fun j hj ↦ h j hj.le
  unfold IsStep
  rw [h i le_rfl, unionGraph_congr h']
  refine and_congr_right' (and_congr_right' (and_congr_right' (forall₂_congr fun j hj ↦ ?_)))
  rw [hasOpenPair_congr h' hj, h' j hj]
  exact imp_congr_right fun _ ↦ imp_congr_left
    (forall₂_congr fun j' hj' ↦ by rw [hasOpenPair_congr h' (hj'.trans hj)])

omit [Fintype V] in
/-- Whether `F 0, …, F m` is a building sequence only depends on these sets. -/
private lemma isBuildingSeq_congr (h : ∀ j ≤ m, F j = G j) :
    IsBuildingSeq k F m ↔ IsBuildingSeq k G m := by
  unfold IsBuildingSeq
  rw [h 0 (Nat.zero_le _)]
  exact and_congr_right' (forall₂_congr fun i hi ↦
    isStep_congr fun j hj ↦ h j (hj.trans (mem_Icc.1 hi).2))

omit [Fintype V] in
/-- The number of degenerate steps among the steps `1, …, m` only depends on `F 0, …, F m`. -/
private lemma degCount_congr (h : ∀ j ≤ m, F j = G j) : degCount F m = degCount G m := by
  unfold degCount
  congr 1
  refine filter_congr fun i hi ↦ ?_
  have hi := (mem_Icc.1 hi).2
  rw [h i hi, verts_congr fun j hj ↦ h j (by omega)]

omit [Fintype V] in
/-- A building sequence of length `m + 2` is one of length `m + 1` followed by a step. -/
private lemma isBuildingSeq_succ :
    IsBuildingSeq k F (m + 1) ↔ IsBuildingSeq k F m ∧ IsStep k F (m + 1) := by
  unfold IsBuildingSeq
  refine ⟨fun ⟨h0, h⟩ ↦ ⟨⟨h0, fun i hi ↦ h i ?_⟩, h _ ?_⟩, fun ⟨⟨h0, h⟩, h'⟩ ↦ ⟨h0, fun i hi ↦ ?_⟩⟩
  · simp only [mem_Icc] at hi ⊢; omega
  · simp
  · obtain hi | hi : i ∈ Icc 1 m ∨ i = m + 1 := by simp only [mem_Icc] at hi ⊢; omega
    · exact h i hi
    · exact hi ▸ h'

omit [Fintype V] in
/-- The step `m + 1` adds one to the number of degenerate steps exactly when it is degenerate. -/
private lemma degCount_succ :
    degCount F (m + 1) = degCount F m + if 3 ≤ #(F (m + 1) ∩ verts F (m + 1)) then 1 else 0 := by
  simp only [degCount, card_filter]
  exact sum_Icc_succ_top (by omega) _

end Congr

section Truncation

variable (V) in
open scoped Classical in
/-- The sequences of finsets that are empty from `n` on. -/
private noncomputable def seqs : ℕ → Finset (ℕ → Finset V)
  | 0 => {fun _ ↦ ∅}
  | n + 1 => (seqs n ×ˢ univ).image fun x ↦ Function.update x.1 n x.2

omit [DecidableEq V] in
/-- The sequence that agrees with `F` before `n` and is empty from `n` on lies in `seqs V n`. -/
private lemma ite_mem_seqs (F : ℕ → Finset V) (n : ℕ) :
    (fun i ↦ if i < n then F i else ∅) ∈ seqs V n := by
  classical
  induction n with
  | zero => simp [seqs]
  | succ n ih =>
    refine mem_image.2 ⟨(fun i ↦ if i < n then F i else ∅, F n), mem_product.2 ⟨ih, mem_univ _⟩,
      funext fun i ↦ ?_⟩
    simp only [Function.update_apply]
    grind

end Truncation

section Edges

variable {F : ℕ → Finset V} {i : ℕ}

omit [Fintype V] [DecidableEq V] in
/-- Two distinct vertices are adjacent in `unionGraph F i` when they lie in a common earlier set. -/
private lemma unionGraph_adj {x y : V} :
    (unionGraph F i).Adj x y ↔ x ≠ y ∧ ∃ j < i, x ∈ F j ∧ y ∈ F j :=
  Iff.rfl

/-- The pairs of distinct elements of `s`. -/
private def pairs (s : Finset V) : Finset (Sym2 V) := s.offDiag.image Sym2.mk.uncurry

omit [Fintype V] in
/-- The pair `s(x, y)` is a pair of `s` when `x` and `y` are distinct elements of `s`. -/
private lemma mk_mem_pairs {s : Finset V} {x y : V} :
    s(x, y) ∈ pairs s ↔ x ∈ s ∧ y ∈ s ∧ x ≠ y := by
  simp only [pairs, mem_image, mem_offDiag, Prod.exists, Function.uncurry_apply_pair]
  grind

omit [Fintype V] in
/-- A set `s` has `(#s).choose 2` pairs. -/
private lemma ncard_pairs (s : Finset V) : (pairs s : Set (Sym2 V)).ncard = (#s).choose 2 := by
  rw [Set.ncard_coe_finset, pairs, Sym2.card_image_offDiag]

omit [Fintype V] in
/-- The edges of `unionGraph F (i + 1)` are those of `unionGraph F i` and the pairs of `F i`. -/
private lemma edgeSet_unionGraph_succ :
    (unionGraph F (i + 1)).edgeSet = (unionGraph F i).edgeSet ∪ pairs (F i) := by
  ext e
  induction e using Sym2.ind with | _ x y => ?_
  simp only [SimpleGraph.mem_edgeSet, Set.mem_union, mem_coe, mk_mem_pairs, unionGraph_adj]
  constructor
  · rintro ⟨hxy, j, hj, hx, hy⟩
    obtain hj | rfl := Nat.lt_succ_iff_lt_or_eq.1 hj
    · exact .inl ⟨hxy, j, hj, hx, hy⟩
    · exact .inr ⟨hx, hy, hxy⟩
  · rintro (⟨hxy, j, hj, hx, hy⟩ | ⟨hx, hy, hxy⟩)
    · exact ⟨hxy, j, by omega, hx, hy⟩
    · exact ⟨hxy, i, by omega, hx, hy⟩

omit [Fintype V] in
/-- A step adds the pairs of the new set that are not pairs of earlier vertices, and at least one
pair. -/
private lemma ncard_edgeSet_unionGraph_succ [Finite V]
    (h : ∃ x ∈ F i, ∃ y ∈ F i, x ≠ y ∧ ¬ (unionGraph F i).Adj x y) :
    (unionGraph F i).edgeSet.ncard + max ((#(F i)).choose 2 - (#(F i ∩ verts F i)).choose 2) 1 ≤
      (unionGraph F (i + 1)).edgeSet.ncard := by
  obtain ⟨x, hx, y, hy, hxy, hn⟩ := h
  have h1 := Set.ncard_union_add_ncard_inter (unionGraph F i).edgeSet (pairs (F i))
  have h2 : ((unionGraph F i).edgeSet ∩ pairs (F i)).ncard ≤ (#(F i ∩ verts F i)).choose 2 := by
    rw [← ncard_pairs]
    refine Set.ncard_le_ncard (fun e ⟨he, he'⟩ ↦ ?_)
    induction e using Sym2.ind with | _ a b => ?_
    simp only [SimpleGraph.mem_edgeSet, unionGraph_adj, mem_coe, mk_mem_pairs,
      mem_inter] at he he' ⊢
    obtain ⟨hab, j, hj, ha, hb⟩ := he
    exact ⟨⟨he'.1, mem_biUnion.2 ⟨j, mem_range.2 hj, ha⟩⟩,
      ⟨he'.2.1, mem_biUnion.2 ⟨j, mem_range.2 hj, hb⟩⟩, hab⟩
  have h3 : (unionGraph F i).edgeSet.ncard < (unionGraph F (i + 1)).edgeSet.ncard := by
    refine Set.ncard_lt_ncard ?_
    rw [edgeSet_unionGraph_succ]
    exact (Set.ssubset_iff_of_subset Set.subset_union_left).2
      ⟨s(x, y), .inr (mk_mem_pairs.2 ⟨hx, hy, hxy⟩), hn⟩
  have h4 := Nat.choose_le_choose 2 (card_le_card (inter_subset_left : F i ∩ verts F i ⊆ F i))
  rw [edgeSet_unionGraph_succ] at h3 ⊢
  rw [ncard_pairs] at h1
  omega

end Edges

section Step

variable {G : ℕ → Finset V} {m j : ℕ} {s : Finset V} {q : ℝ}

/-- If every `s ∈ T` is a `k`-set meeting `X` in a member of a family `𝒜` of `j`-sets, then the
sum of `f` over `T` is at most `#𝒜 * N ^ (k - j)` times a bound of `f` on `T`. -/
private lemma sum_le_of_inter_mem {T : Finset (Finset V)} {f : Finset V → ℝ} {X : Finset V}
    {𝒜 : Finset (Finset V)} {c : ℝ} (h𝒜 : ∀ A ∈ 𝒜, #A = j) (hT : ∀ s ∈ T, #s = k ∧ s ∩ X ∈ 𝒜)
    (hf : ∀ s ∈ T, f s ≤ c) (hc : 0 ≤ c) :
    ∑ s ∈ T, f s ≤ #𝒜 * Fintype.card V ^ (k - j) * c := by
  have hcard : #T ≤ #𝒜 * Fintype.card V ^ (k - j) := by
    calc #T ≤ #(𝒜 ×ˢ (univ : Finset V).powersetCard (k - j)) := by
          refine card_le_card_of_injOn (fun s ↦ (s ∩ X, s \ X)) (fun s hs ↦ ?_)
            (fun s _ t _ hst ↦ ?_)
          · obtain ⟨hs, hsX⟩ := hT s hs
            have := card_sdiff_add_card_inter s X
            rw [h𝒜 _ hsX] at this
            exact mem_product.2 ⟨hsX, mem_powersetCard.2
              ⟨subset_univ _, show #(s \ X) = k - j by omega⟩⟩
          · simp only [Prod.mk.injEq] at hst
            rw [← sdiff_union_inter s X, ← sdiff_union_inter t X, hst.1, hst.2]
      _ ≤ _ := by
          rw [card_product, card_powersetCard, card_univ]
          exact Nat.mul_le_mul_left _ (Nat.choose_le_pow _ _)
  calc ∑ s ∈ T, f s ≤ #T • c := sum_le_card_nsmul _ _ _ hf
    _ ≤ _ := by
      rw [nsmul_eq_mul]
      gcongr
      exact_mod_cast hcard

omit [Fintype V] in
/-- If `F 0, …, F (i - 1)` are `k`-sets, then they have at most `i * k` vertices. -/
private lemma card_verts_le_mul {F : ℕ → Finset V} {i : ℕ} (h : ∀ j < i, #(F j) = k) :
    #(verts F i) ≤ i * k :=
  calc #(verts F i) ≤ ∑ j ∈ range i, #(F j) := card_biUnion_le
    _ = i * k := by
      rw [sum_congr rfl fun j hj ↦ h j (mem_range.1 hj), sum_const, card_range, smul_eq_mul]

omit [Fintype V] in
/-- The sets of a building sequence of `k`-sets are `k`-sets. -/
private lemma IsBuildingSeq.card_eq (hG : IsBuildingSeq k G m) (hj : j ≤ m) : #(G j) = k := by
  obtain _ | j := j
  · exact hG.1
  · exact (hG.2 (j + 1) (mem_Icc.2 ⟨by omega, hj⟩)).1

omit [Fintype V] in
/-- A building sequence `G 0, …, G m` of `k`-sets has at most `(m + 1) * k` vertices. -/
private lemma IsBuildingSeq.card_verts_le (hG : IsBuildingSeq k G m) :
    #(verts G (m + 1)) ≤ (m + 1) * k :=
  card_verts_le_mul fun _ hj ↦ hG.card_eq (by omega)

omit [Fintype V] [DecidableEq V] in
/-- Replacing `G (m + 1)` by `s` does not change `G 0, …, G m`. -/
private lemma update_eq_of_lt (hj : j < m + 1) : Function.update G (m + 1) s j = G j :=
  Function.update_of_ne (by omega) _ _

omit [Fintype V] [DecidableEq V] in
/-- Replacing `G (m + 1)` by `s` does not change `unionGraph G (m + 1)`. -/
private lemma unionGraph_update :
    unionGraph (Function.update G (m + 1) s) (m + 1) = unionGraph G (m + 1) :=
  unionGraph_congr fun _ ↦ update_eq_of_lt

omit [Fintype V] in
/-- Replacing `G (m + 1)` by `s` does not change `verts G (m + 1)`. -/
private lemma verts_update : verts (Function.update G (m + 1) s) (m + 1) = verts G (m + 1) :=
  verts_congr fun _ ↦ update_eq_of_lt

omit [Fintype V] in
/-- The weight of the union graph after a step, in terms of the number of old vertices of the new
set. -/
private lemma pow_ncard_le_of_isStep [Finite V] (hq₀ : 0 ≤ q) (hq₁ : q ≤ 1)
    (h : IsStep k (Function.update G (m + 1) s) (m + 1)) :
    q ^ (unionGraph (Function.update G (m + 1) s) (m + 1 + 1)).edgeSet.ncard ≤
      q ^ (unionGraph G (m + 1)).edgeSet.ncard *
        q ^ max (k.choose 2 - (#(s ∩ verts G (m + 1))).choose 2) 1 := by
  have := ncard_edgeSet_unionGraph_succ h.2.2.1
  have hk := h.1
  rw [Function.update_self] at this hk
  rw [unionGraph_update, verts_update, hk] at this
  rw [← pow_add]
  exact pow_le_pow_of_le_one hq₀ hq₁ this

omit [Fintype V] in
/-- The new set of a step is a `k`-set. -/
private lemma IsStep.card_eq (h : IsStep k (Function.update G (m + 1) s) (m + 1)) : #s = k := by
  simpa using h.1

omit [Fintype V] in
/-- The new set of a step shares an edge with the earlier sets. -/
private lemma IsStep.two_le_card_inter (h : IsStep k (Function.update G (m + 1) s) (m + 1)) :
    2 ≤ #(s ∩ verts G (m + 1)) := by
  obtain ⟨-, ⟨x, hx, y, hy, hxy⟩, -⟩ := h
  rw [Function.update_self] at hx hy
  rw [unionGraph_update, unionGraph_adj] at hxy
  obtain ⟨hne, j, hj, hxj, hyj⟩ := hxy
  calc 2 = #{x, y} := (card_pair hne).symm
    _ ≤ _ := card_le_card (insert_subset_iff.2 ⟨mem_inter.2 ⟨hx, mem_biUnion.2
      ⟨j, mem_range.2 hj, hxj⟩⟩, singleton_subset_iff.2 (mem_inter.2 ⟨hy, mem_biUnion.2
        ⟨j, mem_range.2 hj, hyj⟩⟩)⟩)

open scoped Classical in
/-- The regular steps after a building sequence `G 0, …, G m` cost a factor `1 / 2` once the rule
of the process applies, and a factor `(L k * k) ^ 2 / 2` before. -/
private lemma sum_regular_le (hk : 3 ≤ k) (hq₀ : 0 ≤ q) (hq₁ : q ≤ 1)
    (hreg : k.choose 2 * (Fintype.card V : ℝ) ^ (k - 2) * q ^ (k.choose 2 - 1) ≤ 1 / 2)
    (hG : IsBuildingSeq k G m) (hd : L k ≤ m → degCount G m < ξ k) :
    ∑ s with IsStep k (Function.update G (m + 1) s) (m + 1) ∧ #(s ∩ verts G (m + 1)) < 3,
      q ^ (unionGraph (Function.update G (m + 1) s) (m + 1 + 1)).edgeSet.ncard ≤
      (if L k ≤ m then 1 else ((L k * k) ^ 2 : ℝ)) / 2 *
        q ^ (unionGraph G (m + 1)).edgeSet.ncard := by
  have hE : 3 ≤ k.choose 2 := (Nat.choose_le_choose 2 hk).trans' (by decide)
  have hN : (Fintype.card V : ℝ) ^ (k - 2) * q ^ (k.choose 2 - 1) ≤ 1 / 2 := by
    have h1 : (1 : ℝ) ≤ k.choose 2 := by exact_mod_cast (by omega : 1 ≤ k.choose 2)
    have h0 : 0 ≤ (Fintype.card V : ℝ) ^ (k - 2) * q ^ (k.choose 2 - 1) := by positivity
    nlinarith
  have hf : ∀ s ∈ ({s | IsStep k (Function.update G (m + 1) s) (m + 1) ∧
      #(s ∩ verts G (m + 1)) < 3} : Finset (Finset V)),
      q ^ (unionGraph (Function.update G (m + 1) s) (m + 1 + 1)).edgeSet.ncard ≤
        q ^ (unionGraph G (m + 1)).edgeSet.ncard * q ^ (k.choose 2 - 1) := by
    intro s hs
    obtain ⟨hs, hs3⟩ := (mem_filter.1 hs).2
    have h2 : #(s ∩ verts G (m + 1)) = 2 := by have := hs.two_le_card_inter; omega
    refine (pow_ncard_le_of_isStep hq₀ hq₁ hs).trans ?_
    rw [h2]
    exact mul_le_mul_of_nonneg_left (pow_le_pow_of_le_one hq₀ hq₁ (by simp)) (by positivity)
  split_ifs with hm
  · classical
    obtain ⟨x, y, hxy, hcl⟩ := exists_not_isClosedPair hk hG hm (hd hm)
    have hex : ∃ j, j < m + 1 ∧ HasOpenPair k G (m + 1) j := by
      obtain ⟨hne, j, hj, hx, hy⟩ := unionGraph_adj.1 hxy
      exact ⟨j, hj, x, hx, y, hy, hne, hcl⟩
    have hj₀ := Nat.find_spec hex
    refine (sum_le_of_inter_mem (k := k) (X := verts G (m + 1))
      (𝒜 := powersetCard 2 (G (Nat.find hex))) (j := 2)
      (fun A hA ↦ (mem_powersetCard.1 hA).2) (fun s hs ↦ ?_) hf (by positivity)).trans ?_
    · obtain ⟨hs, hs3⟩ := (mem_filter.1 hs).2
      have h2 : #(s ∩ verts G (m + 1)) = 2 := by have := hs.two_le_card_inter; omega
      have hO : ∀ j < m + 1,
          HasOpenPair k (Function.update G (m + 1) s) (m + 1) j ↔ HasOpenPair k G (m + 1) j :=
        fun j hj ↦ hasOpenPair_congr (fun _ ↦ update_eq_of_lt) hj
      obtain ⟨x', hx', y', hy', hne, hxs, hys, -⟩ := hs.2.2.2 _ hj₀.1 ((hO _ hj₀.1).2 hj₀.2)
        fun j' hj' h ↦ Nat.find_min hex hj' ⟨hj'.trans hj₀.1, (hO _ (hj'.trans hj₀.1)).1 h⟩
      rw [update_eq_of_lt hj₀.1] at hx' hy'
      rw [Function.update_self] at hxs hys
      have hsub : {x', y'} ⊆ s ∩ verts G (m + 1) := insert_subset_iff.2
        ⟨mem_inter.2 ⟨hxs, mem_biUnion.2 ⟨_, mem_range.2 hj₀.1, hx'⟩⟩,
          singleton_subset_iff.2 (mem_inter.2 ⟨hys, mem_biUnion.2 ⟨_, mem_range.2 hj₀.1, hy'⟩⟩)⟩
      have heq := eq_of_subset_of_card_le hsub (by rw [h2, card_pair hne])
      exact ⟨hs.card_eq, mem_powersetCard.2
        ⟨heq ▸ insert_subset_iff.2 ⟨hx', singleton_subset_iff.2 hy'⟩, h2⟩⟩
    · rw [card_powersetCard, hG.card_eq (by omega : Nat.find hex ≤ m)]
      calc _ = (k.choose 2 * Fintype.card V ^ (k - 2) * q ^ (k.choose 2 - 1) : ℝ) *
            q ^ (unionGraph G (m + 1)).edgeSet.ncard := by ring
        _ ≤ 1 / 2 * q ^ (unionGraph G (m + 1)).edgeSet.ncard := by gcongr
  · refine (sum_le_of_inter_mem (k := k) (X := verts G (m + 1))
      (𝒜 := powersetCard 2 (verts G (m + 1))) (j := 2)
      (fun A hA ↦ (mem_powersetCard.1 hA).2) (fun s hs ↦ ?_) hf (by positivity)).trans ?_
    · obtain ⟨hs, hs3⟩ := (mem_filter.1 hs).2
      have := hs.two_le_card_inter
      exact ⟨hs.card_eq, mem_powersetCard.2 ⟨inter_subset_right, by omega⟩⟩
    · have hX : ((#(verts G (m + 1))).choose 2 : ℝ) ≤ (L k * k) ^ 2 := by
        exact_mod_cast (Nat.choose_le_pow _ _).trans (Nat.pow_le_pow_left
          (hG.card_verts_le.trans (Nat.mul_le_mul_right _ (by omega))) _)
      rw [card_powersetCard]
      calc _ = ((#(verts G (m + 1))).choose 2 : ℝ) *
            (Fintype.card V ^ (k - 2) * q ^ (k.choose 2 - 1)) *
              q ^ (unionGraph G (m + 1)).edgeSet.ncard := by ring
        _ ≤ (L k * k) ^ 2 * (1 / 2) * q ^ (unionGraph G (m + 1)).edgeSet.ncard := by gcongr
        _ = _ := by ring

open scoped Classical in
/-- The degenerate steps after a building sequence `G 0, …, G m` with `m ≤ ℓ` cost a factor
`k * ((ℓ + 1) * k) ^ k * D`. -/
private lemma sum_degenerate_le (hq₀ : 0 ≤ q) (hq₁ : q ≤ 1) (hD₀ : 0 ≤ D)
    (hdeg : ∀ j, 3 ≤ j → j ≤ k →
      (Fintype.card V : ℝ) ^ (k - j) * q ^ max (k.choose 2 - j.choose 2) 1 ≤ D)
    (hG : IsBuildingSeq k G m) (hm : m ≤ ℓ) :
    ∑ s with IsStep k (Function.update G (m + 1) s) (m + 1) ∧ 3 ≤ #(s ∩ verts G (m + 1)),
      q ^ (unionGraph (Function.update G (m + 1) s) (m + 1 + 1)).edgeSet.ncard ≤
      k * ((ℓ + 1) * k) ^ k * D * q ^ (unionGraph G (m + 1)).edgeSet.ncard := by
  rw [← sum_fiberwise_of_maps_to (t := Icc 3 k) (g := fun s ↦ #(s ∩ verts G (m + 1)))
    fun s hs ↦ ?_]
  swap
  · obtain ⟨hs, hs3⟩ := (mem_filter.1 hs).2
    exact mem_Icc.2 ⟨hs3, hs.card_eq ▸ card_le_card inter_subset_left⟩
  calc _ ≤ ∑ j ∈ Icc 3 k, ((ℓ + 1) * k) ^ k * D * q ^ (unionGraph G (m + 1)).edgeSet.ncard :=
        sum_le_sum fun j hj ↦ ?_
    _ ≤ _ := by
      rw [sum_const, nsmul_eq_mul, ← mul_assoc, ← mul_assoc]
      gcongr
      exact_mod_cast (Nat.card_Icc 3 k).trans_le (by omega)
  obtain ⟨hj3, hjk⟩ := mem_Icc.1 hj
  refine (sum_le_of_inter_mem (k := k) (X := verts G (m + 1))
    (𝒜 := powersetCard j (verts G (m + 1)))
    (c := q ^ (unionGraph G (m + 1)).edgeSet.ncard * q ^ max (k.choose 2 - j.choose 2) 1)
    (fun A hA ↦ (mem_powersetCard.1 hA).2) (fun s hs ↦ ?_) (fun s hs ↦ ?_)
    (by positivity)).trans ?_
  · obtain ⟨hs, hsj⟩ := mem_filter.1 hs
    exact ⟨(mem_filter.1 hs).2.1.card_eq, mem_powersetCard.2 ⟨inter_subset_right, hsj⟩⟩
  · obtain ⟨hs, hsj⟩ := mem_filter.1 hs
    simpa only [hsj] using pow_ncard_le_of_isStep hq₀ hq₁ (mem_filter.1 hs).2.1
  · have hX : ((#(verts G (m + 1))).choose j : ℝ) ≤ ((ℓ + 1) * k) ^ k := by
      have hk : 1 ≤ (ℓ + 1) * k := Nat.one_le_iff_ne_zero.2 (mul_ne_zero (by omega) (by omega))
      exact_mod_cast (Nat.choose_le_pow _ _).trans ((Nat.pow_le_pow_left
        (hG.card_verts_le.trans (Nat.mul_le_mul_right _ (by omega))) _).trans
          (Nat.pow_le_pow_right hk hjk))
    rw [card_powersetCard]
    calc _ = ((#(verts G (m + 1))).choose j : ℝ) *
          (Fintype.card V ^ (k - j) * q ^ max (k.choose 2 - j.choose 2) 1) *
            q ^ (unionGraph G (m + 1)).edgeSet.ncard := by ring
      _ ≤ _ := by gcongr; exact hdeg j hj3 hjk

omit [Fintype V] in
/-- A building sequence `G 0, …, G m` followed by `s` is a building sequence when `s` is a step. -/
private lemma isBuildingSeq_update (hG : IsBuildingSeq k G m) :
    IsBuildingSeq k (Function.update G (m + 1) s) (m + 1) ↔
      IsStep k (Function.update G (m + 1) s) (m + 1) := by
  rw [isBuildingSeq_succ, isBuildingSeq_congr fun j hj ↦ update_eq_of_lt (G := G) (by omega)]
  exact and_iff_right hG

omit [Fintype V] in
/-- The sequence `G 0, …, G m` is a building sequence if it is so after appending a set. -/
private lemma isBuildingSeq_of_update (h : IsBuildingSeq k (Function.update G (m + 1) s) (m + 1)) :
    IsBuildingSeq k G m := by
  rw [isBuildingSeq_succ, isBuildingSeq_congr fun j hj ↦ update_eq_of_lt (G := G) (by omega)] at h
  exact h.1

omit [Fintype V] in
/-- Appending `s` to `G 0, …, G m` adds a degenerate step when `s` has at least three old
vertices. -/
private lemma degCount_update :
    degCount (Function.update G (m + 1) s) (m + 1) =
      degCount G m + if 3 ≤ #(s ∩ verts G (m + 1)) then 1 else 0 := by
  rw [degCount_succ, degCount_congr fun j hj ↦ update_eq_of_lt (G := G) (by omega),
    Function.update_self, verts_update]

open scoped Classical in
/-- The sum over the extensions of `G 0, …, G m` by one step, with a condition `P` on the number of
degenerate steps. -/
private lemma sum_update_le (hk : 3 ≤ k) (hq₀ : 0 ≤ q) (hq₁ : q ≤ 1) (hD₀ : 0 ≤ D)
    (hreg : k.choose 2 * (Fintype.card V : ℝ) ^ (k - 2) * q ^ (k.choose 2 - 1) ≤ 1 / 2)
    (hdeg : ∀ j, 3 ≤ j → j ≤ k →
      (Fintype.card V : ℝ) ^ (k - j) * q ^ max (k.choose 2 - j.choose 2) 1 ≤ D)
    (hm : m ≤ ℓ) (P : ℕ → Prop) [DecidablePred P] (hP : ∀ c, P c → c < ξ k) :
    ∑ s, (if IsBuildingSeq k (Function.update G (m + 1) s) (m + 1) ∧
        P (degCount (Function.update G (m + 1) s) (m + 1)) then
        q ^ (unionGraph (Function.update G (m + 1) s) (m + 1 + 1)).edgeSet.ncard else 0) ≤
      (if IsBuildingSeq k G m ∧ P (degCount G m) then
        (if L k ≤ m then 1 else ((L k * k) ^ 2 : ℝ)) / 2 *
          q ^ (unionGraph G (m + 1)).edgeSet.ncard else 0) +
      (if IsBuildingSeq k G m ∧ P (degCount G m + 1) then
        k * ((ℓ + 1) * k) ^ k * D * q ^ (unionGraph G (m + 1)).edgeSet.ncard else 0) := by
  by_cases hG : IsBuildingSeq k G m
  swap
  · simp only [hG, isBuildingSeq_of_update.mt hG, false_and, ite_false, sum_const_zero, add_zero,
      le_refl]
  simp only [hG, true_and, isBuildingSeq_update hG, degCount_update]
  calc _ ≤ ∑ s, ((if P (degCount G m) then
          (if IsStep k (Function.update G (m + 1) s) (m + 1) ∧ #(s ∩ verts G (m + 1)) < 3 then
            q ^ (unionGraph (Function.update G (m + 1) s) (m + 1 + 1)).edgeSet.ncard else 0)
          else 0) + (if P (degCount G m + 1) then
          (if IsStep k (Function.update G (m + 1) s) (m + 1) ∧ 3 ≤ #(s ∩ verts G (m + 1)) then
            q ^ (unionGraph (Function.update G (m + 1) s) (m + 1 + 1)).edgeSet.ncard else 0)
          else 0)) := by
        refine sum_le_sum fun s _ ↦ ?_
        have : 0 ≤ q ^ (unionGraph (Function.update G (m + 1) s) (m + 1 + 1)).edgeSet.ncard := by
          positivity
        by_cases h3 : 3 ≤ #(s ∩ verts G (m + 1))
        · simp only [h3, ite_true, not_lt.2 h3, and_false, ite_false, and_true]
          split_ifs <;> simp_all
        · simp only [h3, ite_false, add_zero, not_le.1 h3, and_true]
          split_ifs <;> simp_all
    _ = _ := by
        rw [sum_add_distrib, sum_ite_irrel, sum_ite_irrel, sum_const_zero, ← sum_filter,
          ← sum_filter]
    _ ≤ _ := by
        gcongr
        · by_cases h : P (degCount G m)
          · simp only [h, ↓reduceIte]
            exact sum_regular_le hk hq₀ hq₁ hreg hG fun _ ↦ hP _ h
          · simp only [h, ↓reduceIte, le_refl]
        · by_cases h : P (degCount G m + 1)
          · simp only [h, ↓reduceIte]
            exact sum_degenerate_le hq₀ hq₁ hD₀ hdeg hG hm
          · simp only [h, ↓reduceIte, le_refl]

open scoped Classical in
/-- The sum over the extensions of `G 0, …, G m` by one degenerate step that is the `c`-th
degenerate step. -/
private lemma sum_update_degenerate_le (hq₀ : 0 ≤ q) (hq₁ : q ≤ 1) (hD₀ : 0 ≤ D)
    (hdeg : ∀ j, 3 ≤ j → j ≤ k →
      (Fintype.card V : ℝ) ^ (k - j) * q ^ max (k.choose 2 - j.choose 2) 1 ≤ D)
    (hm : m ≤ ℓ) (c : ℕ) :
    ∑ s, (if IsBuildingSeq k (Function.update G (m + 1) s) (m + 1) ∧
        degCount (Function.update G (m + 1) s) (m + 1) = c ∧
          IsDegenerate (Function.update G (m + 1) s) (m + 1) then
        q ^ (unionGraph (Function.update G (m + 1) s) (m + 1 + 1)).edgeSet.ncard else 0) ≤
      if IsBuildingSeq k G m ∧ degCount G m + 1 = c then
        k * ((ℓ + 1) * k) ^ k * D * q ^ (unionGraph G (m + 1)).edgeSet.ncard else 0 := by
  by_cases hG : IsBuildingSeq k G m
  swap
  · simp only [hG, isBuildingSeq_of_update.mt hG, false_and, ite_false, sum_const_zero, le_refl]
  simp only [hG, true_and, isBuildingSeq_update hG, degCount_update, IsDegenerate,
    Function.update_self, verts_update]
  by_cases hc : degCount G m + 1 = c
  · simp only [hc, ↓reduceIte]
    refine le_trans (le_of_eq ?_) (sum_degenerate_le hq₀ hq₁ hD₀ hdeg hG hm)
    rw [sum_filter]
    refine sum_congr rfl fun s _ ↦ if_congr ?_ rfl rfl
    by_cases h3 : 3 ≤ #(s ∩ verts G (m + 1)) <;> simp [h3, ← hc]
  · simp only [hc, ↓reduceIte]
    refine (sum_eq_zero fun s _ ↦ ?_).le
    by_cases h3 : 3 ≤ #(s ∩ verts G (m + 1)) <;> simp [h3, hc]

end Step

section Weight

variable {m : ℕ} {q : ℝ}

variable (V) in
open scoped Classical in
/-- The sum of `q ^ e` over the building sequences `F 0, …, F m` in `seqs V (m + 1)` whose number
of degenerate steps satisfies `P`, where `e` is the number of edges of `unionGraph F (m + 1)`. -/
private noncomputable def weight (k : ℕ) (q : ℝ) (m : ℕ) (P : ℕ → Prop) [DecidablePred P] : ℝ :=
  ∑ F ∈ seqs V (m + 1) with IsBuildingSeq k F m ∧ P (degCount F m),
    q ^ (unionGraph F (m + 1)).edgeSet.ncard

omit [DecidableEq V] in
open scoped Classical in
/-- A sum over the sequences in `seqs V (n + 1)` is at most the sum over the sequences in
`seqs V n` and the sets `s` placed at position `n`. -/
private lemma sum_seqs_succ_le {n : ℕ} (Q : (ℕ → Finset V) → Prop) [DecidablePred Q]
    {f : (ℕ → Finset V) → ℝ} (hf : ∀ F, 0 ≤ f F) :
    ∑ F ∈ seqs V (n + 1) with Q F, f F ≤
      ∑ G ∈ seqs V n, ∑ s, if Q (Function.update G n s) then f (Function.update G n s) else 0 :=
  calc _ ≤ ∑ x ∈ seqs V n ×ˢ univ with Q (Function.update x.1 n x.2),
        f (Function.update x.1 n x.2) := by
        rw [seqs, filter_image]
        exact sum_image_le_of_nonneg fun _ _ ↦ hf _
    _ = _ := by rw [sum_filter, sum_product]

/-- The weighted count is nonnegative. -/
private lemma weight_nonneg (hq₀ : 0 ≤ q) (P : ℕ → Prop) [DecidablePred P] :
    0 ≤ weight V k q m P :=
  sum_nonneg fun _ _ ↦ by positivity

/-- The weighted count vanishes for a condition that no number satisfies. -/
private lemma weight_of_forall_not {P : ℕ → Prop} [DecidablePred P] (hP : ∀ c, ¬ P c) :
    weight V k q m P = 0 := by
  classical
  exact sum_eq_zero fun _ hF ↦ (hP _ (mem_filter.1 hF).2.2).elim

open scoped Classical in
/-- A single `k`-set contributes at most `N ^ k`. -/
private lemma weight_zero_le (hq₀ : 0 ≤ q) (hq₁ : q ≤ 1) (P : ℕ → Prop) [DecidablePred P] :
    weight V k q 0 P ≤ if P 0 then (Fintype.card V : ℝ) ^ k else 0 := by
  unfold weight
  refine (sum_seqs_succ_le (V := V) _ fun _ ↦ ?_).trans ?_
  · positivity
  have hb (s : Finset V) : IsBuildingSeq k (Function.update (fun _ ↦ ∅) 0 s) 0 ↔ #s = k := by
    simp [IsBuildingSeq]
  have hd (F : ℕ → Finset V) : degCount F 0 = 0 := by simp [degCount]
  have hk : ({s | #s = k} : Finset (Finset V)) = powersetCard k univ := by
    ext; simp
  simp only [seqs, sum_singleton, hb, hd]
  split_ifs with h
  · simp only [h, and_true]
    rw [← sum_filter, hk]
    calc _ ≤ #(powersetCard k (univ : Finset V)) • (1 : ℝ) :=
          sum_le_card_nsmul _ _ _ fun _ _ ↦ pow_le_one₀ hq₀ hq₁
      _ ≤ _ := by
          rw [card_powersetCard, card_univ, nsmul_one]
          exact_mod_cast Nat.choose_le_pow _ _
  · simp [h]

/-- **The recurrence.** Appending a step to the building sequences `G 0, …, G m` costs a factor
`1 / 2` or `(L k * k) ^ 2 / 2` if it is regular and `k * ((ℓ + 1) * k) ^ k * D` if it is
degenerate. -/
private lemma weight_succ_le (hk : 3 ≤ k) (hq₀ : 0 ≤ q) (hq₁ : q ≤ 1) (hD₀ : 0 ≤ D)
    (hreg : k.choose 2 * (Fintype.card V : ℝ) ^ (k - 2) * q ^ (k.choose 2 - 1) ≤ 1 / 2)
    (hdeg : ∀ j, 3 ≤ j → j ≤ k →
      (Fintype.card V : ℝ) ^ (k - j) * q ^ max (k.choose 2 - j.choose 2) 1 ≤ D)
    (hm : m ≤ ℓ) (P : ℕ → Prop) [DecidablePred P] (hP : ∀ c, P c → c < ξ k) :
    weight V k q (m + 1) P ≤
      (if L k ≤ m then 1 else ((L k * k) ^ 2 : ℝ)) / 2 * weight V k q m P +
        k * ((ℓ + 1) * k) ^ k * D * weight V k q m (fun c ↦ P (c + 1)) := by
  classical
  unfold weight
  refine (sum_seqs_succ_le (V := V) _ fun _ ↦ ?_).trans ?_
  · positivity
  refine (sum_le_sum fun G _ ↦ sum_update_le hk hq₀ hq₁ hD₀ hreg hdeg hm P hP).trans_eq ?_
  simp only [sum_filter, mul_sum, mul_ite, mul_zero, sum_add_distrib]

/-- The weighted count only depends on the condition up to equivalence. -/
private lemma weight_congr {P P' : ℕ → Prop} [DecidablePred P] [DecidablePred P']
    (h : ∀ c, P c ↔ P' c) : weight V k q m P = weight V k q m P' := by
  obtain rfl : P = P' := funext fun c ↦ propext (h c)
  congr

/-- The factor `(L k * k) ^ 2` of the regular steps before the step `L k` is at least one. -/
private lemma one_le_sq_L_mul (hk : 3 ≤ k) : (1 : ℝ) ≤ (L k * k) ^ 2 := by
  have : L k ≠ 0 := by unfold L ξ; positivity
  exact_mod_cast Nat.one_le_pow _ _ (Nat.one_le_iff_ne_zero.2 (mul_ne_zero this (by omega)))

/-- The number `k * ((ℓ + 1) * k) ^ k` of choices of a degenerate step is at least one. -/
private lemma one_le_mul_pow (hk : 3 ≤ k) : (1 : ℝ) ≤ k * ((ℓ + 1) * k) ^ k := by
  have : k * ((ℓ + 1) * k) ^ k ≠ 0 := mul_ne_zero (by omega) (pow_ne_zero _ (by positivity))
  exact_mod_cast Nat.one_le_iff_ne_zero.2 this

/-- The regular steps before the step `L k` cost at most `(2 * (L k * k) ^ 2) ^ L k`. -/
private lemma pow_min_le (hk : 3 ≤ k) (m : ℕ) :
    ((L k * k) ^ 2 : ℝ) ^ min m (L k) ≤ (2 * (L k * k) ^ 2) ^ L k :=
  (pow_le_pow_right₀ (one_le_sq_L_mul hk) (min_le_right _ _)).trans
    (pow_le_pow_left₀ (by positivity) (by linarith [one_le_sq_L_mul hk]) _)

/-- If `m ≤ ℓ` and `d ≤ c`, then `m.choose d ≤ (ℓ + 1) ^ c`. -/
private lemma cast_choose_le {m d c : ℕ} (hm : m ≤ ℓ) (hd : d ≤ c) :
    (m.choose d : ℝ) ≤ (ℓ + 1) ^ c := by
  exact_mod_cast (Nat.choose_le_pow m d).trans ((Nat.pow_le_pow_left
    (show m ≤ ℓ + 1 by omega) d).trans (Nat.pow_le_pow_right (by omega) hd))

/-- Since `m.choose d = 0` for `d > m`, `m.choose d * 2 ^ d ≤ m.choose d * 2 ^ m`. -/
private lemma cast_choose_mul_two_pow_le (m d : ℕ) :
    (m.choose d : ℝ) * 2 ^ d ≤ m.choose d * 2 ^ m := by
  rcases le_or_gt d m with h | h
  · gcongr
    norm_num
  · simp [Nat.choose_eq_zero_of_lt h]

/-- **The weighted count.** The building sequences `F 0, …, F m` with `m ≤ ℓ` and `d < ξ k`
degenerate steps, weighted by `q ^ e`, sum to at most `m.choose d * N ^ k * R ^ min m (L k) * M ^ d`
divided by `2 ^ (m - d)`, where `R = (L k * k) ^ 2` and `M = k * ((ℓ + 1) * k) ^ k * D`. Each
regular step before the step `L k` costs a factor `R / 2`, each later regular step a factor `1 / 2`
and each degenerate step a factor `M`. -/
private lemma weight_mul_two_pow_le (hk : 3 ≤ k) (hq₀ : 0 ≤ q) (hq₁ : q ≤ 1) (hD₀ : 0 ≤ D)
    (hreg : k.choose 2 * (Fintype.card V : ℝ) ^ (k - 2) * q ^ (k.choose 2 - 1) ≤ 1 / 2)
    (hdeg : ∀ j, 3 ≤ j → j ≤ k →
      (Fintype.card V : ℝ) ^ (k - j) * q ^ max (k.choose 2 - j.choose 2) 1 ≤ D)
    {d : ℕ} (hm : m ≤ ℓ) (hd : d < ξ k) :
    weight V k q m (· = d) * 2 ^ m ≤
      m.choose d * (Fintype.card V : ℝ) ^ k * ((L k * k) ^ 2 : ℝ) ^ min m (L k) *
        (k * ((ℓ + 1) * k) ^ k * D) ^ d * 2 ^ d := by
  have hR := one_le_sq_L_mul hk
  have hM : 0 ≤ (k * ((ℓ + 1) * k) ^ k * D : ℝ) := by positivity
  induction m generalizing d with
  | zero =>
    refine (mul_le_mul_of_nonneg_right (weight_zero_le hq₀ hq₁ _) (by positivity)).trans ?_
    obtain rfl | hd0 := eq_or_ne d 0
    · simp
    · simp [hd0.symm, Nat.choose_eq_zero_of_lt (Nat.pos_of_ne_zero hd0)]
  | succ m ih =>
    have hW := weight_succ_le hk hq₀ hq₁ hD₀ hreg hdeg (by omega : m ≤ ℓ) (· = d)
      fun c hc ↦ hc ▸ hd
    have ih₁ := ih (by omega) hd
    have hW₀ := weight_nonneg (V := V) (k := k) (m := m) hq₀
    set R : ℝ := (L k * k) ^ 2
    set M : ℝ := k * ((ℓ + 1) * k) ^ k * D
    set r : ℝ := (if L k ≤ m then 1 else R) / 2
    have hr : r * 2 * R ^ min m (L k) = R ^ min (m + 1) (L k) := by
      simp only [r]
      split_ifs with h
      · rw [min_eq_right h, min_eq_right (by omega)]
        ring
      · rw [min_eq_left (by omega), min_eq_left (by omega), pow_succ]
        ring
    have hmono : R ^ min m (L k) ≤ R ^ min (m + 1) (L k) := pow_le_pow_right₀ hR (by omega)
    have hr₀ : 0 ≤ r := by simp only [r]; split_ifs <;> positivity
    obtain _ | d := d
    · rw [weight_of_forall_not (P := (· + 1 = 0)) fun c ↦ by omega] at hW
      calc _ ≤ (r * weight V k q m (· = 0) + M * 0) * 2 ^ (m + 1) := by gcongr
        _ = r * 2 * (weight V k q m (· = 0) * 2 ^ m) := by ring
        _ ≤ r * 2 * (m.choose 0 * (Fintype.card V : ℝ) ^ k * R ^ min m (L k) * M ^ 0 * 2 ^ 0) := by
            gcongr
        _ = _ := by
            rw [Nat.choose_zero_right, Nat.choose_zero_right, ← hr]
            ring
    · rw [weight_congr (P := (· + 1 = d + 1)) (P' := (· = d)) fun c ↦ by simp] at hW
      have ih₂ := ih (d := d) (by omega) (by omega)
      calc _ ≤ (r * weight V k q m (· = d + 1) + M * weight V k q m (· = d)) * 2 ^ (m + 1) := by
            gcongr
        _ = r * 2 * (weight V k q m (· = d + 1) * 2 ^ m) +
            2 * M * (weight V k q m (· = d) * 2 ^ m) := by ring
        _ ≤ r * 2 * (m.choose (d + 1) * (Fintype.card V : ℝ) ^ k * R ^ min m (L k) * M ^ (d + 1) *
              2 ^ (d + 1)) +
            2 * M * (m.choose d * (Fintype.card V : ℝ) ^ k * R ^ min m (L k) * M ^ d * 2 ^ d) := by
            gcongr
        _ = m.choose (d + 1) * (Fintype.card V : ℝ) ^ k * (r * 2 * R ^ min m (L k)) *
              M ^ (d + 1) * 2 ^ (d + 1) +
            m.choose d * (Fintype.card V : ℝ) ^ k * R ^ min m (L k) * M ^ (d + 1) *
              2 ^ (d + 1) := by ring
        _ ≤ m.choose (d + 1) * (Fintype.card V : ℝ) ^ k * R ^ min (m + 1) (L k) *
              M ^ (d + 1) * 2 ^ (d + 1) +
            m.choose d * (Fintype.card V : ℝ) ^ k * R ^ min (m + 1) (L k) * M ^ (d + 1) *
              2 ^ (d + 1) := by
            rw [hr]
            gcongr
        _ = _ := by
            rw [Nat.choose_succ_succ', Nat.cast_add]
            ring

end Weight

omit [Fintype V] [DecidableEq V] in
/-- The union bound over a finite set of sequences of finsets. -/
private lemma binomialRandom_real_biUnion_le [Finite V] (S : Finset (ℕ → Finset V)) (n : ℕ) :
    G(V, p).real (⋃ F ∈ S, {G | unionGraph F n ≤ G}) ≤
      ∑ F ∈ S, (p : ℝ) ^ (unionGraph F n).edgeSet.ncard :=
  (measureReal_biUnion_finset_le _ _).trans_eq
    (sum_congr rfl fun _ _ ↦ SimpleGraph.binomialRandom_real_setOf_le p _)

/-- The probability that `G(V, p)` contains a building sequence of `k`-sets of length `ℓ + 1`
with fewer than `ξ k` degenerate steps. -/
theorem binomialRandom_real_containsLongSeq_le (hk : 3 ≤ k) (hD₀ : 0 ≤ D) (hD₁ : D ≤ 1)
    (hreg : k.choose 2 * (Fintype.card V : ℝ) ^ (k - 2) * p ^ (k.choose 2 - 1) ≤ 1 / 2)
    (hdeg : ∀ j, 3 ≤ j → j ≤ k →
      (Fintype.card V : ℝ) ^ (k - j) * p ^ max (k.choose 2 - j.choose 2) 1 ≤ D)
    (hℓ : ξ k ≤ ℓ) :
    G(V, p).real {G | ContainsLongSeq k (ξ k) ℓ G} ≤
      ξ k * (ℓ + 1) ^ ξ k * Fintype.card V ^ k * (2 * (L k * k) ^ 2) ^ L k *
        (k * ((ℓ + 1) * k) ^ k) ^ ξ k / 2 ^ (ℓ - ξ k) := by
  classical
  have hq₀ : (0 : ℝ) ≤ p := p.property.1
  have hq₁ : (p : ℝ) ≤ 1 := p.property.2
  calc G(V, p).real {G | ContainsLongSeq k (ξ k) ℓ G}
      ≤ G(V, p).real (⋃ F ∈ ({F ∈ seqs V (ℓ + 1) | IsBuildingSeq k F ℓ ∧ degCount F ℓ < ξ k} :
          Finset _), {G | unionGraph F (ℓ + 1) ≤ G}) := by
        refine measureReal_mono (fun G ⟨F, hF, hd, hG⟩ ↦ ?_) (measure_ne_top _ _)
        have h : ∀ j ≤ ℓ, F j = (fun i ↦ if i < ℓ + 1 then F i else ∅) j :=
          fun j hj ↦ by simp [show j < ℓ + 1 by omega]
        refine Set.mem_biUnion (mem_filter.2 ⟨ite_mem_seqs F _, (isBuildingSeq_congr h).1 hF,
          degCount_congr h ▸ hd⟩) ?_
        change unionGraph _ (ℓ + 1) ≤ G
        rwa [← unionGraph_congr fun j hj ↦ h j (by omega)]
    _ ≤ weight V k p ℓ (· < ξ k) := binomialRandom_real_biUnion_le _ _
    _ = ∑ d ∈ range (ξ k), weight V k p ℓ (· = d) := by
        unfold weight
        rw [← sum_fiberwise_of_maps_to (t := range (ξ k)) (g := fun F ↦ degCount F ℓ)
          fun F hF ↦ mem_range.2 (mem_filter.1 hF).2.2]
        refine sum_congr rfl fun d hd ↦ ?_
        rw [filter_filter]
        refine sum_congr (filter_congr fun F _ ↦ ?_) fun _ _ ↦ rfl
        have := mem_range.1 hd
        constructor
        · rintro ⟨⟨h1, -⟩, h2⟩
          exact ⟨h1, h2⟩
        · rintro ⟨h1, h2⟩
          exact ⟨⟨h1, h2 ▸ this⟩, h2⟩
    _ ≤ ∑ d ∈ range (ξ k), ((ℓ : ℝ) + 1) ^ ξ k * Fintype.card V ^ k * (2 * (L k * k) ^ 2) ^ L k *
          (k * ((ℓ + 1) * k) ^ k) ^ ξ k / 2 ^ (ℓ - ξ k) := by
        refine sum_le_sum fun d hd ↦ ?_
        have hd := mem_range.1 hd
        have hc := weight_mul_two_pow_le hk hq₀ hq₁ hD₀ hreg hdeg (le_refl ℓ) hd
        rw [le_div_iff₀ (by positivity)]
        refine le_of_mul_le_mul_right ?_ (by positivity : (0 : ℝ) < 2 ^ ξ k)
        rw [mul_assoc, ← pow_add, Nat.sub_add_cancel hℓ]
        refine hc.trans ?_
        gcongr ?_ * _ * ?_ * ?_ * ?_
        · exact cast_choose_le le_rfl hd.le
        · exact pow_min_le hk ℓ
        · exact (pow_le_pow_left₀ (by positivity) (mul_le_of_le_one_right (by positivity) hD₁)
            _).trans (pow_le_pow_right₀ (one_le_mul_pow hk) hd.le)
        · exact pow_le_pow_right₀ (by norm_num) hd.le
    _ = _ := by
        rw [sum_const, card_range, nsmul_eq_mul]
        ring

/-- The probability that `G(V, p)` contains a building sequence of `k`-sets of length at most
`ℓ + 1` whose last step is its `ξ k`-th degenerate step. -/
theorem binomialRandom_real_containsDegenerateSeq_le (hk : 3 ≤ k) (hD₀ : 0 ≤ D)
    (hreg : k.choose 2 * (Fintype.card V : ℝ) ^ (k - 2) * p ^ (k.choose 2 - 1) ≤ 1 / 2)
    (hdeg : ∀ j, 3 ≤ j → j ≤ k →
      (Fintype.card V : ℝ) ^ (k - j) * p ^ max (k.choose 2 - j.choose 2) 1 ≤ D) :
    G(V, p).real {G | ContainsDegenerateSeq k (ξ k) ℓ G} ≤
      (ℓ + 1) ^ (ξ k + 1) * Fintype.card V ^ k * (2 * (L k * k) ^ 2) ^ L k *
        (k * ((ℓ + 1) * k) ^ k) ^ ξ k * D ^ ξ k := by
  classical
  have hq₀ : (0 : ℝ) ≤ p := p.property.1
  have hq₁ : (p : ℝ) ≤ 1 := p.property.2
  have hξ : ξ k ≠ 0 := by unfold ξ; positivity
  calc G(V, p).real {G | ContainsDegenerateSeq k (ξ k) ℓ G}
      ≤ ∑ m ∈ range ℓ, ∑ F ∈ ({F ∈ seqs V (m + 1 + 1) | IsBuildingSeq k F (m + 1) ∧
          degCount F (m + 1) = ξ k ∧ IsDegenerate F (m + 1)} : Finset _),
            (p : ℝ) ^ (unionGraph F (m + 1 + 1)).edgeSet.ncard := by
        refine (measureReal_mono (fun G hG ↦ ?_) (measure_ne_top _ _)).trans
          ((measureReal_biUnion_finset_le _ _).trans
            (sum_le_sum fun m _ ↦ binomialRandom_real_biUnion_le _ _))
        obtain ⟨F, m, hm, hF, hd, hdg, hG⟩ := hG
        obtain _ | m := m
        · have : degCount F 0 = 0 := by simp [degCount]
          omega
        have h : ∀ j ≤ m + 1, F j = (fun i ↦ if i < m + 1 + 1 then F i else ∅) j :=
          fun j hj ↦ by simp [show j < m + 1 + 1 by omega]
        refine Set.mem_biUnion (mem_range.2 (by omega)) (Set.mem_biUnion (mem_filter.2
          ⟨ite_mem_seqs F _, (isBuildingSeq_congr h).1 hF, degCount_congr h ▸ hd, ?_⟩) ?_)
        · unfold IsDegenerate at hdg ⊢
          rwa [← h _ le_rfl, ← verts_congr fun j hj ↦ h j (by omega)]
        · change unionGraph _ (m + 1 + 1) ≤ G
          rwa [← unionGraph_congr fun j hj ↦ h j (by omega)]
    _ ≤ ∑ m ∈ range ℓ, k * ((ℓ + 1) * k) ^ k * D * weight V k p m (· + 1 = ξ k) := by
        refine sum_le_sum fun m hm ↦ ?_
        refine (sum_seqs_succ_le (V := V) _ fun _ ↦ ?_).trans ?_
        · positivity
        refine (sum_le_sum fun G _ ↦ sum_update_degenerate_le hq₀ hq₁ hD₀ hdeg
          (mem_range.1 hm).le (ξ k)).trans_eq ?_
        simp only [weight, sum_filter, mul_sum, mul_ite, mul_zero]
    _ ≤ ∑ m ∈ range ℓ, ((ℓ : ℝ) + 1) ^ ξ k * Fintype.card V ^ k * (2 * (L k * k) ^ 2) ^ L k *
          (k * ((ℓ + 1) * k) ^ k) ^ ξ k * D ^ ξ k := by
        refine sum_le_sum fun m hm ↦ ?_
        have hm := mem_range.1 hm
        rw [weight_congr (P' := (· = ξ k - 1)) fun c ↦ by omega]
        have hc := weight_mul_two_pow_le hk hq₀ hq₁ hD₀ hreg hdeg (d := ξ k - 1) hm.le (by omega)
        have hW : weight V k p m (· = ξ k - 1) ≤ m.choose (ξ k - 1) * (Fintype.card V : ℝ) ^ k *
            ((L k * k) ^ 2 : ℝ) ^ min m (L k) * (k * ((ℓ + 1) * k) ^ k * D) ^ (ξ k - 1) := by
          refine le_of_mul_le_mul_right (hc.trans ?_) (by positivity : (0 : ℝ) < 2 ^ m)
          calc _ = (m.choose (ξ k - 1) * 2 ^ (ξ k - 1) : ℝ) * ((Fintype.card V : ℝ) ^ k *
                ((L k * k) ^ 2 : ℝ) ^ min m (L k) * (k * ((ℓ + 1) * k) ^ k * D) ^ (ξ k - 1)) := by
                ring
            _ ≤ (m.choose (ξ k - 1) * 2 ^ m : ℝ) * ((Fintype.card V : ℝ) ^ k *
                ((L k * k) ^ 2 : ℝ) ^ min m (L k) * (k * ((ℓ + 1) * k) ^ k * D) ^ (ξ k - 1)) := by
                exact mul_le_mul_of_nonneg_right (cast_choose_mul_two_pow_le _ _) (by positivity)
            _ = _ := by ring
        calc _ ≤ (k * ((ℓ + 1) * k) ^ k * D : ℝ) * (m.choose (ξ k - 1) *
              (Fintype.card V : ℝ) ^ k * ((L k * k) ^ 2 : ℝ) ^ min m (L k) *
                (k * ((ℓ + 1) * k) ^ k * D) ^ (ξ k - 1)) := by gcongr
          _ = m.choose (ξ k - 1) * (Fintype.card V : ℝ) ^ k * ((L k * k) ^ 2 : ℝ) ^ min m (L k) *
              ((k * ((ℓ + 1) * k) ^ k) ^ ξ k * D ^ ξ k) := by
              rw [← mul_pow, ← mul_pow_sub_one hξ]
              ring
          _ ≤ ((ℓ : ℝ) + 1) ^ ξ k * Fintype.card V ^ k * (2 * (L k * k) ^ 2) ^ L k *
              ((k * ((ℓ + 1) * k) ^ k) ^ ξ k * D ^ ξ k) := by
              gcongr ?_ * _ * ?_ * _
              · exact cast_choose_le hm.le (by omega)
              · exact pow_min_le hk m
          _ = _ := by ring
    _ ≤ _ := by
        rw [sum_const, card_range, nsmul_eq_mul]
        calc _ ≤ ((ℓ : ℝ) + 1) * (((ℓ : ℝ) + 1) ^ ξ k * Fintype.card V ^ k *
              (2 * (L k * k) ^ 2) ^ L k * (k * ((ℓ + 1) * k) ^ k) ^ ξ k * D ^ ξ k) := by
              gcongr
              linarith
          _ = _ := by ring

end BddDegreeSizeRamseyViaContainers.RandomRamsey
