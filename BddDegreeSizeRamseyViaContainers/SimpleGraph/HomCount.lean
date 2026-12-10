/-
Copyright (c) 2026 Gabriel Dahia. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Gabriel Dahia
-/
module

public import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected
import Mathlib.Data.Set.Card.Arithmetic
import Mathlib.Tactic.Lemma
import Mathlib.Tactic.TypeStar

/-!
# Homomorphisms into a graph of bounded degree

A homomorphism from a graph `G` on `β` into a graph `H` of maximum degree at most `Δ` is determined,
up to `Δ` choices for each further vertex, by its values on one vertex of each connected component
of `G`. If each vertex `b` must be mapped into a set `S b` of at most `k` vertices, there are at
most `k` choices for the value on each of these roots.

## Main statements

* `SimpleGraph.two_mul_card_connectedComponent_le_card`: a graph on `β` without isolated vertices
  has at most `Nat.card β / 2` connected components.
* `SimpleGraph.ncard_setOf_isHom_forall_mem_exists_apply_eq_le`: at most
  `Nat.card β * (k ^ (c - 1) * Δ ^ (Nat.card β - c))` homomorphisms from a graph on `β` with `c`
  connected components into a graph of maximum degree at most `Δ` map each `b` into a set `S b` of
  at most `k` vertices and have a given vertex in their range.
-/

public section

open Finset Function

namespace SimpleGraph

variable {α β : Type*} [Fintype α] [Finite β] {G : SimpleGraph β} {H : SimpleGraph α}
  [DecidableRel H.Adj] {Δ k : ℕ} {S : β → Finset α}

/-- A graph without isolated vertices with `c` connected components has at least `2 * c`
vertices. -/
lemma two_mul_card_connectedComponent_le_card (hG : ∀ a, ∃ b, G.Adj a b) :
    2 * Nat.card G.ConnectedComponent ≤ Nat.card β := by
  choose nbr hnbr using hG
  set f : G.ConnectedComponent × Bool → β := fun (C, i) ↦ bif i then nbr C.out else C.out
  have hf (C : G.ConnectedComponent) (i : Bool) : G.connectedComponentMk (f (C, i)) = C := by
    cases i
    · exact C.out_eq
    · exact (ConnectedComponent.connectedComponentMk_eq_of_adj (hnbr C.out)).symm.trans C.out_eq
  have hinj : Injective f := by
    rintro ⟨C, i⟩ ⟨C', i'⟩ h
    obtain rfl : C = C' := by rw [← hf C i, h, hf]
    cases i <;> cases i' <;> grind [G.ne_of_adj (hnbr C.out)]
  grw [← Nat.card_le_card_of_injective f hinj, Nat.card_prod, Nat.card_eq_fintype_card (α := Bool),
    Fintype.card_bool, mul_comm]

/-- If every vertex of `G` is reachable from `R`, at most `Δ ^ (Nat.card β - #R)` homomorphisms from
`G` into a graph `H` of maximum degree at most `Δ` agree with `σ` on `R`. -/
private lemma ncard_setOf_isHom_eqOn_le (hH : ∀ x, H.degree x ≤ Δ) (R : Finset β)
    (hR : ∀ b, ∃ r ∈ R, G.Reachable r b) (σ : β → α) :
    {ζ : β → α | (∀ ⦃a b⦄, G.Adj a b → H.Adj (ζ a) (ζ b)) ∧ Set.EqOn ζ σ R}.ncard ≤
      Δ ^ (Nat.card β - #R) := by
  classical
  obtain ⟨_⟩ := nonempty_fintype β
  generalize hk : Nat.card β - #R = k
  induction k generalizing R σ with
  | zero =>
    obtain rfl : R = univ := eq_univ_of_card R (by grind [card_le_univ R, Nat.card_eq_fintype_card])
    refine (Set.ncard_le_one_iff (Set.toFinite _)).2 ?_
    rintro ζ ζ' ⟨-, hζ⟩ ⟨-, hζ'⟩
    ext b
    rw [hζ (mem_univ b), hζ' (mem_univ b)]
  | succ k ih =>
    obtain ⟨x, hx⟩ : ∃ x, x ∉ R := by
      by_contra! h
      grind [eq_univ_of_forall h, card_univ, Nat.card_eq_fintype_card]
    obtain ⟨r, hr, ⟨p⟩⟩ := hR x
    obtain ⟨d, -, hdR, hdx⟩ := p.exists_boundary_dart R hr hx
    grw [Set.ncard_le_ncard (t := ⋃ w ∈ H.neighborFinset (σ d.fst), {ζ : β → α |
      (∀ ⦃a b⦄, G.Adj a b → H.Adj (ζ a) (ζ b)) ∧ Set.EqOn ζ (update σ d.snd w) ↑(insert d.snd R)})
      ?_ (Set.toFinite _), set_ncard_biUnion_le]
    · grw [sum_le_card_nsmul _ _ (Δ ^ k), card_neighborFinset_eq_degree, smul_eq_mul, hH,
        pow_succ']
      intro w _
      refine ih (insert d.snd R) ?_ (update σ d.snd w) (by grind [card_insert_of_notMem hdx])
      intro b
      obtain ⟨r, hr, h⟩ := hR b
      exact ⟨r, mem_insert_of_mem hr, h⟩
    rintro ζ ⟨hζ, hζR⟩
    refine Set.mem_biUnion (x := ζ d.snd) ?_ ⟨hζ, ?_⟩
    · rw [mem_coe, mem_neighborFinset, ← hζR (mem_coe.2 hdR)]
      exact hζ d.adj
    intro b hb
    grind [update_apply, Set.EqOn, coe_insert]

/-- Let `G` be a graph on `β` with `c` connected components and let `H` be a graph of maximum degree
at most `Δ`. At most `k ^ (c - 1) * Δ ^ (Nat.card β - c)` homomorphisms from `G` into `H` map each
`b` into a set `S b` of at most `k` vertices and map `r` to `u`. -/
private lemma ncard_setOf_isHom_forall_mem_apply_eq_le (hH : ∀ x, H.degree x ≤ Δ)
    (hS : ∀ b, #(S b) ≤ k) (r : β) (u : α) :
    {ζ : β → α | (∀ ⦃a b⦄, G.Adj a b → H.Adj (ζ a) (ζ b)) ∧ (∀ b, ζ b ∈ S b) ∧ ζ r = u}.ncard ≤
      k ^ (Nat.card G.ConnectedComponent - 1) *
        Δ ^ (Nat.card β - Nat.card G.ConnectedComponent) := by
  classical
  obtain ⟨_⟩ := nonempty_fintype β
  obtain ⟨_⟩ := nonempty_fintype G.ConnectedComponent
  choose rep hrep using fun c : G.ConnectedComponent ↦ c.exists_rep
  set rep' : G.ConnectedComponent → β := fun c ↦ if c = G.connectedComponentMk r then r else rep c
  have hrep' (c) : G.connectedComponentMk (rep' c) = c := by grind [connectedComponentMk]
  set R := univ.image rep'
  have hR : #R = Nat.card G.ConnectedComponent := by
    rw [card_image_of_injective _ (LeftInverse.injective hrep'), card_univ,
      Nat.card_eq_fintype_card]
  set ext : (↥(R.erase r) → α) → β → α := fun τ b ↦
    if hb : b ∈ R.erase r then τ ⟨b, hb⟩ else u
  grw [Set.ncard_le_ncard (t := ⋃ τ ∈ Fintype.piFinset fun b : ↥(R.erase r) ↦ S b,
    {ζ : β → α | (∀ ⦃a b⦄, G.Adj a b → H.Adj (ζ a) (ζ b)) ∧ Set.EqOn ζ (ext τ) R}) ?_
    (Set.toFinite _), set_ncard_biUnion_le]
  · grw [sum_le_card_nsmul _ _ (Δ ^ (Nat.card β - #R)), Fintype.card_piFinset, smul_eq_mul,
      prod_le_pow_card univ (fun b : ↥(R.erase r) ↦ #(S b)) k (by simp [hS])]
    · rw [card_univ, Fintype.card_coe,
        card_erase_of_mem (mem_image.2 ⟨G.connectedComponentMk r, mem_univ _, by simp [rep']⟩),
        hR]
    intro τ _
    refine ncard_setOf_isHom_eqOn_le hH R ?_ (ext τ)
    intro b
    exact ⟨rep' (G.connectedComponentMk b), mem_image_of_mem _ (mem_univ _),
      ConnectedComponent.exact (hrep' _)⟩
  rintro ζ ⟨hζ, hS, rfl⟩
  refine Set.mem_biUnion (x := fun b : ↥(R.erase r) ↦ ζ b) (by simp [hS]) ⟨hζ, ?_⟩
  intro b hb
  grind

/-- At most `Nat.card β * (k ^ (c - 1) * Δ ^ (Nat.card β - c))` homomorphisms from a graph `G` on
`β` with `c` connected components into a graph `H` of maximum degree at most `Δ` map each `b` into a
set `S b` of at most `k` vertices and have `u` in their range. -/
lemma ncard_setOf_isHom_forall_mem_exists_apply_eq_le (hH : ∀ x, H.degree x ≤ Δ)
    (hS : ∀ b, #(S b) ≤ k) (u : α) :
    {ζ : β → α | (∀ ⦃a b⦄, G.Adj a b → H.Adj (ζ a) (ζ b)) ∧ (∀ b, ζ b ∈ S b) ∧ ∃ r, ζ r = u}.ncard ≤
      Nat.card β * (k ^ (Nat.card G.ConnectedComponent - 1) *
        Δ ^ (Nat.card β - Nat.card G.ConnectedComponent)) := by
  obtain ⟨_⟩ := nonempty_fintype β
  grw [Set.ncard_le_ncard (t := ⋃ r, {ζ : β → α | (∀ ⦃a b⦄, G.Adj a b → H.Adj (ζ a) (ζ b)) ∧
    (∀ b, ζ b ∈ S b) ∧ ζ r = u}) ?_ (Set.toFinite _), Set.ncard_iUnion_le_of_fintype,
    sum_le_card_nsmul _ _ _ fun r _ ↦ ncard_setOf_isHom_forall_mem_apply_eq_le hH hS r u,
    card_univ, smul_eq_mul, Fintype.card_eq_nat_card]
  rintro ζ ⟨hζ, hS, r, hr⟩
  exact Set.mem_iUnion.2 ⟨r, hζ, hS, hr⟩

end SimpleGraph
