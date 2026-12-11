/-
Copyright (c) 2026 Gabriel Dahia. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Gabriel Dahia
-/
module

public import BddDegreeSizeRamseyViaContainers.SimpleGraph.MonoClique.Basic
import BddDegreeSizeRamseyViaContainers.SimpleGraph.MonoClique.Triangle
import Mathlib.Tactic.Lemma
import Mathlib.Tactic.TypeStar

/-!
# Colorings of sparse graphs without monochromatic cliques

Theorem 7 of Nenadov and Steger, after Rödl and Ruciński, for the clique `K_(Δ + 1)`, whose
maximum 2-density is `(Δ + 2) / 2`: if every set `s` of vertices of `G` spans at most
`(Δ + 2) * #s / 2` edges, then the edges of `G` have a `2`-coloring without monochromatic
`(Δ + 1)`-cliques. For `Δ ≥ 3` the vertices split into two sets without `(Δ + 1)`-cliques, and
the edges inside these sets and the edges between them get different colors. For `Δ = 2` this is
Lemma 13 of Nenadov and Steger.

## Main statements

* `SimpleGraph.exists_monoCliqueFree_of_two_mul_le`: Theorem 7 of Nenadov and Steger for
  `K_(Δ + 1)`.
-/

public section

open Finset

namespace SimpleGraph

variable {V : Type*} [Finite V] {G : SimpleGraph V} [DecidableRel G.Adj]

/-- If `Δ ≥ 3` and every set `s` of vertices spans at most `(Δ + 2) * #s / 2` edges of `G`, then
the vertices of every set `s` have a `2`-coloring without monochromatic `(Δ + 1)`-cliques of `G`
inside `s`. -/
private lemma exists_vertex_coloring {Δ : ℕ} (hΔ : 3 ≤ Δ)
    (hG : ∀ s : Finset V, 2 * #{e ∈ s.sym2 | e ∈ G.edgeSet} ≤ (Δ + 2) * #s) (s : Finset V) :
    ∃ χ : V → Bool, ∀ t ⊆ s, G.IsNClique (Δ + 1) t → ∃ x ∈ t, ∃ y ∈ t, χ x ≠ χ y := by
  classical
  induction s using Finset.strongInduction with
  | H s ih =>
  rcases s.eq_empty_or_nonempty with rfl | hs
  · refine ⟨fun _ ↦ true, fun t ht hK ↦ ?_⟩
    simpa [subset_empty.1 ht] using hK.card_eq
  obtain ⟨v, hv, hdeg⟩ := exists_mem_card_mul_card_filter_adj_le (G := G) hs
  have hdeg : #{w ∈ s | G.Adj v w} ≤ Δ + 2 := by
    refine Nat.le_of_mul_le_mul_left ?_ (card_pos.2 hs)
    grw [hdeg, hG s, mul_comm]
  obtain ⟨χ, hχ⟩ := ih _ (erase_ssubset hv)
  obtain ⟨b, hb⟩ : ∃ b : Bool, #{w ∈ {w ∈ s | G.Adj v w} | χ w = b} < Δ := by
    by_contra h
    push Not at h
    have h₁ := h true
    have h₂ := h false
    have := card_filter_add_card_filter_not (s := {w ∈ s | G.Adj v w}) (χ · = true)
    simp only [Bool.not_eq_true] at this
    omega
  refine ⟨Function.update χ v b, fun t ht hK ↦ ?_⟩
  by_cases hvt : v ∈ t
  · by_contra h
    push Not at h
    refine hb.not_ge ?_
    rw [← Nat.add_sub_cancel Δ 1, ← hK.card_eq, ← card_erase_of_mem hvt]
    refine card_le_card fun w hw ↦ ?_
    obtain ⟨hwv, hw⟩ := mem_erase.1 hw
    have := h w hw v hvt
    simp only [Function.update_of_ne hwv, Function.update_self] at this
    exact mem_filter.2 ⟨mem_filter.2 ⟨ht hw, hK.isClique hvt hw hwv.symm⟩, this⟩
  · obtain ⟨x, hx, y, hy, hxy⟩ :=
      hχ t (fun w hw ↦ mem_erase.2 ⟨ne_of_mem_of_not_mem hw hvt, ht hw⟩) hK
    refine ⟨x, hx, y, hy, ?_⟩
    rwa [Function.update_of_ne (ne_of_mem_of_not_mem hx hvt),
      Function.update_of_ne (ne_of_mem_of_not_mem hy hvt)]

/-- **Theorem 7 of Nenadov and Steger** for `K_(Δ + 1)`. If `Δ ≥ 2` and every set `s` of
vertices spans at most `(Δ + 2) * #s / 2` edges of `G`, then some `2`-coloring of the pairs of
vertices has no monochromatic `(Δ + 1)`-clique of `G`. -/
theorem exists_monoCliqueFree_of_two_mul_le {Δ : ℕ} (hΔ : 2 ≤ Δ)
    (hG : ∀ s : Finset V, 2 * #{e ∈ s.sym2 | e ∈ G.edgeSet} ≤ (Δ + 2) * #s) :
    ∃ f : Sym2 V → Fin 2, G.MonoCliqueFree (Δ + 1) f := by
  obtain rfl | hΔ := hΔ.eq_or_lt
  · exact exists_monoCliqueFree_three_of_le_two_mul fun s ↦ by have := hG s; omega
  classical
  have := Fintype.ofFinite V
  obtain ⟨χ, hχ⟩ := exists_vertex_coloring hΔ hG univ
  refine ⟨Sym2.lift ⟨fun x y ↦ if χ x = χ y then 0 else 1, fun x y ↦ by simp only [eq_comm]⟩,
    fun t ht i ↦ ?_⟩
  by_cases hi : i = 0
  · obtain ⟨x, hx, y, hy, hxy⟩ := hχ t (subset_univ _) ht
    exact ⟨x, hx, y, hy, fun h ↦ hxy (h ▸ rfl), by simp [hxy, hi]⟩
  obtain ⟨a, ha, b, hb, c, hc, hab, hac, hbc⟩ := two_lt_card.1 (by rw [ht.card_eq]; omega)
  by_cases h₁ : χ a = χ b
  · exact ⟨a, ha, b, hb, hab, by simp [h₁, Ne.symm hi]⟩
  by_cases h₂ : χ a = χ c
  · exact ⟨a, ha, c, hc, hac, by simp [h₂, Ne.symm hi]⟩
  have h₃ : χ b = χ c := by
    revert h₁ h₂
    cases χ a <;> cases χ b <;> cases χ c <;> decide
  exact ⟨b, hb, c, hc, hbc, by simp [h₃, Ne.symm hi]⟩

end SimpleGraph
