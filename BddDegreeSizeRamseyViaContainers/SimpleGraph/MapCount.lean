/-
Copyright (c) 2026 Gabriel Dahia. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Gabriel Dahia
-/
module

public import Mathlib.Data.Set.Card
import HypergraphRemovalLemma.MapCount
import Mathlib.Data.Set.Card.Arithmetic
import Mathlib.Tactic.Lemma
import Mathlib.Tactic.TypeStar

/-!
# Maps whose range contains a given set

## Main statements

* `BddDegreeSizeRamseyViaContainers.card_le_of_coe_subset_range`: a set in the range of a map
  `Fin d → V` has at most `d` elements.
* `BddDegreeSizeRamseyViaContainers.ncard_setOf_subset_range_le`: at most
  `d ^ #U * |V| ^ (d - #U)` maps `Fin d → V` have a range that contains the finite set `U`.
-/

public section

open Finset Function

namespace BddDegreeSizeRamseyViaContainers

variable {V : Type*} {d : ℕ}

/-- A set in the range of a map `Fin d → V` has at most `d` elements. -/
lemma card_le_of_coe_subset_range {U : Finset V} {φ : Fin d → V} (h : ↑U ⊆ Set.range φ) :
    #U ≤ d := by
  classical
  rw [← Set.image_univ, ← coe_univ, ← coe_image, coe_subset] at h
  grw [h, card_image_le, card_univ, Fintype.card_fin]

variable [Fintype V]

/-- For a map `σ : U → Fin d`, at most `|V| ^ (d - #U)` maps `φ : Fin d → V` satisfy
`φ (σ u) = u` for every `u ∈ U`. -/
private lemma ncard_setOf_forall_apply_eq_le {U : Finset V} (σ : U → Fin d) :
    {φ : Fin d → V | ∀ u, φ (σ u) = u}.ncard ≤ Fintype.card V ^ (d - #U) := by
  classical
  obtain h | ⟨φ, hφ⟩ := Set.eq_empty_or_nonempty {φ : Fin d → V | ∀ u, φ (σ u) = u}
  · rw [h]
    simp
  rw [← HypergraphRemovalLemma.ncard_restrict_image_mul (s := univ.image σ)
    (by grind [DependsOn]), Fintype.card_fin,
    card_image_of_injective _ fun u u' h ↦ Subtype.ext (by grind), card_univ, Fintype.card_coe]
  apply mul_le_of_le_one_left (Nat.zero_le _)
  rw [Set.ncard_le_one_iff (Set.toFinite _)]
  rintro _ _ ⟨φ, hφ, rfl⟩ ⟨ψ, hψ, rfl⟩
  ext ⟨i, hi⟩
  obtain ⟨u, -, rfl⟩ := mem_image.1 hi
  simp_all

/-- At most `d ^ #U * |V| ^ (d - #U)` maps `Fin d → V` have a range that contains `U`. -/
lemma ncard_setOf_subset_range_le (U : Finset V) (d : ℕ) :
    {φ : Fin d → V | ↑U ⊆ Set.range φ}.ncard ≤ d ^ #U * Fintype.card V ^ (d - #U) := by
  classical
  grw [Set.ncard_le_ncard (t := ⋃ σ : U → Fin d, {φ : Fin d → V | ∀ u, φ (σ u) = u}) ?_
    (Set.toFinite _), Set.ncard_iUnion_le_of_fintype]
  · grw [sum_le_card_nsmul _ _ _ fun σ _ ↦ ncard_setOf_forall_apply_eq_le σ]
    simp
  intro φ hφ
  choose σ hσ using fun u : U ↦ hφ u.prop
  exact Set.mem_iUnion.2 ⟨σ, hσ⟩

end BddDegreeSizeRamseyViaContainers
