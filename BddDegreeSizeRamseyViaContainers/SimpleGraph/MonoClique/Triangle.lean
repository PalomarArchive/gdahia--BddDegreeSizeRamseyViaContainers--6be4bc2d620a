/-
Copyright (c) 2026 Gabriel Dahia. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Gabriel Dahia
-/
module

public import BddDegreeSizeRamseyViaContainers.SimpleGraph.MonoClique.Basic
import Mathlib.Combinatorics.SimpleGraph.DegreeSum
import Mathlib.Tactic.Lemma
import Mathlib.Tactic.TypeStar

/-!
# Colorings of sparse graphs without monochromatic triangles

Lemma 13 of Nenadov and Steger: if every set `s` of vertices of `G` spans at most `2 * #s` edges,
then the edges of `G` have a `2`-coloring without monochromatic triangles.

## Main statements

* `SimpleGraph.exists_mem_card_mul_card_filter_adj_le`: some vertex of a nonempty set `s` has
  at most the average degree inside `s`.
* `SimpleGraph.exists_monoCliqueFree_three_of_le_two_mul`: Lemma 13 of Nenadov and Steger.
-/

public section

open Finset

namespace SimpleGraph

section

variable {V : Type*} {G : SimpleGraph V} [DecidableRel G.Adj]

/-- Twice the number of edges inside `s` is the sum over `s` of the degrees inside `s`. -/
private lemma two_mul_card_filter_mem_edgeSet [Finite V] (s : Finset V) :
    2 * #{e ∈ s.sym2 | e ∈ G.edgeSet} = ∑ v ∈ s, #{w ∈ s | G.Adj v w} := by
  classical
  have := Fintype.ofFinite V
  have h : #{e ∈ s.sym2 | e ∈ G.edgeSet} = #(G.induce (s : Set V)).edgeFinset := by
    rw [← card_map (Function.Embedding.subtype (· ∈ (s : Set V))).sym2Map]
    convert congrArg card (map_edgeFinset_induce (G := G) (s := (s : Set V))).symm using 3 <;>
      ext <;> simp [and_comm]
  rw [h, ← sum_degrees_eq_twice_card_edges,
    sum_subtype s (p := (· ∈ (s : Set V))) fun _ ↦ Iff.rfl]
  congr with x
  rw [← card_neighborFinset_eq_degree, ← card_map (Function.Embedding.subtype _)]
  convert congrArg card (map_neighborFinset_induce (G := G) (s := (s : Set V)) x) using 3 <;>
    ext <;> simp [and_comm]

/-- Some vertex of a nonempty set `s` has at most the average degree inside `s`. -/
lemma exists_mem_card_mul_card_filter_adj_le [Finite V] {s : Finset V} (hs : s.Nonempty) :
    ∃ v ∈ s, #s * #{w ∈ s | G.Adj v w} ≤ 2 * #{e ∈ s.sym2 | e ∈ G.edgeSet} := by
  obtain ⟨v, hv, hmin⟩ := exists_min_image s (fun v ↦ #{w ∈ s | G.Adj v w}) hs
  refine ⟨v, hv, ?_⟩
  rw [two_mul_card_filter_mem_edgeSet, ← smul_eq_mul]
  exact card_nsmul_le_sum _ _ _ hmin

/-- No triangle of `G` with vertices in `s` is monochromatic under `f`. -/
private def NoMonoTriangleOn (G : SimpleGraph V) (s : Finset V) (f : Sym2 V → Fin 2) : Prop :=
  ∀ a ∈ s, ∀ b ∈ s, ∀ c ∈ s, G.Adj a b → G.Adj a c → G.Adj b c →
    f s(a, b) = f s(a, c) → f s(a, b) ≠ f s(b, c)

/-- The colors of the edges from a new vertex to the four vertices of `K_4` minus the edge `pq`
can be chosen so that no monochromatic triangle through the new vertex appears. -/
private lemma exists_fin_two_extension (crw cpr cpw cqr cqw : Fin 2) :
    ∃ gr gw gp gq : Fin 2, ¬(gr = crw ∧ gw = crw) ∧ ¬(gp = cpr ∧ gr = cpr) ∧
      ¬(gp = cpw ∧ gw = cpw) ∧ ¬(gq = cqr ∧ gr = cqr) ∧ ¬(gq = cqw ∧ gw = cqw) := by
  fin_cases crw <;> fin_cases cpr <;> fin_cases cpw <;> fin_cases cqr <;> fin_cases cqw <;> decide

variable [DecidableEq V]

omit [DecidableRel G.Adj] in
/-- If `p` and `q` are not adjacent, then the edges from a new vertex to `r`, `w`, `p` and `q`
can be colored so that no monochromatic triangle through the new vertex appears. -/
private lemma exists_extension (c : Sym2 V → Fin 2) {r w p q : V} (hpq : ¬G.Adj p q) :
    ∃ g : V → Fin 2, ∀ x ∈ ({r, w, p, q} : Finset V), ∀ y ∈ ({r, w, p, q} : Finset V),
      G.Adj x y → g x = c s(x, y) → g y ≠ c s(x, y) := by
  obtain ⟨gr, gw, gp, gq, h₁, h₂, h₃, h₄, h₅⟩ :=
    exists_fin_two_extension (c s(r, w)) (c s(p, r)) (c s(p, w)) (c s(q, r)) (c s(q, w))
  refine ⟨fun x ↦ if x = r then gr else if x = w then gw else if x = p then gp else gq, ?_⟩
  simp only [mem_insert, mem_singleton]
  rintro x (rfl | rfl | rfl | rfl) y (rfl | rfl | rfl | rfl) hxy <;>
    split_ifs <;> subst_vars <;>
    first | exact absurd hxy (G.irrefl) | exact absurd hxy hpq | exact absurd hxy.symm hpq |
      grind [Sym2.eq_swap]

omit [DecidableRel G.Adj] in
/-- A set with at most two elements lies inside a pair. -/
private lemma exists_subset_pair {t : Finset V} (ht : #t ≤ 2) (v : V) :
    ∃ r w : V, t ⊆ {r, w} := by
  rcases (by omega : #t = 0 ∨ #t = 1 ∨ #t = 2) with h | h | h
  · exact ⟨v, v, by simp [card_eq_zero.1 h]⟩
  · obtain ⟨a, rfl⟩ := card_eq_one.1 h
    exact ⟨a, a, by simp⟩
  · obtain ⟨a, b, -, rfl⟩ := card_eq_two.1 h
    exact ⟨a, b, subset_rfl⟩

omit [DecidableRel G.Adj] in
/-- A set of at most four vertices that is not a `4`-clique lies inside a set `{r, w, p, q}`
with `p` and `q` not adjacent. -/
private lemma exists_subset_quad {N : Finset V} (hN : #N ≤ 4) (hK : ¬G.IsNClique 4 N) (v : V) :
    ∃ r w p q : V, ¬G.Adj p q ∧ N ⊆ {r, w, p, q} := by
  obtain ⟨p, q, hpq, hp, hq⟩ : ∃ p q, ¬G.Adj p q ∧ (N.Nonempty → p ∈ N) ∧
      (#N ≤ 2 ∨ p ≠ q ∧ q ∈ N ∨ q = p ∧ #N ≤ 3) := by
    by_cases hc : G.IsClique (N : Set V)
    · rcases N.eq_empty_or_nonempty with rfl | ⟨p, hp⟩
      · exact ⟨v, v, G.irrefl, by simp, by simp⟩
      · refine ⟨p, p, G.irrefl, fun _ ↦ hp, Or.inr (Or.inr ⟨rfl, ?_⟩)⟩
        by_contra h
        exact hK ⟨hc, by omega⟩
    · simp only [IsClique, Set.Pairwise, mem_coe, not_forall] at hc
      obtain ⟨p, hp, q, hq, hne, hpq⟩ := hc
      exact ⟨p, q, hpq, fun _ ↦ hp, Or.inr (Or.inl ⟨hne, hq⟩)⟩
  obtain ⟨r, w, hrw⟩ := exists_subset_pair (t := N \ {p, q}) (by
    rcases N.eq_empty_or_nonempty with rfl | hne
    · simp
    have hp := hp hne
    rcases hq with h | ⟨hne, hq⟩ | ⟨rfl, h⟩
    · grw [card_le_card sdiff_subset, h]
    · rw [card_sdiff_of_subset (by simp [insert_subset_iff, hp, hq]), card_pair hne]
      omega
    · rw [pair_eq_singleton, card_sdiff_of_subset (by simpa), card_singleton]
      omega) v
  refine ⟨r, w, p, q, hpq, fun x hx ↦ ?_⟩
  by_cases hx' : x ∈ ({p, q} : Finset V)
  · simp only [mem_insert, mem_singleton] at hx' ⊢
    tauto
  · have := hrw (mem_sdiff.2 ⟨hx, hx'⟩)
    simp only [mem_insert, mem_singleton] at this ⊢
    tauto

/-- A coloring without monochromatic triangles inside `s.erase v` extends to `s` if `v` has at
most four neighbors in `s` and these neighbors do not form a `4`-clique. -/
private lemma NoMonoTriangleOn.exists_of_erase {s : Finset V} {v : V} {f : Sym2 V → Fin 2}
    (hf : NoMonoTriangleOn G (s.erase v) f) (h4 : #{w ∈ s | G.Adj v w} ≤ 4)
    (hK : ¬G.IsNClique 4 {w ∈ s | G.Adj v w}) : ∃ f', NoMonoTriangleOn G s f' := by
  obtain ⟨r, w, p, q, hpq, hN⟩ := exists_subset_quad h4 hK v
  obtain ⟨g, hg⟩ := exists_extension f (r := r) (w := w) hpq
  have hg' : ∀ x ∈ s, ∀ y ∈ s, G.Adj v x → G.Adj v y → G.Adj x y → g x = f s(x, y) →
      g y ≠ f s(x, y) := fun x hx y hy hvx hvy ↦
    hg x (hN (by simp [hx, hvx])) y (hN (by simp [hy, hvy]))
  refine ⟨Sym2.lift ⟨fun x y ↦ if x = v then g y else if y = v then g x else f s(x, y),
    fun x y ↦ by grind [Sym2.eq_swap]⟩, ?_⟩
  intro a ha b hb c hc hab hac hbc
  simp only [Sym2.lift_mk]
  rcases eq_or_ne a v with rfl | hav
  · simp only [(G.ne_of_adj hab).symm, (G.ne_of_adj hac).symm, ↓reduceIte]
    exact fun h₁ h₂ ↦ hg' b hb c hc hab hac hbc h₂ (h₁ ▸ h₂)
  rcases eq_or_ne b v with rfl | hbv
  · simp only [hav, (G.ne_of_adj hbc).symm, ↓reduceIte]
    exact fun h₁ h₂ ↦ hg' a ha c hc hab.symm hbc hac h₁ (h₂ ▸ h₁)
  rcases eq_or_ne c v with rfl | hcv
  · simp only [hav, hbv, ↓reduceIte]
    exact fun h₁ h₂ ↦ hg' a ha b hb hac.symm hbc.symm hab h₁.symm h₂.symm
  simp only [hav, hbv, hcv, ↓reduceIte]
  exact hf a (mem_erase.2 ⟨hav, ha⟩) b (mem_erase.2 ⟨hbv, hb⟩) c (mem_erase.2 ⟨hcv, hc⟩) hab hac
    hbc

/-- The coloring of the pairs of `Fin 5` whose color classes are the pentagon `i ~ i + 1` and the
pentagram `i ~ i + 2`. -/
private def pentagonColor (i j : Fin 5) : Fin 2 := if j = i + 1 ∨ i = j + 1 then 0 else 1

/-- The coloring `pentagonColor` is symmetric. -/
private lemma pentagonColor_comm (i j : Fin 5) : pentagonColor i j = pentagonColor j i := by
  simp only [pentagonColor, or_comm]

/-- Neither the pentagon nor the pentagram contains a triangle. -/
private lemma pentagonColor_ne {a b c : Fin 5} (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c)
    (h : pentagonColor a b = pentagonColor a c) : pentagonColor a b ≠ pentagonColor b c := by
  revert a b c
  decide

omit [DecidableRel G.Adj] in
/-- A coloring without monochromatic triangles inside `s \ T` extends to `s` if `T` has five
vertices and no edge of `G` joins `T` to `s \ T`. -/
private lemma NoMonoTriangleOn.exists_of_sdiff {s T : Finset V} {f : Sym2 V → Fin 2}
    (hf : NoMonoTriangleOn G (s \ T) f) (hT : #T = 5)
    (hTs : ∀ x ∈ T, ∀ y ∈ s, G.Adj x y → y ∈ T) : ∃ f', NoMonoTriangleOn G s f' := by
  let e := T.equivFinOfCardEq hT
  let ι : V → Fin 5 := fun x ↦ if h : x ∈ T then e ⟨x, h⟩ else 0
  have hι : ∀ x ∈ T, ∀ y ∈ T, G.Adj x y → ι x ≠ ι y := fun x hx y hy hxy h ↦
    G.ne_of_adj hxy (by simpa [ι, hx, hy] using h)
  refine ⟨Sym2.lift ⟨fun x y ↦ if x ∈ T ∧ y ∈ T then pentagonColor (ι x) (ι y) else f s(x, y),
    fun x y ↦ by simp only [and_comm, pentagonColor_comm, Sym2.eq_swap]⟩, ?_⟩
  intro a ha b hb c hc hab hac hbc
  simp only [Sym2.lift_mk]
  by_cases haT : a ∈ T
  · have hbT := hTs a haT b hb hab
    have hcT := hTs a haT c hc hac
    simp only [haT, hbT, hcT, and_self, ↓reduceIte]
    exact pentagonColor_ne (hι a haT b hbT hab) (hι a haT c hcT hac) (hι b hbT c hcT hbc)
  · have hbT : b ∉ T := fun hbT ↦ haT (hTs b hbT a ha hab.symm)
    have hcT : c ∉ T := fun hcT ↦ haT (hTs c hcT a ha hac.symm)
    simp only [haT, hbT, hcT, and_false, ↓reduceIte]
    exact hf a (mem_sdiff.2 ⟨ha, haT⟩) b (mem_sdiff.2 ⟨hb, hbT⟩) c (mem_sdiff.2 ⟨hc, hcT⟩) hab
      hac hbc

omit [DecidableEq V] in
/-- If no vertex of `s` has at most four neighbors in `s` that do not form a `4`-clique, then the
neighbors in `s` of every vertex of `s` form a `4`-clique. -/
private lemma isNClique_four_filter_adj [Finite V]
    (hG : ∀ s : Finset V, #{e ∈ s.sym2 | e ∈ G.edgeSet} ≤ 2 * #s) {s : Finset V}
    (hs : ∀ v ∈ s, #{w ∈ s | G.Adj v w} ≤ 4 → G.IsNClique 4 {w ∈ s | G.Adj v w}) {v : V}
    (hv : v ∈ s) : G.IsNClique 4 {w ∈ s | G.Adj v w} := by
  classical
  have h4 : ∀ w ∈ s, 4 ≤ #{x ∈ s | G.Adj w x} := fun w hw ↦ by
    by_contra h
    have := (hs w hw (by omega)).card_eq
    omega
  apply hs v hv
  have hsum := two_mul_card_filter_mem_edgeSet (G := G) s
  rw [← add_sum_erase s _ hv] at hsum
  have := card_nsmul_le_sum (s.erase v) (fun w ↦ #{x ∈ s | G.Adj w x}) 4
    fun w hw ↦ h4 w (mem_of_mem_erase hw)
  rw [card_erase_of_mem hv, smul_eq_mul] at this
  have := hG s
  have := card_pos.2 ⟨v, hv⟩
  omega

/-- If the neighbors in `s` of every vertex of `s` form a `4`-clique, then no edge of `G` joins
the closed neighborhood of `v` in `s` to the rest of `s`. -/
private lemma mem_insert_filter_adj_of_adj {s : Finset V}
    (hK : ∀ v ∈ s, G.IsNClique 4 {w ∈ s | G.Adj v w}) {v x y : V} (hv : v ∈ s)
    (hx : x ∈ insert v {w ∈ s | G.Adj v w}) (hy : y ∈ s) (hxy : G.Adj x y) :
    y ∈ insert v {w ∈ s | G.Adj v w} := by
  rcases mem_insert.1 hx with rfl | hx
  · exact mem_insert_of_mem (mem_filter.2 ⟨hy, hxy⟩)
  have hxs := mem_filter.1 hx
  have hsub : insert v ({w ∈ s | G.Adj v w}.erase x) ⊆ {w ∈ s | G.Adj x w} := by
    intro z hz
    rcases mem_insert.1 hz with rfl | hz
    · exact mem_filter.2 ⟨hv, hxs.2.symm⟩
    obtain ⟨hzx, hz⟩ := mem_erase.1 hz
    exact mem_filter.2 ⟨(mem_filter.1 hz).1, (hK v hv).isClique hx hz hzx.symm⟩
  have heq := eq_of_subset_of_card_le hsub (by
    rw [(hK x hxs.1).card_eq, card_insert_of_notMem (by simp), card_erase_of_mem hx,
      (hK v hv).card_eq])
  have := heq ▸ mem_filter.2 ⟨hy, hxy⟩
  rcases mem_insert.1 this with h | h
  · exact h ▸ mem_insert_self _ _
  · exact mem_insert_of_mem (mem_of_mem_erase h)

omit [DecidableEq V] in
/-- If every set `s` of vertices spans at most `2 * #s` edges of `G`, then for every set `s` some
coloring has no monochromatic triangle of `G` inside `s`. -/
private lemma exists_noMonoTriangleOn [Finite V]
    (hG : ∀ s : Finset V, #{e ∈ s.sym2 | e ∈ G.edgeSet} ≤ 2 * #s) (s : Finset V) :
    ∃ f, NoMonoTriangleOn G s f := by
  classical
  induction s using Finset.strongInduction with
  | H s ih =>
  rcases s.eq_empty_or_nonempty with rfl | ⟨v, hv⟩
  · exact ⟨0, by simp [NoMonoTriangleOn]⟩
  by_cases hs : ∃ v ∈ s, #{w ∈ s | G.Adj v w} ≤ 4 ∧ ¬G.IsNClique 4 {w ∈ s | G.Adj v w}
  · obtain ⟨v, hv, h4, hK⟩ := hs
    obtain ⟨f, hf⟩ := ih _ (erase_ssubset hv)
    exact hf.exists_of_erase h4 hK
  push Not at hs
  have hK := fun w hw ↦ isNClique_four_filter_adj hG hs (v := w) hw
  have hT : insert v {w ∈ s | G.Adj v w} ⊆ s := insert_subset hv (filter_subset _ _)
  obtain ⟨f, hf⟩ := ih _ (sdiff_ssubset hT (insert_nonempty _ _))
  refine hf.exists_of_sdiff ?_ fun x hx y hy hxy ↦ mem_insert_filter_adj_of_adj hK hv hx hy hxy
  rw [card_insert_of_notMem (by simp), (hK v hv).card_eq]

end

variable {V : Type*} [Finite V] {G : SimpleGraph V} [DecidableRel G.Adj]

/-- **Lemma 13 of Nenadov and Steger.** If every set `s` of vertices spans at most `2 * #s` edges
of `G`, then some `2`-coloring of the pairs of vertices has no monochromatic triangle of `G`. -/
theorem exists_monoCliqueFree_three_of_le_two_mul
    (hG : ∀ s : Finset V, #{e ∈ s.sym2 | e ∈ G.edgeSet} ≤ 2 * #s) :
    ∃ f : Sym2 V → Fin 2, G.MonoCliqueFree 3 f := by
  classical
  have := Fintype.ofFinite V
  obtain ⟨f, hf⟩ := exists_noMonoTriangleOn hG univ
  refine ⟨f, fun t ht i ↦ ?_⟩
  obtain ⟨a, b, c, hab, hac, hbc, rfl⟩ := is3Clique_iff.1 ht
  by_contra h
  push Not at h
  have hab' := h a (by simp) b (by simp) (G.ne_of_adj hab)
  have hac' := h a (by simp) c (by simp) (G.ne_of_adj hac)
  have hbc' := h b (by simp) c (by simp) (G.ne_of_adj hbc)
  exact hf a (mem_univ _) b (mem_univ _) c (mem_univ _) hab hac hbc (hab'.trans hac'.symm)
    (hab'.trans hbc'.symm)

end SimpleGraph
