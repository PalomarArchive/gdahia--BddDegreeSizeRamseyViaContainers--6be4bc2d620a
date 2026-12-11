/-
Copyright (c) 2026 Gabriel Dahia. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Gabriel Dahia
-/
module

public import BddDegreeSizeRamseyViaContainers.Basic
public import BddDegreeSizeRamseyViaContainers.SimpleGraph.MonoClique.Basic
public import Mathlib.Probability.Combinatorics.BinomialRandomGraph.Defs
import BddDegreeSizeRamseyViaContainers.Computability.Ackermann
import BddDegreeSizeRamseyViaContainers.Probability.Binomial
import BddDegreeSizeRamseyViaContainers.RandomRamsey.Count
import BddDegreeSizeRamseyViaContainers.RandomRamsey.Process
import Mathlib.Tactic.Lemma
import Mathlib.Tactic.TypeStar

/-!
# The 0-statement of the random Ramsey theorem for cliques

The 0-statement of the random Ramsey theorem of Rödl and Ruciński for `K_(Δ + 1)`, whose maximum
2-density is `(Δ + 2) / 2`, with the proof of Nenadov and Steger: if
`p ≤ c Δ * N ^ (-2 / (Δ + 2))`, then the edges of `G(N, p)` have a `2`-coloring without
monochromatic `(Δ + 1)`-cliques with probability at least `1 - N ^ (-1 / (Δ + 2)) / c Δ`.

The first moment method excludes three events, each of probability `O(N ^ (-1 / (Δ + 2)))`: a set
of at most `(Δ + 1) * L (Δ + 1)` vertices spanning too many edges, a building sequence whose last
step is its `ξ (Δ + 1)`-th degenerate step, and a long building sequence with fewer degenerate
steps. Outside these events, `BddDegreeSizeRamseyViaContainers.RandomRamsey.Process` gives the
coloring.

## Main statements

* `BddDegreeSizeRamseyViaContainers.binomialRandom_real_not_exists_monoCliqueFree_le`: the
  0-statement of the random Ramsey theorem for `K_(Δ + 1)`.
-/

public section

open Finset Real unitInterval
open scoped SimpleGraph

namespace BddDegreeSizeRamseyViaContainers

open RandomRamsey SimpleGraph MeasureTheory

/-- The exponent `ξ (Δ + 1) * (Δ + 2) + 1` of `ℓ + 1` in the bounds for building sequences. -/
private def logExp (Δ : ℕ) : ℕ := ξ (Δ + 1) * (Δ + 2) + 1

/-- The exponent `logExp Δ * (Δ + 2)`. The proof writes `N = u ^ rootExp Δ`, so that
`N ^ (1 / (Δ + 2)) = u ^ logExp Δ`. -/
private def rootExp (Δ : ℕ) : ℕ := logExp Δ * (Δ + 2)

/-- The constant `A` such that the length `ℓ` of the building sequences satisfies
`ℓ + 1 ≤ A * N ^ (1 / rootExp Δ)`. -/
private def lenConst (Δ : ℕ) : ℕ := 2 * (L (Δ + 1) + ξ (Δ + 1) + 1 + rootExp Δ * (Δ + 2))

/-- The constant in the bound for the probability that a set of at most `(Δ + 1) * L (Δ + 1)`
vertices spans too many edges. -/
private def denseConst (Δ : ℕ) : ℕ :=
  ((Δ + 1) * L (Δ + 1) + 1) * 2 ^ (((Δ + 1) * L (Δ + 1) + 1) ^ 2)

/-- The constant in the bound for the probability of the two kinds of building sequences. -/
private def seqConst (Δ : ℕ) : ℕ :=
  (ξ (Δ + 1) + 1) * (2 * (L (Δ + 1) * (Δ + 1)) ^ 2) ^ L (Δ + 1) *
    ((Δ + 1) ^ (Δ + 2)) ^ ξ (Δ + 1) * lenConst Δ ^ logExp Δ

/-- `2 * (n + 1).choose 2 = (n + 1) * n`. -/
private lemma two_mul_choose_two (n : ℕ) : 2 * (n + 1).choose 2 = (n + 1) * n := by
  rw [Nat.choose_two_right, Nat.add_sub_cancel]
  exact Nat.mul_div_cancel' (by simpa [mul_comm] using (Nat.even_mul_succ_self n).two_dvd)

/-- `2 * (Δ + 1).choose 2 * c Δ ≤ 1`. -/
private lemma two_mul_choose_two_mul_c_le {Δ : ℕ} : 2 * (Δ + 1).choose 2 * c Δ ≤ 1 := by
  have hpos : (0 : ℝ) < ack 64 Δ := Nat.cast_pos.2 (ack_pos _ _)
  rw [c, mul_one_div, div_le_one hpos]
  have hk : (Δ + 1 : ℝ) ≤ ack 0 Δ := le_ack_zero le_rfl
  have h : 2 * (Δ + 1).choose 2 ≤ (Δ + 1) * (Δ + 1) := by
    rw [two_mul_choose_two]
    exact Nat.mul_le_mul_left _ (Nat.le_succ _)
  calc (2 * (Δ + 1).choose 2 : ℝ) ≤ (Δ + 1) * (Δ + 1) := by exact_mod_cast h
    _ ≤ ack 64 Δ := le_ack_of_le (mul_le_ack (by positivity) hk hk) (by omega)

/-- `0 ≤ c Δ`. -/
private lemma c_nonneg {Δ : ℕ} : 0 ≤ c Δ := by
  unfold c
  positivity

/-- `c Δ ≤ 1`. -/
private lemma c_le_one {Δ : ℕ} : c Δ ≤ 1 := by
  have h : (1 : ℝ) ≤ ack 64 Δ := by exact_mod_cast ack_pos 64 Δ
  exact div_le_one_of_le₀ h (by positivity)

/-- `denseConst Δ + seqConst Δ ≤ ack 64 Δ`. -/
private lemma denseConst_add_seqConst_le {Δ : ℕ} (hΔ : 1 ≤ Δ) :
    (denseConst Δ + seqConst Δ : ℝ) ≤ ack 64 Δ := by
  have h4 {x : ℝ} (hx : x ≤ 65533) : x ≤ ack 4 Δ := le_ack_four hΔ hx
  have hk : (Δ + 1 : ℝ) ≤ ack 0 Δ := le_ack_zero le_rfl
  have hk₂ : (Δ + 2 : ℝ) ≤ ack 1 Δ := by
    rw [ack_one]
    push_cast
    exact le_rfl
  have hξ : (ξ (Δ + 1) : ℝ) ≤ ack 4 Δ := by
    rw [show (ξ (Δ + 1) : ℝ) = (Δ + 2) * (Δ + 2) by simp only [ξ]; push_cast; ring]
    exact le_ack_of_le (mul_le_ack (by positivity) hk₂ hk₂) (by omega)
  have hE : ((Δ + 1).choose 2 : ℝ) ≤ ack 3 Δ := by
    have h : (Δ + 1).choose 2 ≤ (Δ + 1) * (Δ + 1) := (Nat.choose_le_pow _ _).trans (by ring_nf; rfl)
    calc ((Δ + 1).choose 2 : ℝ) ≤ (Δ + 1) * (Δ + 1) := by exact_mod_cast h
      _ ≤ ack 3 Δ := le_ack_of_le (mul_le_ack (by positivity) hk hk) (by omega)
  have hL : (L (Δ + 1) : ℝ) ≤ ack 12 Δ := by
    have h : L (Δ + 1) ≤ ξ (Δ + 1) * (1 + (Δ + 1).choose 2 * (Δ + 2)) := by
      unfold L
      gcongr
      omega
    calc (L (Δ + 1) : ℝ) ≤ ξ (Δ + 1) * (1 + (Δ + 1).choose 2 * (Δ + 2)) := by exact_mod_cast h
      _ ≤ ack 12 Δ := le_ack_of_le (mul_le_ack (by positivity) hξ
          (add_le_ack (h4 (by norm_num)) (mul_le_ack (by positivity) hE hk₂))) (by omega)
  have hV : ((Δ + 1) * L (Δ + 1) + 1 : ℝ) ≤ ack 18 Δ :=
    le_ack_of_le (add_le_ack (mul_le_ack (by positivity) hk hL) (h4 (by norm_num))) (by omega)
  have hsq : ((Δ + 1) * L (Δ + 1) + 1) ^ 2 ≤ ack 21 Δ := by
    have h := le_ack_of_le (mul_le_ack (by positivity) hV hV) (m' := 21) (by omega)
    rw [← sq] at h
    exact_mod_cast h
  have h2 : (2 : ℝ) ^ (((Δ + 1) * L (Δ + 1) + 1) ^ 2) ≤ ack 23 Δ := by
    exact_mod_cast (two_pow_le_ack_three _).trans ((ack_le_ack_max_add_two hsq).trans
      (ack_mono_left Δ (by omega : max 3 21 + 2 ≤ 23)))
  have hD : (denseConst Δ : ℝ) ≤ ack 26 Δ := by
    unfold denseConst
    push_cast
    exact le_ack_of_le (mul_le_ack (by positivity) hV h2) (by omega)
  have hP : (logExp Δ : ℝ) ≤ ack 10 Δ := by
    unfold logExp
    push_cast
    exact le_ack_of_le (add_le_ack (mul_le_ack (by positivity) hξ hk₂) (h4 (by norm_num)))
      (by omega)
  have hR : (rootExp Δ * (Δ + 2) : ℝ) ≤ ack 16 Δ := by
    unfold rootExp
    push_cast
    exact le_ack_of_le (mul_le_ack (by positivity) (mul_le_ack (by positivity) hP hk₂) hk₂)
      (by omega)
  have hA : (lenConst Δ : ℝ) ≤ ack 24 Δ := by
    unfold lenConst
    push_cast
    exact le_ack_of_le (mul_le_ack (by norm_num) (h4 (by norm_num))
      (add_le_ack (add_le_ack (add_le_ack hL hξ) (h4 (by norm_num))) hR)) (by omega)
  have hW : (2 * ((L (Δ + 1) : ℝ) * (Δ + 1)) ^ 2) ^ L (Δ + 1) ≤ ack 26 Δ := by
    have hLk : ((L (Δ + 1) : ℝ) * (Δ + 1)) ≤ ack 15 Δ :=
      le_ack_of_le (mul_le_ack (by positivity) hL hk) (by omega)
    have h := le_ack_of_le (mul_le_ack (by positivity) hLk hLk) (m' := 18) (by omega)
    rw [← sq] at h
    exact le_ack_of_le (pow_le_ack (by positivity)
      (le_ack_of_le (mul_le_ack (by norm_num) (h4 (by norm_num)) h) (m' := 21) (by omega)) hL)
      (by omega)
  have hK : (((Δ + 1 : ℝ) ^ (Δ + 2)) ^ ξ (Δ + 1)) ≤ ack 11 Δ :=
    le_ack_of_le (pow_le_ack (by positivity) (le_ack_of_le (pow_le_ack (by positivity) hk
      (by push_cast; exact hk₂)) (m' := 6) (by omega)) hξ) (by omega)
  have hS : (seqConst Δ : ℝ) ≤ ack 35 Δ := by
    unfold seqConst
    push_cast
    exact le_ack_of_le (mul_le_ack (by positivity) (mul_le_ack (by positivity)
      (mul_le_ack (by positivity) (add_le_ack hξ (h4 (by norm_num))) hW) hK)
      (pow_le_ack (by positivity) hA hP)) (by omega)
  exact le_ack_of_le (add_le_ack hD hS) (by omega)

/-- If `1 ≤ t`, `0 ≤ q ≤ 1 / t ^ 2` and `a + 1 ≤ 2 * e`, then `t ^ a * q ^ e ≤ t⁻¹`. -/
private lemma pow_mul_pow_le_inv {t q : ℝ} (ht : 1 ≤ t) (hq₀ : 0 ≤ q) (hq : q ≤ 1 / t ^ 2)
    {a e : ℕ} (hae : a + 1 ≤ 2 * e) : t ^ a * q ^ e ≤ t⁻¹ := by
  have ht₀ : 0 < t := by linarith
  calc t ^ a * q ^ e ≤ t ^ a * (1 / t ^ 2) ^ e := by gcongr
    _ = t ^ a / t ^ (2 * e) := by rw [one_div_pow, ← pow_mul, mul_one_div]
    _ ≤ t ^ a / t ^ (a + 1) :=
        div_le_div_of_nonneg_left (by positivity) (by positivity) (pow_le_pow_right₀ ht hae)
    _ = t⁻¹ := by
        rw [pow_succ]
        field_simp

/-- The condition on the regular steps of the first moment bounds for building sequences of
`(Δ + 1)`-sets in `G(N, q)`, for `N = t ^ (Δ + 2)` and `q ≤ c / t ^ 2`. -/
private lemma choose_mul_pow_mul_pow_le {Δ : ℕ} (hΔ : 2 ≤ Δ) {t q c n : ℝ} (ht : 1 ≤ t)
    (hn : n = t ^ (Δ + 2)) (hc₀ : 0 ≤ c) (hc : 2 * (Δ + 1).choose 2 * c ≤ 1) (hq₀ : 0 ≤ q)
    (hq : q ≤ c / t ^ 2) :
    (Δ + 1).choose 2 * n ^ (Δ + 1 - 2) * q ^ ((Δ + 1).choose 2 - 1) ≤ 1 / 2 := by
  have h2E := two_mul_choose_two Δ
  set E := (Δ + 1).choose 2
  have hE₃ : 3 ≤ E := by nlinarith
  have hexp : (Δ + 2) * (Δ + 1 - 2) = 2 * (E - 1) := by
    zify [hE₃.trans' (by norm_num : 1 ≤ 3), (by omega : 2 ≤ Δ + 1)] at h2E ⊢
    linear_combination -h2E
  have hc₁ : c ≤ 1 := by
    have : (3 : ℝ) ≤ E := by exact_mod_cast hE₃
    nlinarith
  have ht₀ : 0 < t := by linarith
  have hn₀ : 0 ≤ n := hn ▸ by positivity
  calc E * n ^ (Δ + 1 - 2) * q ^ (E - 1) ≤ E * n ^ (Δ + 1 - 2) * (c / t ^ 2) ^ (E - 1) := by
        gcongr
    _ = E * c ^ (E - 1) := by
        rw [hn, ← pow_mul, hexp, pow_mul, div_pow]
        field_simp
    _ ≤ E * c := by
        gcongr
        exact pow_le_of_le_one hc₀ hc₁ (by omega)
    _ ≤ 1 / 2 := by linarith

/-- The condition on the degenerate steps of the first moment bounds for building sequences of
`(Δ + 1)`-sets in `G(N, q)` with `D = t⁻¹`, for `N = t ^ (Δ + 2)` and `q ≤ 1 / t ^ 2`. -/
private lemma pow_mul_pow_max_le {Δ j : ℕ} (hj : 3 ≤ j) (hjΔ : j ≤ Δ + 1) {t q n : ℝ}
    (ht : 1 ≤ t) (hn : n = t ^ (Δ + 2)) (hq₀ : 0 ≤ q) (hq : q ≤ 1 / t ^ 2) :
    n ^ (Δ + 1 - j) * q ^ max ((Δ + 1).choose 2 - j.choose 2) 1 ≤ t⁻¹ := by
  rw [hn, ← pow_mul]
  refine pow_mul_pow_le_inv ht hq₀ hq ?_
  obtain ⟨i, rfl⟩ : ∃ i, j = i + 1 := ⟨j - 1, by omega⟩
  obtain ⟨d, rfl⟩ : ∃ d, Δ = i + d := ⟨Δ - i, by omega⟩
  rcases Nat.eq_zero_or_pos d with rfl | hd
  · have := le_max_right ((i + 0 + 1).choose 2 - (i + 1).choose 2) 1
    rw [show i + 0 + 1 - (i + 1) = 0 by omega]
    omega
  · have h₁ := two_mul_choose_two (i + d)
    have h₂ := two_mul_choose_two i
    have h₃ : (i + 1).choose 2 ≤ (i + d + 1).choose 2 := Nat.choose_le_choose 2 (by omega)
    refine le_trans ?_ (Nat.mul_le_mul_left 2 (le_max_left _ _))
    rw [show i + d + 1 - (i + 1) = d by omega, Nat.mul_sub, h₁, h₂]
    apply Nat.le_sub_of_add_le
    nlinarith [Nat.mul_le_mul (by omega : 2 ≤ i) (le_refl d)]

/-- `G(V, p)` contains a graph with the edges in `A`, none of which is a loop, with probability
`p ^ #A`. -/
private lemma binomialRandom_real_fromEdgeSet_le {V : Type*} [Finite V] (p : I)
    {A : Finset (Sym2 V)} (hA : ∀ e ∈ A, ¬ e.IsDiag) :
    G(V, p).real {G | fromEdgeSet ↑A ≤ G} = (p : ℝ) ^ #A := by
  rw [binomialRandom_real_setOf_le, edgeSet_fromEdgeSet, sdiff_eq_left.2, Set.ncard_coe_finset]
  exact Set.disjoint_left.2 fun e he hd ↦ hA e he hd

open Classical in
/-- The probability that some set of at most `V₀` vertices of `G(V, p)` spans more than
`(Δ + 2) / 2` times as many edges as vertices, for `#V = t ^ (Δ + 2)` and `p ≤ 1 / t ^ 2`. -/
private lemma binomialRandom_real_exists_dense_le {V : Type*} [Fintype V] {Δ V₀ : ℕ} {p : I}
    {t : ℝ} (ht : 1 ≤ t) (hn : (Fintype.card V : ℝ) = t ^ (Δ + 2)) (hp : (p : ℝ) ≤ 1 / t ^ 2) :
    G(V, p).real {G | ∃ s : Finset V, #s ≤ V₀ ∧
      (Δ + 2) * #s < 2 * #{e ∈ s.sym2 | e ∈ G.edgeSet}} ≤
      (V₀ + 1) * 2 ^ ((V₀ + 1) ^ 2) / t := by
  set e₀ : ℕ → ℕ := fun v ↦ (Δ + 2) * v / 2 + 1 with he₀
  set X : Finset V → Finset (Sym2 V) := fun s ↦ {e ∈ s.sym2 | ¬ e.IsDiag}
  have hp₀ : (0 : ℝ) ≤ p := p.property.1
  calc _ ≤ G(V, p).real (⋃ v ∈ range (V₀ + 1), ⋃ s ∈ powersetCard v univ,
        ⋃ A ∈ powersetCard (e₀ v) (X s), {G | fromEdgeSet ↑A ≤ G}) := by
        refine measureReal_mono ?_ (measure_ne_top _ _)
        rintro G ⟨s, hs, hG⟩
        obtain ⟨A, hA, hAc⟩ := exists_subset_card_eq
          (s := {e ∈ s.sym2 | e ∈ G.edgeSet}) (n := e₀ #s) (by simp only [he₀]; omega)
        simp only [Set.mem_iUnion, Set.mem_ofPred_eq, mem_range, mem_powersetCard, subset_univ,
          true_and]
        refine ⟨#s, by omega, s, rfl, A, ⟨fun e he ↦ ?_, hAc⟩, ?_⟩
        · have := mem_filter.1 (hA he)
          exact mem_filter.2 ⟨this.1, G.not_isDiag_of_mem_edgeSet this.2⟩
        · rw [fromEdgeSet_le]
          exact fun e he ↦ (mem_filter.1 (hA he.1)).2
    _ ≤ ∑ v ∈ range (V₀ + 1), ∑ s ∈ powersetCard v univ, ∑ A ∈ powersetCard (e₀ v) (X s),
          G(V, p).real {G | fromEdgeSet ↑A ≤ G} := by
        grw [measureReal_biUnion_finset_le]
        gcongr
        grw [measureReal_biUnion_finset_le]
        gcongr
        grw [measureReal_biUnion_finset_le]
    _ ≤ ∑ v ∈ range (V₀ + 1), 2 ^ ((V₀ + 1) ^ 2) / t := by
        gcongr with v hv
        have hv' : v ≤ V₀ := Nat.lt_succ_iff.1 (mem_range.1 hv)
        calc _ = ∑ s ∈ powersetCard v univ, (#(powersetCard (e₀ v) (X s)) : ℝ) * p ^ e₀ v := by
              refine sum_congr rfl fun s _ ↦ ?_
              rw [sum_congr rfl fun A hA ↦ binomialRandom_real_fromEdgeSet_le p fun e he ↦
                (mem_filter.1 (mem_powersetCard.1 hA |>.1 he)).2, sum_congr rfl fun A hA ↦ by
                  rw [(mem_powersetCard.1 hA).2], sum_const, nsmul_eq_mul]
          _ ≤ ∑ s ∈ powersetCard v univ, (2 : ℝ) ^ ((V₀ + 1) ^ 2) * p ^ e₀ v := by
              gcongr with s hs
              rw [card_powersetCard]
              have h₁ : #(X s) ≤ (V₀ + 1) ^ 2 := by
                calc #(X s) ≤ #s.sym2 := card_filter_le _ _
                  _ = (#s + 1).choose 2 := card_sym2 s
                  _ ≤ (#s + 1) ^ 2 := Nat.choose_le_pow _ _
                  _ ≤ (V₀ + 1) ^ 2 := by rw [(mem_powersetCard.1 hs).2]; gcongr
              exact_mod_cast (Nat.choose_le_two_pow _ _).trans (Nat.pow_le_pow_right two_pos h₁)
          _ ≤ (Fintype.card V : ℝ) ^ v * (2 ^ ((V₀ + 1) ^ 2) * p ^ e₀ v) := by
              rw [sum_const, card_powersetCard, card_univ, nsmul_eq_mul]
              gcongr
              exact_mod_cast Nat.choose_le_pow _ _
          _ = 2 ^ ((V₀ + 1) ^ 2) * (t ^ ((Δ + 2) * v) * p ^ e₀ v) := by
              rw [hn, ← pow_mul]
              ring
          _ ≤ 2 ^ ((V₀ + 1) ^ 2) * t⁻¹ := by
              gcongr
              exact pow_mul_pow_le_inv ht hp₀ hp (by simp only [he₀]; omega)
          _ = 2 ^ ((V₀ + 1) ^ 2) / t := by rw [div_eq_mul_inv]
    _ = _ := by
        rw [sum_const, card_range, nsmul_eq_mul]
        push_cast
        ring

/-- The probability that `G(V, p)` contains a building sequence of `(Δ + 1)`-sets of one of the two
kinds of length at most `ℓ + 1`, for `#V = u ^ rootExp Δ`, `p ≤ c Δ / (u ^ logExp Δ) ^ 2`,
`#V ^ (Δ + 2) ≤ 2 ^ (ℓ - ξ (Δ + 1))` and `ℓ + 1 ≤ lenConst Δ * u`. -/
private lemma binomialRandom_real_containsSeq_le {V : Type*} [Fintype V] [DecidableEq V]
    {Δ ℓ : ℕ} (hΔ : 2 ≤ Δ) {p : I} {u : ℝ} (hu : 1 ≤ u)
    (hn : (Fintype.card V : ℝ) = u ^ rootExp Δ) (hp : (p : ℝ) ≤ c Δ / (u ^ logExp Δ) ^ 2)
    (hℓξ : ξ (Δ + 1) ≤ ℓ) (hℓ₂ : (Fintype.card V : ℝ) ^ (Δ + 2) ≤ 2 ^ (ℓ - ξ (Δ + 1)))
    (hℓ : (ℓ + 1 : ℝ) ≤ lenConst Δ * u) :
    G(V, p).real {G | ContainsDegenerateSeq (Δ + 1) (ξ (Δ + 1)) ℓ G} +
      G(V, p).real {G | ContainsLongSeq (Δ + 1) (ξ (Δ + 1)) ℓ G} ≤
      seqConst Δ / u ^ logExp Δ := by
  set t := u ^ logExp Δ with ht_def
  set n := (Fintype.card V : ℝ)
  have ht : 1 ≤ t := one_le_pow₀ hu
  have ht₀ : 0 < t := by linarith
  have hnt : n = t ^ (Δ + 2) := by rw [hn, rootExp, pow_mul]
  have hn₀ : 0 < n := hnt ▸ by positivity
  have hp₀ : (0 : ℝ) ≤ p := p.property.1
  have hp': (p : ℝ) ≤ 1 / t ^ 2 := hp.trans (by gcongr; exact c_le_one)
  have hreg := choose_mul_pow_mul_pow_le hΔ ht hnt c_nonneg two_mul_choose_two_mul_c_le hp₀ hp
  have hdeg : ∀ j, 3 ≤ j → j ≤ Δ + 1 →
      n ^ (Δ + 1 - j) * (p : ℝ) ^ max ((Δ + 1).choose 2 - j.choose 2) 1 ≤ t⁻¹ :=
    fun j hj hjΔ ↦ pow_mul_pow_max_le hj hjΔ ht hnt hp₀ hp'
  have hD₁ : t⁻¹ ≤ 1 := inv_le_one_of_one_le₀ ht
  have h₁ := binomialRandom_real_containsDegenerateSeq_le (ℓ := ℓ) (by omega)
    (inv_nonneg.2 ht₀.le) hreg hdeg
  have h₂ := binomialRandom_real_containsLongSeq_le (by omega) (inv_nonneg.2 ht₀.le) hD₁ hreg
    hdeg hℓξ
  push_cast at h₁ h₂
  have hx₁ : (1 : ℝ) ≤ ℓ + 1 := by linarith [(Nat.cast_nonneg ℓ : (0 : ℝ) ≤ ℓ)]
  have hx : (ℓ + 1 : ℝ) ^ ξ (Δ + 1) ≤ (ℓ + 1) ^ (ξ (Δ + 1) + 1) :=
    pow_le_pow_right₀ hx₁ (Nat.le_succ _)
  have htξ : t⁻¹ ^ ξ (Δ + 1) = (n ^ (Δ + 2))⁻¹ := by
    have h : ξ (Δ + 1) = (Δ + 2) * (Δ + 2) := by
      unfold ξ
      ring
    rw [inv_pow, hnt, h, pow_mul]
  have h2 : 1 / (2 : ℝ) ^ (ℓ - ξ (Δ + 1)) ≤ (n ^ (Δ + 2))⁻¹ := by
    rw [one_div]
    exact inv_anti₀ (by positivity) hℓ₂
  have hnn : n ^ (Δ + 1) * (n ^ (Δ + 2))⁻¹ = n⁻¹ := by
    have h : n ^ (Δ + 2) = n ^ (Δ + 1) * n := pow_succ n (Δ + 1)
    rw [h, mul_inv, ← mul_assoc, mul_inv_cancel₀ (by positivity), one_mul]
  have hxP : ((ℓ : ℝ) + 1) ^ logExp Δ ≤ lenConst Δ ^ logExp Δ * t := by
    rw [ht_def, ← mul_pow]
    gcongr
  have htn : t * n⁻¹ ≤ t⁻¹ := by
    rw [hnt, ← div_eq_mul_inv]
    calc t / t ^ (Δ + 2) ≤ t / t ^ 2 :=
          div_le_div_of_nonneg_left ht₀.le (by positivity) (pow_le_pow_right₀ ht (by omega))
      _ = t⁻¹ := by field_simp
  obtain ⟨B, hB⟩ : ∃ B : ℝ, B = (2 * ((L (Δ + 1) : ℝ) * (Δ + 1)) ^ 2) ^ L (Δ + 1) *
      ((Δ + 1 : ℝ) ^ (Δ + 2)) ^ ξ (Δ + 1) := ⟨_, rfl⟩
  have hB₀ : 0 ≤ B := hB ▸ by positivity
  have hM : (2 * ((L (Δ + 1) : ℝ) * (Δ + 1)) ^ 2) ^ L (Δ + 1) *
      ((Δ + 1) * ((ℓ + 1) * (Δ + 1)) ^ (Δ + 1)) ^ ξ (Δ + 1) =
      B * (ℓ + 1) ^ ((Δ + 1) * ξ (Δ + 1)) := by
    rw [hB]
    generalize (Δ : ℝ) + 1 = a
    generalize (ℓ : ℝ) + 1 = x
    ring
  rw [htξ] at h₁
  rw [div_eq_mul_one_div] at h₂
  grw [h2] at h₂
  calc _ ≤ _ := add_le_add h₁ h₂
    _ = ((ℓ + 1 : ℝ) ^ (ξ (Δ + 1) + 1) + ξ (Δ + 1) * (ℓ + 1) ^ ξ (Δ + 1)) *
          ((2 * ((L (Δ + 1) : ℝ) * (Δ + 1)) ^ 2) ^ L (Δ + 1) *
            ((Δ + 1) * ((ℓ + 1) * (Δ + 1)) ^ (Δ + 1)) ^ ξ (Δ + 1)) *
          (n ^ (Δ + 1) * (n ^ (Δ + 2))⁻¹) := by ring
    _ = ((ℓ + 1 : ℝ) ^ (ξ (Δ + 1) + 1) + ξ (Δ + 1) * (ℓ + 1) ^ ξ (Δ + 1)) *
          (B * (ℓ + 1) ^ ((Δ + 1) * ξ (Δ + 1))) * n⁻¹ := by rw [hM, hnn]
    _ ≤ ((ξ (Δ + 1) + 1) * (ℓ + 1 : ℝ) ^ (ξ (Δ + 1) + 1)) *
          (B * (ℓ + 1) ^ ((Δ + 1) * ξ (Δ + 1))) * n⁻¹ := by
        gcongr
        nlinarith [(Nat.cast_nonneg (ξ (Δ + 1)) : (0 : ℝ) ≤ ξ (Δ + 1))]
    _ = (ξ (Δ + 1) + 1) * B * (ℓ + 1 : ℝ) ^ logExp Δ * n⁻¹ := by
        unfold logExp
        ring
    _ ≤ (ξ (Δ + 1) + 1) * B * (lenConst Δ ^ logExp Δ * t) * n⁻¹ := by gcongr
    _ = seqConst Δ * (t * n⁻¹) := by
        rw [hB]
        unfold seqConst
        push_cast
        ring
    _ ≤ seqConst Δ * t⁻¹ := by gcongr
    _ = seqConst Δ / t := (div_eq_mul_inv _ _).symm

/-- The 0-statement for `N = u ^ rootExp Δ` with `1 ≤ u`, so that `N ^ (1 / (Δ + 2)) =
u ^ logExp Δ`. The length `ℓ` of the building sequences is of order `u`. -/
private lemma binomialRandom_real_not_exists_monoCliqueFree_le_aux {Δ N : ℕ} (hΔ : 2 ≤ Δ)
    {p : I} {u : ℝ} (hu : 1 ≤ u) (hN : (N : ℝ) = u ^ rootExp Δ)
    (hp : (p : ℝ) ≤ c Δ / (u ^ logExp Δ) ^ 2) :
    G(Fin N, p).real {G | ¬ ∃ f : Sym2 (Fin N) → Fin 2, G.MonoCliqueFree (Δ + 1) f} ≤
      (denseConst Δ + seqConst Δ) / u ^ logExp Δ := by
  classical
  have hu₀ : 0 ≤ u := by linarith
  obtain ⟨m, hm⟩ : ∃ m, m = ⌈u⌉₊ := ⟨_, rfl⟩
  have hum : u ≤ m := hm ▸ Nat.le_ceil u
  have hmu : (m : ℝ) ≤ 2 * u := by
    have := Nat.ceil_lt_add_one hu₀
    rw [← hm] at this
    linarith
  have hm₁ : 1 ≤ m := by exact_mod_cast hu.trans hum
  obtain ⟨ℓ, hℓ⟩ : ∃ ℓ, ℓ = L (Δ + 1) + ξ (Δ + 1) + rootExp Δ * (Δ + 2) * m := ⟨_, rfl⟩
  have hcard : (Fintype.card (Fin N) : ℝ) = u ^ rootExp Δ := by rw [Fintype.card_fin, hN]
  have hℓ₂ : (Fintype.card (Fin N) : ℝ) ^ (Δ + 2) ≤ 2 ^ (ℓ - ξ (Δ + 1)) := by
    have h2m : u ≤ 2 ^ m := hum.trans (by exact_mod_cast Nat.lt_two_pow_self.le)
    have h : ℓ - ξ (Δ + 1) = L (Δ + 1) + m * (rootExp Δ * (Δ + 2)) := by
      rw [hℓ, mul_comm m]
      omega
    rw [hcard, ← pow_mul, h, pow_add, pow_mul (2 : ℝ) m]
    calc u ^ (rootExp Δ * (Δ + 2)) ≤ (2 ^ m) ^ (rootExp Δ * (Δ + 2)) := by gcongr
      _ ≤ _ := le_mul_of_one_le_left (by positivity) (one_le_pow₀ one_le_two)
  have hℓA : (ℓ + 1 : ℝ) ≤ lenConst Δ * u := by
    have h : ℓ + 1 ≤ (L (Δ + 1) + ξ (Δ + 1) + 1 + rootExp Δ * (Δ + 2)) * m := by
      rw [hℓ]
      nlinarith
    calc (ℓ + 1 : ℝ) ≤ ((L (Δ + 1) + ξ (Δ + 1) + 1 + rootExp Δ * (Δ + 2) : ℕ) : ℝ) * m := by
          exact_mod_cast h
      _ ≤ ((L (Δ + 1) + ξ (Δ + 1) + 1 + rootExp Δ * (Δ + 2) : ℕ) : ℝ) * (2 * u) := by gcongr
      _ = lenConst Δ * u := by
          unfold lenConst
          push_cast
          ring
  have ht : 1 ≤ u ^ logExp Δ := one_le_pow₀ hu
  have hp' : (p : ℝ) ≤ 1 / (u ^ logExp Δ) ^ 2 := hp.trans (by gcongr; exact c_le_one)
  have hdense := binomialRandom_real_exists_dense_le (V₀ := (Δ + 1) * L (Δ + 1)) ht
    (by rw [hcard, rootExp, pow_mul]) hp'
  have hseq := binomialRandom_real_containsSeq_le hΔ hu hcard hp (by omega) hℓ₂ hℓA
  calc _ ≤ G(Fin N, p).real ({G | ∃ s : Finset (Fin N), #s ≤ (Δ + 1) * L (Δ + 1) ∧
          (Δ + 2) * #s < 2 * #{e ∈ s.sym2 | e ∈ G.edgeSet}} ∪
          {G | ContainsDegenerateSeq (Δ + 1) (ξ (Δ + 1)) ℓ G} ∪
          {G | ContainsLongSeq (Δ + 1) (ξ (Δ + 1)) ℓ G}) := by
        refine measureReal_mono (fun G hG ↦ ?_) (measure_ne_top _ _)
        by_contra h
        simp only [Set.mem_union, Set.mem_ofPred_eq, not_or, not_exists, not_and, not_lt] at h
        exact hG (exists_monoCliqueFree_of_not_containsSeq hΔ (by omega) h.1.1 h.1.2 h.2)
    _ ≤ _ := (measureReal_union_le _ _).trans (add_le_add_left (measureReal_union_le _ _) _)
    _ ≤ _ := (add_assoc _ _ _).trans_le (add_le_add hdense hseq)
    _ = _ := by
        unfold denseConst
        push_cast
        ring

/-- **The 0-statement of the random Ramsey theorem** of Rödl and Ruciński for `K_(Δ + 1)`, after
Nenadov and Steger. If `Δ ≥ 2` and `p ≤ c Δ * N ^ (-2 / (Δ + 2))`, then the probability that no
`2`-coloring of the pairs of vertices of `G(Fin N, p)` avoids monochromatic `(Δ + 1)`-cliques is
at most `N ^ (-1 / (Δ + 2)) / c Δ`. -/
theorem binomialRandom_real_not_exists_monoCliqueFree_le {Δ N : ℕ} (hΔ : 2 ≤ Δ) {p : I}
    (hp : p ≤ c Δ * N ^ (-2 / (Δ + 2) : ℝ)) :
    G(Fin N, p).real {G | ¬ ∃ f : Sym2 (Fin N) → Fin 2, G.MonoCliqueFree (Δ + 1) f} ≤
      N ^ (-1 / (Δ + 2) : ℝ) / c Δ := by
  rcases Nat.eq_zero_or_pos N with rfl | hN
  · have h : {G : SimpleGraph (Fin 0) |
        ¬ ∃ f : Sym2 (Fin 0) → Fin 2, G.MonoCliqueFree (Δ + 1) f} = ∅ := by
      refine Set.eq_empty_of_forall_notMem fun G hG ↦ hG ⟨fun _ ↦ 0, fun s hs ↦ ?_⟩
      have := hs.card_eq
      rw [eq_empty_of_isEmpty s, card_empty] at this
      omega
    rw [h, measureReal_empty]
    exact div_nonneg (rpow_nonneg (Nat.cast_nonneg _) _) c_nonneg
  have hR : rootExp Δ ≠ 0 := by
    unfold rootExp logExp
    positivity
  set u := (N : ℝ) ^ ((rootExp Δ : ℝ)⁻¹)
  have hu : 1 ≤ u := one_le_rpow (by exact_mod_cast hN) (by positivity)
  have huN : (N : ℝ) = u ^ rootExp Δ := (rpow_inv_natCast_pow (Nat.cast_nonneg _) hR).symm
  have ht : 0 < u ^ logExp Δ := by positivity
  have hNt : (N : ℝ) = (u ^ logExp Δ) ^ (Δ + 2) := by rw [huN, rootExp, pow_mul]
  have hrpow (a : ℝ) : (N : ℝ) ^ (a / (Δ + 2)) = (u ^ logExp Δ) ^ a := by
    rw [hNt, ← rpow_natCast, ← rpow_mul ht.le]
    congr 1
    push_cast
    field_simp
  rw [hrpow] at hp ⊢
  rw [rpow_neg ht.le, rpow_two, ← div_eq_mul_inv] at hp
  rw [rpow_neg_one]
  calc _ ≤ (denseConst Δ + seqConst Δ) / u ^ logExp Δ :=
        binomialRandom_real_not_exists_monoCliqueFree_le_aux hΔ hu huN hp
    _ ≤ ack 64 Δ / u ^ logExp Δ := by
        gcongr
        exact denseConst_add_seqConst_le (by omega)
    _ = (u ^ logExp Δ)⁻¹ / c Δ := by
        unfold c
        field_simp

end BddDegreeSizeRamseyViaContainers
