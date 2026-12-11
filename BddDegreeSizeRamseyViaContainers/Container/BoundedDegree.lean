/-
Copyright (c) 2026 Gabriel Dahia. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Gabriel Dahia
-/
module

public import BddDegreeSizeRamseyViaContainers.Basic
public import Mathlib.Combinatorics.SimpleGraph.Copy
import BddDegreeSizeRamseyViaContainers.SimpleGraph.Count
import BddDegreeSizeRamseyViaContainers.Supersaturation.Family
import BddDegreeSizeRamseyViaContainers.Supersaturation.Weight
import HypergraphContainers.Cover
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Data.Nat.Choose.Cast
import Mathlib.Tactic.Lemma
import Mathlib.Tactic.TypeStar

/-!
# Containers for graphs without a copy of a graph of bounded degree

Theorem 1.4 of the paper. Let `H` be a graph of maximum degree at most `Δ` with a homomorphism to a
graph `F`, every set `s` of at least three of whose vertices spans at most `θ * (#s - 2) + 1`
edges. If `N ≥ C * card U`, the graphs on `N` vertices without a copy of `H` have at most
`exp (C * N ^ (2 - 1 / θ) * log N ^ 3)` containers, each of which becomes `F`-free after removing
at most `α * N.choose 2` edges.

The proof applies the container lemma of Campos and Cheng,
`Hypergraph.exists_containers_cover`, to the hypergraph `SimpleGraph.copyHypergraph H V` of the
copies of `H`, with `q = K / N ^ (1 / θ)` and `δ = 1 / K ^ 2`, where `K = CWeight Δ α` is the
constant of Lemma 4.1, `SimpleGraph.not_deleteFar_of_covers_copyHypergraph`. Lemma 4.1 shows that
the containers are close to `F`-free. The fingerprints have at most
`2 ^ 15 * K ^ 3 * N ^ (2 - 1 / θ) * log N ^ 2` edges, which bounds the number of containers. When
`q ≥ δ`, every graph without a copy of `H` is its own fingerprint and container.

## Main definitions

* `BddDegreeSizeRamseyViaContainers.Containers.C Δ α`: the constant `C` of the theorem.

## Main statements

* `SimpleGraph.exists_containers_of_degree_le`: Theorem 1.4 of the paper.
-/

public section

open Real

namespace BddDegreeSizeRamseyViaContainers.Containers

open Supersaturation (CWeight two_le_CWeight)

/-- `CWeight Δ α ≤ C Δ α`. -/
private lemma CWeight_le_C (Δ : ℕ) (α : ℝ) : CWeight Δ α ≤ C Δ α := by
  unfold C
  nlinarith [two_le_CWeight Δ α, pow_le_pow_left₀ (by norm_num) (two_le_CWeight Δ α) 2]

/-- `3 ≤ C Δ α`. -/
private lemma three_le_C (Δ : ℕ) (α : ℝ) : 3 ≤ C Δ α := by
  unfold C
  nlinarith [pow_le_pow_left₀ (by norm_num) (two_le_CWeight Δ α) 3]

/-- `1 ≤ C Δ α`. -/
lemma one_le_C (Δ : ℕ) (α : ℝ) : 1 ≤ C Δ α := by
  linarith [three_le_C Δ α]

/-- The bound `2 ^ 15 * CWeight Δ α ^ 3 * N ^ (2 - 1 / θ) * log N ^ 2` on the number of edges of
the fingerprints. -/
private noncomputable def fingerprintBound (Δ : ℕ) (α θ : ℝ) (N : ℕ) : ℝ :=
  2 ^ 15 * CWeight Δ α ^ 3 * N ^ (2 - 1 / θ) * log N ^ 2

/-- `0 ≤ fingerprintBound Δ α θ N`. -/
private lemma fingerprintBound_nonneg (Δ : ℕ) (α θ : ℝ) (N : ℕ) :
    0 ≤ fingerprintBound Δ α θ N := by
  have := two_le_CWeight Δ α
  unfold fingerprintBound
  positivity

/-- `fingerprintBound Δ α θ N * (3 * log N) ≤ C Δ α * N ^ (2 - 1 / θ) * log N ^ 3`. -/
private lemma fingerprintBound_mul_le (Δ : ℕ) (α θ : ℝ) (N : ℕ) :
    fingerprintBound Δ α θ N * (3 * log N) ≤ C Δ α * N ^ (2 - 1 / θ) * log N ^ 3 := by
  have := two_le_CWeight Δ α
  rw [fingerprintBound, C]
  linarith [(by positivity : 0 ≤ CWeight Δ α ^ 3 * (N : ℝ) ^ (2 - 1 / θ) * log N ^ 3)]

end BddDegreeSizeRamseyViaContainers.Containers

namespace SimpleGraph

open BddDegreeSizeRamseyViaContainers hiding C
open BddDegreeSizeRamseyViaContainers.Containers Hypergraph
open BddDegreeSizeRamseyViaContainers.Supersaturation (CWeight deltaWeight two_le_CWeight
  deltaWeight_pos deltaWeight_lt)

variable {V U W : Type*} [Fintype V] {Δ : ℕ} {α θ : ℝ} {F : SimpleGraph W}

/-! ### Elementary estimates -/

/-- If `N ≥ 3`, then `1 ≤ log N`. -/
private lemma one_le_log {N : ℕ} (hN : 3 ≤ N) : 1 ≤ log N := by
  rw [le_log_iff_exp_le (by positivity)]
  linarith [exp_one_lt_d9, (Nat.ofNat_le_cast.2 hN : (3 : ℝ) ≤ N)]

/-- `N.choose 2 ≤ N ^ 2 / 2`. -/
private lemma choose_two_le (N : ℕ) : (N.choose 2 : ℝ) ≤ N ^ 2 / 2 := by
  rw [Nat.cast_choose_two]
  gcongr
  nlinarith

/-- A graph on `V` has at most `|V| ^ 2` edges. -/
private lemma ncard_edgeSet_le_sq (G : SimpleGraph V) :
    (G.edgeSet.ncard : ℝ) ≤ Fintype.card V ^ 2 := by
  classical
  grw [← coe_edgeFinset, Set.ncard_coe_finset, card_edgeFinset_le_card_choose_two, choose_two_le]
  linarith [sq_nonneg (Fintype.card V : ℝ)]

/-- If `N ≥ 2`, then `log M * log M * M ≤ 2 * log N ^ 2 * N ^ 2`, where `M = N.choose 2`. -/
private lemma log_mul_log_mul_choose_two_le {N : ℕ} (hN : 2 ≤ N) :
    log (N.choose 2) * log (N.choose 2) * N.choose 2 ≤ 2 * log N ^ 2 * N ^ 2 := by
  have hM : (1 : ℝ) ≤ N.choose 2 := Nat.one_le_cast.2 (Nat.choose_pos hN)
  have hlog : log (N.choose 2) ≤ 2 * log N := by
    calc log (N.choose 2) ≤ log ((N : ℝ) ^ 2) := by
          gcongr
          linarith [choose_two_le N, sq_nonneg (N : ℝ)]
      _ = 2 * log N := by simp [log_pow]
  calc log (N.choose 2) * log (N.choose 2) * N.choose 2
      ≤ (2 * log N) * (2 * log N) * (N ^ 2 / 2) := by
        gcongr
        exact choose_two_le N
    _ = 2 * log N ^ 2 * N ^ 2 := by ring

/-- If `N ≥ 2` and `x ≥ 0`, then `(N ^ 2 + 1) ^ ⌊x⌋₊ ≤ exp (x * (3 * log N))`. -/
private lemma pow_floor_le_exp {N : ℕ} (hN : 2 ≤ N) {x : ℝ} (hx : 0 ≤ x) :
    ((N : ℝ) ^ 2 + 1) ^ ⌊x⌋₊ ≤ exp (x * (3 * log N)) := by
  have hN₂ : (2 : ℝ) ≤ N := Nat.ofNat_le_cast.2 hN
  have hlog : log ((N : ℝ) ^ 2 + 1) ≤ 3 * log N := by
    calc log ((N : ℝ) ^ 2 + 1) ≤ log ((N : ℝ) ^ 3) := by
          gcongr
          nlinarith
      _ = 3 * log N := by simp [log_pow]
  rw [← exp_log (by positivity : (0 : ℝ) < ((N : ℝ) ^ 2 + 1) ^ ⌊x⌋₊), log_pow, exp_le_exp]
  exact mul_le_mul (Nat.floor_le hx) hlog (log_nonneg (by nlinarith)) hx

/-- `K / N ≤ (K / N ^ (1 / θ)) ^ θ` for `K ≥ 1`, `θ ≥ 1` and `N > 0`. -/
private lemma div_le_div_rpow_rpow {K N : ℝ} (hK : 1 ≤ K) (hθ : 1 ≤ θ) (hN : 0 < N) :
    K / N ≤ (K / N ^ (1 / θ)) ^ θ := by
  rw [div_rpow (by positivity) (by positivity), ← rpow_mul hN.le,
    one_div_mul_cancel (by positivity), rpow_one]
  gcongr
  simpa using rpow_le_rpow_of_exponent_le hK hθ

/-- The fingerprint bound of the container lemma with `q = K / N ^ (1 / θ)`, `δ = 1 / K ^ 2` and
`r = N.choose 2` is at most `fingerprintBound Δ α θ N`, where `K = CWeight Δ α`. -/
private lemma fingerprint_le_fingerprintBound {N : ℕ} (hN : 2 ≤ N) :
    2 ^ 14 * (CWeight Δ α / N ^ (1 / θ)) * log (N.choose 2) * log (N.choose 2) * N.choose 2 /
      deltaWeight Δ α ≤ fingerprintBound Δ α θ N := by
  have hK := two_le_CWeight Δ α
  have hN₀ : (0 : ℝ) < N := by positivity
  calc 2 ^ 14 * (CWeight Δ α / N ^ (1 / θ)) * log (N.choose 2) * log (N.choose 2) *
        N.choose 2 / deltaWeight Δ α
      = 2 ^ 14 * CWeight Δ α ^ 3 * (log (N.choose 2) * log (N.choose 2) * N.choose 2) /
          N ^ (1 / θ) := by
        unfold deltaWeight
        field_simp
    _ ≤ 2 ^ 14 * CWeight Δ α ^ 3 * (2 * log N ^ 2 * N ^ 2) / N ^ (1 / θ) := by
        grw [log_mul_log_mul_choose_two_le hN]
    _ = fingerprintBound Δ α θ N := by
        rw [fingerprintBound, rpow_sub hN₀, rpow_two]
        field_simp

/-- If `N ≥ 3` and `δ ≤ q = K / N ^ (1 / θ)`, then `N.choose 2 ≤ fingerprintBound Δ α θ N`,
where `K = CWeight Δ α` and `δ = deltaWeight Δ α`. -/
private lemma choose_two_le_fingerprintBound {N : ℕ} (hN : 3 ≤ N)
    (hq : deltaWeight Δ α ≤ CWeight Δ α / N ^ (1 / θ)) :
    N.choose 2 ≤ fingerprintBound Δ α θ N := by
  have hK := two_le_CWeight Δ α
  have hNθ : (N : ℝ) ^ (1 / θ) ≤ CWeight Δ α ^ 3 := by
    rw [deltaWeight, div_le_div_iff₀ (by positivity) (by positivity)] at hq
    nlinarith
  calc (N.choose 2 : ℝ) ≤ N ^ 2 / 2 := choose_two_le N
    _ = N ^ (2 - 1 / θ) * N ^ (1 / θ) / 2 := by
        rw [← rpow_add (by positivity), sub_add_cancel, rpow_two]
    _ ≤ 2 ^ 15 * CWeight Δ α ^ 3 * N ^ (2 - 1 / θ) * 1 := by
        grw [hNθ]
        linarith [(by positivity : 0 ≤ (N : ℝ) ^ (2 - 1 / θ) * CWeight Δ α ^ 3)]
    _ ≤ fingerprintBound Δ α θ N := by
        rw [fingerprintBound]
        gcongr
        exact one_le_pow₀ (one_le_log hN)

/-- If `C Δ α * |U| ≤ N` and `U` is nonempty, then `N ≥ 3`. -/
private lemma three_le_card [Fintype U] [Nonempty U]
    (hN : C Δ α * Fintype.card U ≤ Fintype.card V) : 3 ≤ Fintype.card V := by
  have hU : (1 : ℝ) ≤ Fintype.card U := Nat.one_le_cast.2 Fintype.card_pos
  exact_mod_cast (by nlinarith [three_le_C Δ α] : (3 : ℝ) ≤ Fintype.card V)

/-- If `N = |V| ≥ 2` and `s ≥ 0`, then at most `exp (s * (3 * log N))` graphs on `V` have at most
`s` edges. -/
private lemma ncard_setOf_ncard_edgeSet_le_exp (hN : 2 ≤ Fintype.card V) {s : ℝ}
    (hs : 0 ≤ s) :
    {G : SimpleGraph V | G.edgeSet.ncard ≤ s}.ncard ≤ exp (s * (3 * log (Fintype.card V))) := by
  simp_rw [← Nat.le_floor_iff hs]
  grw [ncard_setOf_ncard_edgeSet_le_le]
  exact_mod_cast pow_floor_le_exp hN hs

/-- A graph `X` that is not `r`-far from `F`-free becomes `F`-free after removing at most `r` of
its edges. -/
private lemma exists_le_free_of_not_deleteFar {X : SimpleGraph V} [DecidableRel X.Adj] {r : ℝ}
    (h : ¬ X.DeleteFar (fun G ↦ F.Free G) r) :
    ∃ X' ≤ X, F.Free X' ∧ ((X.edgeSet \ X'.edgeSet).ncard : ℝ) ≤ r := by
  simp only [DeleteFar, not_forall, not_le] at h
  obtain ⟨s, hs, hfree, hlt⟩ := h
  refine ⟨X.deleteEdges s, deleteEdges_le _, hfree, ?_⟩
  rw [edgeSet_deleteEdges, Set.sdiff_sdiff_right_self,
    Set.inter_eq_right.2 (by simpa [← coe_edgeFinset] using hs), Set.ncard_coe_finset]
  exact hlt.le

/-! ### Fingerprints and containers -/

/-- `𝒮` is a family of fingerprints with container map `Cont` for the graphs on `V` without a copy
of `H`: every fingerprint has at most `fingerprintBound Δ α θ N` edges, every graph without a copy
of `H` lies in the container of a fingerprint, and every container becomes `F`-free after removing
at most `α * N.choose 2` edges, where `N = |V|`. -/
private def IsFingerprintContainers (Δ : ℕ) (α θ : ℝ) (H : SimpleGraph U) (F : SimpleGraph W)
    (𝒮 : Set (SimpleGraph V)) (Cont : SimpleGraph V → SimpleGraph V) : Prop :=
  (∀ S ∈ 𝒮, S.edgeSet.ncard ≤ fingerprintBound Δ α θ (Fintype.card V)) ∧
    (∀ G : SimpleGraph V, H.Free G → ∃ S ∈ 𝒮, G ≤ Cont S) ∧
    ∀ S ∈ 𝒮, ∃ X' ≤ Cont S, F.Free X' ∧
      ((Cont S).edgeSet \ X'.edgeSet).ncard ≤ α * (Fintype.card V).choose 2

/-- The graphs `Cont S` for `S` in a family `𝒮` of graphs with at most
`fingerprintBound Δ α θ N` edges number at most `exp (C Δ α * N ^ (2 - 1 / θ) * log N ^ 3)`,
where `N = |V| ≥ 3`. -/
private lemma card_toFinset_image_le_exp {𝒮 : Set (SimpleGraph V)}
    (Cont : SimpleGraph V → SimpleGraph V) (hN : 3 ≤ Fintype.card V)
    (h𝒮 : ∀ S ∈ 𝒮, S.edgeSet.ncard ≤ fingerprintBound Δ α θ (Fintype.card V)) :
    (Set.toFinite (Cont '' 𝒮)).toFinset.card ≤
      exp (C Δ α * Fintype.card V ^ (2 - 1 / θ) * log (Fintype.card V) ^ 3) := by
  rw [← Set.ncard_eq_toFinset_card _]
  grw [Set.ncard_image_le (Set.toFinite _), Set.ncard_le_ncard (t := {S : SimpleGraph V |
      S.edgeSet.ncard ≤ fingerprintBound Δ α θ (Fintype.card V)}) h𝒮 (Set.toFinite _),
    ncard_setOf_ncard_edgeSet_le_exp (by grind) (fingerprintBound_nonneg ..),
    fingerprintBound_mul_le]

/-- The containers of a family of fingerprints form a family as in
`exists_containers_of_degree_le`. -/
private lemma IsFingerprintContainers.exists_containers {H : SimpleGraph U}
    {𝒮 : Set (SimpleGraph V)} {Cont : SimpleGraph V → SimpleGraph V}
    (h : IsFingerprintContainers Δ α θ H F 𝒮 Cont) (hN : 3 ≤ Fintype.card V) :
    ∃ 𝒳 : Finset (SimpleGraph V),
      𝒳.card ≤ exp (C Δ α * Fintype.card V ^ (2 - 1 / θ) * log (Fintype.card V) ^ 3) ∧
      (∀ G : SimpleGraph V, H.Free G → ∃ X ∈ 𝒳, G ≤ X) ∧
      ∀ X ∈ 𝒳, ∃ X' ≤ X, F.Free X' ∧
        ((X.edgeSet \ X'.edgeSet).ncard : ℝ) ≤ α * (Fintype.card V).choose 2 := by
  obtain ⟨hcard, hcont, hfree⟩ := h
  refine ⟨(Set.toFinite (Cont '' 𝒮)).toFinset, card_toFinset_image_le_exp Cont hN hcard, ?_, ?_⟩
  · intro G hG
    obtain ⟨S, hS, hGS⟩ := hcont G hG
    exact ⟨Cont S, by simpa using ⟨S, hS, rfl⟩, hGS⟩
  · intro X hX
    obtain ⟨S, hS, rfl⟩ := by simpa using hX
    exact hfree S hS

variable [Fintype U] {H : SimpleGraph U} [DecidableRel H.Adj]

/-- The case `q < δ` of `exists_containers_of_degree_le`, where `q = K / N ^ (1 / θ)`,
`δ = 1 / K ^ 2` and `K = CWeight Δ α`: the container lemma of Campos and Cheng applied to the
hypergraph of copies of `H`, with Lemma 4.1 for the containers. -/
private lemma exists_isFingerprintContainers_of_lt [Nonempty U] (hΔ : 1 ≤ Δ) (hα : 0 < α)
    (hθ : 1 ≤ θ) (hH : ∀ x, H.degree x ≤ Δ) (φ : H →g F)
    (hHθ : ∀ s : Finset U, 3 ≤ s.card →
      (s.sym2.filter (· ∈ H.edgeSet)).card ≤ θ * (s.card - 2) + 1)
    (hN : C Δ α * Fintype.card U ≤ Fintype.card V)
    (hq : CWeight Δ α / (Fintype.card V : ℝ) ^ (1 / θ) < deltaWeight Δ α) :
    ∃ (𝒮 : Set (SimpleGraph V)) (Cont : SimpleGraph V → SimpleGraph V),
      IsFingerprintContainers Δ α θ H F 𝒮 Cont := by
  classical
  have hK := two_le_CWeight Δ α
  have hN₃ := three_le_card hN
  have hM : 2 ≤ V(copyHypergraph H V).ncard := by
    rw [ncard_vertexSet_copyHypergraph]
    exact (Nat.choose_le_choose 2 hN₃).trans' (by norm_num)
  obtain ⟨𝒞, h𝒞⟩ := exists_containers_cover hM hM
    (fun e he ↦ Set.ncard_le_ncard (subset_vertexSet_of_mem_edgeSet he) (Set.toFinite _))
    (by positivity) hq (deltaWeight_lt Δ α)
  refine ⟨fromEdgeSet '' 𝒞.fingerprints, fun S ↦ fromEdgeSet (𝒞.container S.edgeSet), ?_, ?_, ?_⟩
  · rintro _ ⟨S, hS, rfl⟩
    obtain ⟨hcard, -⟩ := h𝒞 S hS
    rw [edgeSet_fromEdgeSet_eq_of_subset (𝒞.fingerprint_subset_vertexSet S hS)]
    grw [hcard, ncard_vertexSet_copyHypergraph]
    exact fingerprint_le_fingerprintBound (by grind)
  · intro G hG
    have hI := isIndep_copyHypergraph_iff.2 hG
    refine ⟨_, ⟨_, 𝒞.fingerprint_mem _ hI, rfl⟩, ?_⟩
    simpa [edgeSet_fromEdgeSet_eq_of_subset
      (𝒞.fingerprint_subset_vertexSet _ (𝒞.fingerprint_mem _ hI))] using 𝒞.subset_container _ hI
  · rintro _ ⟨S, hS, rfl⟩
    obtain ⟨-, 𝒢, -, h𝒢, hcov, hw⟩ := h𝒞 S hS
    beta_reduce
    rw [edgeSet_fromEdgeSet_eq_of_subset (𝒞.fingerprint_subset_vertexSet S hS)]
    rw [← edgeSet_fromEdgeSet_eq_of_subset (𝒞.container_subset_vertexSet S hS)] at hcov hw
    have := deltaWeight_pos Δ α
    grw [ncard_edgeSet_le_sq] at hw
    exact exists_le_free_of_not_deleteFar (not_deleteFar_of_covers_copyHypergraph hΔ hα hθ hH φ
      hHθ (by grw [CWeight_le_C, hN]) (by positivity) (by linarith [deltaWeight_lt Δ α])
      (div_le_div_rpow_rpow (by linarith) hθ (by positivity)) h𝒢 hcov hw)

/-- The case `q ≥ δ` of `exists_containers_of_degree_le`, where `q = K / N ^ (1 / θ)`,
`δ = 1 / K ^ 2` and `K = CWeight Δ α`: every graph without a copy of `H` is its own fingerprint
and container, and the supersaturation lemma shows that it is close to `F`-free. -/
private lemma exists_isFingerprintContainers_of_le [Nonempty U] (hΔ : 1 ≤ Δ) (hα : 0 < α)
    (hH : ∀ x, H.degree x ≤ Δ) (φ : H →g F) (hN : C Δ α * Fintype.card U ≤ Fintype.card V)
    (hq : deltaWeight Δ α ≤ CWeight Δ α / (Fintype.card V : ℝ) ^ (1 / θ)) :
    ∃ (𝒮 : Set (SimpleGraph V)) (Cont : SimpleGraph V → SimpleGraph V),
      IsFingerprintContainers Δ α θ H F 𝒮 Cont := by
  classical
  refine ⟨{G | H.Free G}, id, ?_, fun G hG ↦ ⟨G, hG, le_rfl⟩, ?_⟩
  · intro S _
    grw [← coe_edgeFinset, Set.ncard_coe_finset, card_edgeFinset_le_card_choose_two]
    exact choose_two_le_fingerprintBound (three_le_card hN) hq
  have hCN : Supersaturation.C Δ α * Fintype.card U ≤ Fintype.card V := by
    grw [← hN, ← CWeight_le_C, CWeight, ← le_max_right 1 (Supersaturation.C Δ α)]
    nlinarith [Supersaturation.C_pos hΔ hα, (Nat.cast_nonneg _ : (0 : ℝ) ≤ Fintype.card U)]
  intro S hS
  apply exists_le_free_of_not_deleteFar
  intro hfar
  obtain ⟨f, -⟩ := exists_copy_forall_not_le_map_of_deleteFar (𝓕 := ∅) hΔ hα (by simp) (by simp)
    le_rfl hH φ hCN hfar
  exact hS ⟨f⟩

/-- **Theorem 1.4.** Let `Δ ≥ 1`, `α > 0` and `θ ≥ 1`. Let `H` be a graph of maximum degree at
most `Δ` with a homomorphism to `F`, every set `s` of at least three of whose vertices spans at most
`θ * (#s - 2) + 1` edges. If `N = card V ≥ C Δ α * card U`, then there is a family `𝒳` of at most
`exp (C Δ α * N ^ (2 - 1 / θ) * log N ^ 3)` graphs on `V` such that every graph on `V` without a
copy of `H` is contained in a graph of `𝒳`, and every graph of `𝒳` becomes `F`-free after
removing at most `α * N.choose 2` edges. -/
theorem exists_containers_of_degree_le {Δ : ℕ} {α θ : ℝ} (hΔ : 1 ≤ Δ) (hα : 0 < α)
    (hθ : 1 ≤ θ) {F : SimpleGraph W} {H : SimpleGraph U} [DecidableRel H.Adj]
    (hH : ∀ x, H.degree x ≤ Δ) (φ : H →g F) (hHθ : ∀ s : Finset U, 3 ≤ s.card →
      (s.sym2.filter (· ∈ H.edgeSet)).card ≤ θ * (s.card - 2) + 1)
    (hN : C Δ α * Fintype.card U ≤ Fintype.card V) :
    ∃ 𝒳 : Finset (SimpleGraph V),
      𝒳.card ≤ exp (C Δ α * Fintype.card V ^ (2 - 1 / θ) * log (Fintype.card V) ^ 3) ∧
      (∀ G : SimpleGraph V, H.Free G → ∃ X ∈ 𝒳, G ≤ X) ∧
      ∀ X ∈ 𝒳, ∃ X' ≤ X, F.Free X' ∧
        ((X.edgeSet \ X'.edgeSet).ncard : ℝ) ≤ α * (Fintype.card V).choose 2 := by
  obtain hU | hU := isEmpty_or_nonempty U
  · exact ⟨∅, by simpa using (exp_pos _).le, fun G hG ↦ (hG .of_isEmpty).elim, by simp⟩
  obtain ⟨𝒮, Cont, h⟩ : ∃ (𝒮 : Set (SimpleGraph V)) (Cont : SimpleGraph V → SimpleGraph V),
      IsFingerprintContainers Δ α θ H F 𝒮 Cont := by
    obtain hq | hq := lt_or_ge (CWeight Δ α / (Fintype.card V : ℝ) ^ (1 / θ)) (deltaWeight Δ α)
    · exact exists_isFingerprintContainers_of_lt hΔ hα hθ hH φ hHθ hN hq
    · exact exists_isFingerprintContainers_of_le hΔ hα hH φ hN hq
  exact h.exists_containers (three_le_card hN)

end SimpleGraph
