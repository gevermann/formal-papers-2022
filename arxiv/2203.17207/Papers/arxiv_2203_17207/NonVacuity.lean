module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jinyoung Park, Huy Tuan Pham, "A Proof of
   the Kahn-Kalai Conjecture", arXiv:2203.17207 (v2), https://arxiv.org/abs/2203.17207. Original
   paper copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2203_17207.Iteration

/-!
# Non-vacuity witnesses

The joint hypotheses of the headline theorems are satisfiable:

- `lemma_2_1_hyps`: on `X = Fin 1`, the hypergraph `{∅}` is `1`-bounded and not `p`-small for
  `p = 2^{-30}`, and `w = 1` satisfies `L p n ≤ w ≤ n` for `L = 2^30`. With the canonical rule
  `minFrag`, these are the hypotheses of `lemma_2_1` and `card_isCover_fragCover_lt`.
- `prop_2_3_hyps`: on `X = Fin 1`, the hypergraph `{{0}}` is `1`-bounded and `γ = 1` has
  `0.9^γ · 1 < 1`, as required by `prop_2_3` and `prop_2_3_cost`.
-/

public section

open Finset

namespace Papers.arxiv_2203_17207

/-- **Non-vacuity of `lemma_2_1` and `card_isCover_fragCover_lt`.** -/
theorem lemma_2_1_hyps :
    let H : Finset (Finset (Fin 1)) := {∅}
    IsFragmentRule H (minFrag H) ∧ IsBounded 1 H ∧ ¬IsPSmall ((2 : ℝ) ^ 30)⁻¹ H ∧
      (2 : ℝ) ^ 30 * ((2 : ℝ) ^ 30)⁻¹ * Fintype.card (Fin 1) ≤ (1 : ℕ) ∧
      1 ≤ Fintype.card (Fin 1) := by
  intro H
  refine ⟨isFragmentRule_minFrag H, isBounded_iff.mpr ?_, ?_, ?_, by simp⟩
  · intro S hS
    rw [mem_singleton.mp hS, card_empty, Nat.cast_zero]
    norm_num
  · rw [isPSmall_iff]
    rintro ⟨G, hG, hc⟩
    obtain ⟨S, hS, hSsub⟩ := isCover_iff.mp hG ∅ (mem_singleton_self _)
    rw [subset_empty] at hSsub
    subst hSsub
    have h1 : cost ((2 : ℝ) ^ 30)⁻¹ {∅} ≤ cost ((2 : ℝ) ^ 30)⁻¹ G :=
      cost_mono (by positivity) (singleton_subset_iff.mpr hS)
    rw [cost_def, sum_singleton, card_empty, pow_zero] at h1
    linarith
  · simp

/-- **Non-vacuity of `prop_2_3` and `prop_2_3_cost`.** -/
theorem prop_2_3_hyps :
    IsBounded 1 ({{0}} : Finset (Finset (Fin 1))) ∧ (0.9 : ℝ) ^ 1 * 1 < 1 := by
  refine ⟨isBounded_iff.mpr fun S hS ↦ ?_, by norm_num⟩
  rw [mem_singleton.mp hS]
  simp

end Papers.arxiv_2203_17207
