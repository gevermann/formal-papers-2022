module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Justin Gilmer, "A constant lower bound for
   the union-closed sets conjecture", arXiv:2211.09055 (v2), https://arxiv.org/abs/2211.09055.
   Original paper copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2211_09055.UnionClosed
public import Papers.arxiv_2211_09055.KeyLemma

/-!
# Non-Vacuity Witnesses

The joint hypotheses of the headline theorems are satisfiable by non-degenerate examples:

* `entropy_unionDist_ge_hyps`: the biased coin `A = {0}` with probability `0.01` (Example 2 of
  the paper with `n = 1`, `p = 0.01`) satisfies all hypotheses of Theorem 1, including
  `H(A) > 0` for the strict form `entropy_lt_entropy_unionDist`.
* `key_lemma_hyps`: a single history with `p = 0.01` satisfies the hypotheses of Lemma 1.
* `exists_frequent_element_hyps`: the power set of `[1]` is nonempty, union-closed and
  different from `{∅}`.
-/

public section

open Finset Real

namespace Papers.arxiv_2211_09055

/-- The random subset `A ⊆ [1]` with `A = {0}` with probability `0.01`. -/
noncomputable def coinDist (S : Finset (Fin 1)) : ℝ := if S = ∅ then 99 / 100 else 1 / 100

theorem coinDist_def (S : Finset (Fin 1)) : coinDist S = if S = ∅ then 99 / 100 else 1 / 100 := by
  rw [coinDist]

theorem sum_subsets_fin_one (φ : Finset (Fin 1) → ℝ) : ∑ S, φ S = φ ∅ + φ {0} := by
  refine Fintype.sum_eq_add ∅ {0} (by decide) fun S hS ↦ ?_
  have : ∀ S : Finset (Fin 1), S = ∅ ∨ S = {0} := by decide
  exact absurd hS (by rcases this S with h | h <;> simp [h])

theorem negMulLog_pos_of_mem_Ioo {a : ℝ} (ha0 : 0 < a) (ha1 : a < 1) : 0 < negMulLog a := by
  simp only [negMulLog_def]
  exact mul_pos_of_neg_of_neg (by linarith) (log_neg ha0 ha1)

/-- **Non-vacuity of Theorem 1** (`entropy_unionDist_ge`, `entropy_lt_entropy_unionDist`). -/
theorem entropy_unionDist_ge_hyps :
    (∀ S, 0 ≤ coinDist S) ∧ ∑ S, coinDist S = 1 ∧
      (∀ i : Fin 1, ∑ S with i ∈ S, coinDist S ≤ 1 / 100) ∧ 0 < entropy coinDist := by
  refine ⟨fun S ↦ ?_, ?_, fun i ↦ ?_, ?_⟩
  · rw [coinDist]
    split_ifs <;> norm_num
  · rw [sum_subsets_fin_one]
    simp only [coinDist, singleton_ne_empty, ite_false, ite_true]
    norm_num
  · rw [sum_filter, sum_subsets_fin_one, Subsingleton.elim i 0]
    simp [coinDist]
  · rw [entropy_def, sum_subsets_fin_one]
    simp only [coinDist, singleton_ne_empty, ite_false, ite_true]
    exact add_pos (negMulLog_pos_of_mem_Ioo (by norm_num) (by norm_num))
      (negMulLog_pos_of_mem_Ioo (by norm_num) (by norm_num))

/-- **Non-vacuity of Lemma 1** (`key_lemma`). -/
theorem key_lemma_hyps :
    (∀ _ : Unit, (0 : ℝ) ≤ 1) ∧ ∑ _ : Unit, (1 : ℝ) = 1 ∧ (∀ _ : Unit, (0 : ℝ) ≤ 1 / 100) ∧
      (∀ _ : Unit, (1 / 100 : ℝ) ≤ 1) ∧ ∑ _ : Unit, (1 : ℝ) * (1 / 100) ≤ 1 / 100 ∧
      0 < binEntropy (1 / 100) := by
  refine ⟨fun _ ↦ zero_le_one, by simp, fun _ ↦ by norm_num, fun _ ↦ by norm_num, by simp,
    binEntropy_pos (by norm_num) (by norm_num)⟩

/-- **Non-vacuity of Theorem 2** (`exists_frequent_element`). -/
theorem exists_frequent_element_hyps :
    PaperLib.Finset.IsUnionClosed (univ : Finset (Finset (Fin 1))) ∧
      (univ : Finset (Finset (Fin 1))).Nonempty ∧ (univ : Finset (Finset (Fin 1))) ≠ {∅} :=
  ⟨PaperLib.Finset.isUnionClosed_univ, univ_nonempty, by decide⟩

end Papers.arxiv_2211_09055
