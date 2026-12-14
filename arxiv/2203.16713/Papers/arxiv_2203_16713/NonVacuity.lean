/-
Copyright (c) 2026 Formal Papers Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Formal Papers Contributors
-/
module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Daniel Lokshtanov, Bernardo Subercaseaux,
   "Wordle is NP-hard", arXiv:2203.16713 (v2), https://arxiv.org/abs/2203.16713. Original paper
   copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2203_16713.Reduction
public import Papers.arxiv_2203_16713.DominatingSet

/-!
# Non-vacuity witnesses

The joint hypotheses of the headline theorems are satisfiable by non-degenerate examples:

- `mark_example` (in `Game.lean`): the marking of a guess with a repeated letter.
- `thm_1_repaired_hyps`: `F = {{0, 1}, {0}}` with `c = 1` is a positive instance of
  `Almost Set Cover`, and the repaired dictionary `D'_F` is won within `c + 1 = 2` guesses.
- `thm_1_backward_hyps`: `D_F` for `F = {{0, 1}, {0}}` is won within `3` guesses, giving the
  almost-cover with `c = 2`.
- `thm_2_hyps`: the complete graph `K₅` is `4`-regular and has the dominating set `{0}`.
-/

public section

open Finset

namespace Papers.arxiv_2203_16713

/-- **Non-vacuity of `thm_1_repaired`.** -/
theorem thm_1_repaired_hyps :
    AlmostSetCover cexFamily 1 ∧ IsWordleYes (dictF' cexFamily) (1 + 1) :=
  ⟨thm_1_counterexample.left, thm_1_repaired_forward le_rfl thm_1_counterexample.left⟩

/-- **Non-vacuity of `thm_1_backward`.** -/
theorem thm_1_backward_hyps : IsWordleYes (dictF cexFamily) (2 + 1) :=
  thm_1_backward_example

/-- **Non-vacuity of `thm_2_lower` and `thm_2_upper`.** -/
theorem thm_2_hyps : (⊤ : SimpleGraph (Fin 5)).IsRegularOfDegree 4 ∧
    (⊤ : SimpleGraph (Fin 5)).IsDominatingSet (({0} : Finset (Fin 5)) : Set (Fin 5)) := by
  refine ⟨fun v ↦ ?_, SimpleGraph.isDominatingSet_iff.mpr fun u ↦ ?_⟩
  · simp
  · by_cases hu : u = 0
    · exact Or.inl (by simp [hu])
    · exact Or.inr ⟨0, by simp, by simpa using hu⟩

/-- The upper bound of Theorem 2 for `K₅`: the guesser wins within `5` guesses. -/
theorem thm_2_example : ∃ nb, IsNbEnum (⊤ : SimpleGraph (Fin 5)) nb ∧
    IsWordleYes (dictG nb) (#({0} : Finset (Fin 5)) + 4) := by
  obtain ⟨nb, hnb⟩ := exists_isNbEnum thm_2_hyps.left
  exact ⟨nb, hnb, thm_2_upper hnb thm_2_hyps.right⟩

end Papers.arxiv_2203_16713
