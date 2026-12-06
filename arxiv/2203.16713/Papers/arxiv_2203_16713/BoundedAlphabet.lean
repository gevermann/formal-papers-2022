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

public import Papers.arxiv_2203_16713.Game
public import Mathlib.Data.Fintype.Card
import Mathlib.Data.Fintype.Pi

/-!
# Lemma 3: a bounded alphabet bounds the number of guesses

Lemma 3 of Lokshtanov–Subercaseaux, *Wordle is NP-hard* (`wordle.tex:340–352`): over an
alphabet `Σ` of size `σ`, the guesser can always win within `σ` guesses, by always guessing a
feasible word (a candidate consistent with all markings so far).

The proof tracks the sets `S(i) = {w[i] : w feasible}`. After a feasible guess `g`, every `S(i)`
either becomes the singleton `{g[i]}` (if `g[i]` is green) or loses the letter `g[i]`.

The statement needs `σ ≥ 1`. For `σ = 0` it fails in the degenerate case `k = 0`, where the
dictionary consisting of the empty word needs one guess (`lemma_3_degenerate`).

## Main declarations

- `canWin_of_card_image_le`: the inductive invariant.
- `lemma_3`: `(D, σ) ∈ Wordle` for every dictionary `D` over an alphabet of size `σ ≥ 1`.
-/

public section

open Finset

namespace Papers.arxiv_2203_16713

variable {α : Type*} [DecidableEq α] {k : ℕ}

/-- **The invariant of Lemma 3.** If every position takes at most `ℓ` letters among the
candidates `C ⊆ D`, and `ℓ ≥ 1` when `C` is nonempty, then guessing feasible words wins within
`ℓ` guesses. -/
theorem canWin_of_card_image_le {D : Finset (Fin k → α)} :
    ∀ (ℓ : ℕ) (C : Finset (Fin k → α)), C ⊆ D → (∀ i, #(C.image fun x ↦ x i) ≤ ℓ) →
      (C.Nonempty → 1 ≤ ℓ) → CanWin D C ℓ := by
  intro ℓ
  induction ℓ with
  | zero =>
    intro C _ _ hne
    rw [canWin_zero]
    by_contra h
    exact absurd (hne (nonempty_iff_ne_empty.mpr h)) (by omega)
  | succ ℓ ih =>
    intro C hCD hcard _
    rw [canWin_succ]
    rcases C.eq_empty_or_nonempty with hC | ⟨g, hg⟩
    · exact Or.inl hC
    refine Or.inr ⟨g, hCD hg, fun w hw ↦ ?_⟩
    by_cases hall : ∀ i, #(C.image fun x ↦ x i) ≤ 1
    · left
      funext i
      exact card_le_one.mp (hall i) _ (mem_image_of_mem _ hg) _ (mem_image_of_mem _ hw)
    by_cases hgw : g = w
    · exact Or.inl hgw
    right
    push Not at hall
    obtain ⟨i₀, hi₀⟩ := hall
    have hℓ : 1 ≤ ℓ := by have := hcard i₀; omega
    refine ih _ ((filter_subset _ _).trans hCD) (fun i ↦ ?_) (fun _ ↦ hℓ)
    have hgreen : ∀ x ∈ C.filter (fun x ↦ mark g x = mark g w), (g i = x i ↔ g i = w i) := by
      intro x hx
      rw [← mark_eq_green_iff, ← mark_eq_green_iff, (mem_filter.mp hx).2]
    by_cases hwi : g i = w i
    · refine le_trans (card_le_one.mpr fun a ha b hb ↦ ?_) hℓ
      obtain ⟨x, hx, rfl⟩ := mem_image.mp ha
      obtain ⟨y, hy, rfl⟩ := mem_image.mp hb
      rw [← (hgreen x hx).mpr hwi, ← (hgreen y hy).mpr hwi]
    · have hsub : (C.filter fun x ↦ mark g x = mark g w).image (fun x ↦ x i) ⊆
          (C.image fun x ↦ x i).erase (g i) := by
        intro a ha
        obtain ⟨x, hx, rfl⟩ := mem_image.mp ha
        refine mem_erase.mpr ⟨fun h ↦ hwi ((hgreen x hx).mp h.symm), ?_⟩
        exact mem_image_of_mem _ (mem_filter.mp hx).1
      have := card_le_card hsub
      rw [card_erase_of_mem (mem_image_of_mem _ hg)] at this
      have := hcard i
      omega

/-- **Lemma 3.** Over an alphabet of size `σ ≥ 1`, the guesser can always win within `σ`
guesses. -/
theorem lemma_3 [Fintype α] (D : Finset (Fin k → α)) (hσ : 1 ≤ Fintype.card α) :
    IsWordleYes D (Fintype.card α) :=
  isWordleYes_iff.mpr <|
    canWin_of_card_image_le _ D subset_rfl (fun _ ↦ card_le_univ _) fun _ ↦ hσ

/-- **Lemma 3 needs `σ ≥ 1`.** Over the empty alphabet, the dictionary consisting of the empty
word (`k = 0`) cannot be won with `σ = 0` guesses. -/
theorem lemma_3_degenerate :
    ¬IsWordleYes ({Fin.elim0} : Finset (Fin 0 → Empty)) (Fintype.card Empty) := by
  rw [isWordleYes_iff, Fintype.card_empty, canWin_zero]
  exact singleton_ne_empty _

end Papers.arxiv_2203_16713
