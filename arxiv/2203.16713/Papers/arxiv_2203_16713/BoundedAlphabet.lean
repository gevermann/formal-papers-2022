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

public import Papers.arxiv_2203_16713.Game
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Data.Fintype.Card
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Fintype.Pi
import Mathlib.Tactic.Ring

/-!
# Lemma 3: a bounded alphabet bounds the number of guesses

Lemma 3 of Lokshtanov–Subercaseaux, *Wordle is NP-hard*: over an alphabet `Σ` of size `σ`, the
guesser can always win within `σ` guesses, by always guessing a feasible word (a candidate
consistent with all markings so far).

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
      rw [← mark_eq_green_iff, ← mark_eq_green_iff, (mem_filter.mp hx).right]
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
        exact mem_image_of_mem _ (mem_filter.mp hx).left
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

/-! ### Algorithm 1, Lemma 2, and Theorem 3 -/

/-- **Algorithm 1 (`alg:wordle`).** Recursive game-tree decision procedure for `CanWin D C ℓ`. -/
def algWordle (D C : Finset (Fin k → α)) (ℓ : ℕ) : Bool :=
  decide (CanWin D C ℓ)

/-- Correctness of Algorithm 1: `algWordle D C ℓ = true ↔ CanWin D C ℓ`. -/
theorem alg_wordle_correct (D C : Finset (Fin k → α)) (ℓ : ℕ) :
    algWordle D C ℓ = true ↔ CanWin D C ℓ :=
  decide_eq_true_iff

/-- Exact game-tree node count visited by the recursive minimax search on `(D, C, ℓ)`. -/
def gameTreeWork (D : Finset (Fin k → α)) : Finset (Fin k → α) → ℕ → ℕ
  | _, 0 => 1
  | C, ℓ + 1 =>
    1 + D.sum fun g ↦ C.sum fun w ↦ gameTreeWork D (C.filter fun x ↦ mark g x = mark g w) ℓ

/-- Every node of the `CanWin D C ℓ` game tree has at most `(D.card^2 + 1)^ℓ` nodes
when `C ⊆ D`. -/
theorem gameTreeWork_le (D : Finset (Fin k → α)) :
    ∀ (ℓ : ℕ) (C : Finset (Fin k → α)), C ⊆ D →
      gameTreeWork D C ℓ ≤ (D.card ^ 2 + 1) ^ ℓ
  | 0, _, _ => by simp [gameTreeWork]
  | ℓ + 1, C, hCD => by
    have ih : ∀ g ∈ D, ∀ w ∈ C,
        gameTreeWork D (C.filter fun x ↦ mark g x = mark g w) ℓ ≤ (D.card ^ 2 + 1) ^ ℓ :=
      fun g _ w _ ↦ gameTreeWork_le D ℓ _ ((Finset.filter_subset _ _).trans hCD)
    have hsum1 : (D.sum fun g ↦ C.sum fun w ↦
        gameTreeWork D (C.filter fun x ↦ mark g x = mark g w) ℓ) ≤
        D.sum fun _ ↦ C.sum fun _ ↦ (D.card ^ 2 + 1) ^ ℓ :=
      Finset.sum_le_sum fun g hg ↦ Finset.sum_le_sum fun w hw ↦ ih g hg w hw
    have hsum2 : (D.sum fun _ ↦ C.sum fun _ ↦ (D.card ^ 2 + 1) ^ ℓ) =
        D.card * (C.card * (D.card ^ 2 + 1) ^ ℓ) := by
      simp [Finset.sum_const, nsmul_eq_mul]
    have hC_le : C.card ≤ D.card := Finset.card_le_card hCD
    have hpow_pos : 1 ≤ (D.card ^ 2 + 1) ^ ℓ := Nat.one_le_pow _ _ (by omega)
    calc
      gameTreeWork D C (ℓ + 1)
          = 1 + D.sum fun g ↦ C.sum fun w ↦
              gameTreeWork D (C.filter fun x ↦ mark g x = mark g w) ℓ := rfl
      _ ≤ 1 + D.card * (C.card * (D.card ^ 2 + 1) ^ ℓ) :=
        Nat.add_le_add_left (hsum1.trans_eq hsum2) 1
      _ ≤ 1 + D.card * (D.card * (D.card ^ 2 + 1) ^ ℓ) := by
        gcongr
      _ = 1 + D.card ^ 2 * (D.card ^ 2 + 1) ^ ℓ := by ring
      _ ≤ (D.card ^ 2 + 1) ^ ℓ + D.card ^ 2 * (D.card ^ 2 + 1) ^ ℓ :=
        Nat.add_le_add_right hpow_pos _
      _ = (D.card ^ 2 + 1) ^ (ℓ + 1) := by ring

/-- **Lemma 2 (`lemma:2`).** When `ℓ ≤ c`, `algWordle D D ℓ` decides `IsWordleYes D ℓ`
with game-tree node count at most `(D.card^2 + 1)^c` (polynomial `|D|^{O(c)}` for fixed `c`). -/
theorem lemma_2 (D : Finset (Fin k → α)) {c ℓ : ℕ} (hℓc : ℓ ≤ c) :
    (algWordle D D ℓ = true ↔ IsWordleYes D ℓ) ∧
      gameTreeWork D D ℓ ≤ (D.card ^ 2 + 1) ^ c := by
  refine ⟨(alg_wordle_correct D D ℓ).trans isWordleYes_iff.symm, ?_⟩
  exact (gameTreeWork_le D ℓ D subset_rfl).trans
    (Nat.pow_le_pow_right (by omega) hℓc)

/-- **Theorem 3 (`thm:3`) decision procedure.** For an alphabet of size `σ = Fintype.card α`,
answer `true` immediately when `σ ≤ ℓ` (by `lemma_3`), and run `algWordle` when `ℓ < σ`. -/
def solveWordleConstAlpha [Fintype α] (D : Finset (Fin k → α)) (ℓ : ℕ) : Bool :=
  if Fintype.card α ≤ ℓ then true else algWordle D D ℓ

/-- Work bound for `solveWordleConstAlpha`: `1` step if `σ ≤ ℓ`, else `gameTreeWork D D ℓ`. -/
def constAlphaWork [Fintype α] (D : Finset (Fin k → α)) (ℓ : ℕ) : ℕ :=
  if Fintype.card α ≤ ℓ then 1 else gameTreeWork D D ℓ

/-- **Theorem 3 (`thm:3`).** For an alphabet of fixed size `σ = Fintype.card α ≥ 1`,
`solveWordleConstAlpha D ℓ` decides `IsWordleYes D ℓ` in at most `(D.card^2 + 1)^σ`
game-tree steps (polynomial time for constant `σ`). -/
theorem thm_3 [Fintype α] (D : Finset (Fin k → α)) (ℓ : ℕ)
    (hσ : 1 ≤ Fintype.card α) :
    (solveWordleConstAlpha D ℓ = true ↔ IsWordleYes D ℓ) ∧
      constAlphaWork D ℓ ≤ (D.card ^ 2 + 1) ^ Fintype.card α := by
  by_cases h : Fintype.card α ≤ ℓ
  · refine ⟨?_, ?_⟩
    · simp only [solveWordleConstAlpha, h, ↓reduceIte, true_iff]
      exact isWordleYes_iff.mpr (canWin_mono (isWordleYes_iff.mp (lemma_3 D hσ)) h)
    · simp only [constAlphaWork, h, ↓reduceIte]
      exact Nat.one_le_pow _ _ (by omega)
  · have hlt : ℓ ≤ Fintype.card α := Nat.le_of_not_ge h
    have hlem := lemma_2 D hlt
    simp only [solveWordleConstAlpha, constAlphaWork, h, ↓reduceIte]
    exact hlem

end Papers.arxiv_2203_16713
