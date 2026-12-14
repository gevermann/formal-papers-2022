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

public import Mathlib.Data.Finset.Card
public import Mathlib.Data.Fintype.Pi
public import Mathlib.Data.Fin.VecNotation
import Mathlib.Data.Fintype.Card

/-!
# The game of Wordle

Section 1 and the problem definition of Section 2 of Lokshtanov–Subercaseaux, *Wordle is
NP-hard*.

Words of length `k` over an alphabet `α` are functions `Fin k → α`. For a guess `p` and a secret
word `w`, the *marking* `mark p w : Fin k → Color` follows the paper's procedure verbatim:
iterating over the indices `i` in increasing order, `w[i]` marks `p[i]` green if
`w[i] = p[i]`; otherwise, if the set `S_i = {j : p[j] = w[i], p[j] unmarked}` is nonempty,
`w[i]` marks `p[min S_i]` yellow. Letters left unmarked are gray.

`CanWin D C ℓ` says that a guesser who may guess any word of the dictionary `D`, and who knows
that the secret lies in `C`, can guarantee to guess the secret within `ℓ` guesses. After a guess
`g`, the candidates are the words of `C` that would have produced the same marking as the
secret. `D` is a positive instance of `Wordle` with `ℓ` guesses iff `CanWin D D ℓ`.

## Main declarations

- `mark`, `CanWin`, `IsWordleYes`.
- `mark_eq_green_iff`: `p[j]` is marked green iff `p[j] = w[j]`.
- `exists_eq_of_mark_eq_yellow`: a yellow letter of the guess occurs in the secret.
- `mark_eq_of_single`: the marking when only one letter of the secret can interact with the
  guess.
- `canWin_of_list`: a fixed sequence of guesses that isolates every secret not among them.
- `canWin_card`: guessing candidates one by one wins within `|C|` guesses.
-/

public section

namespace Papers.arxiv_2203_16713

/-- The colors used to mark the letters of a guess. -/
inductive Color
  | green
  | yellow
  | gray
  deriving DecidableEq

variable {α : Type*} [DecidableEq α] {k : ℕ}

/-- The position marked yellow by the letter `w[i]`: the first unmarked `j` with `p[j] = w[i]`,
if any. -/
@[expose] def yellowTarget (p w : Fin k → α) (st : Fin k → Option Color) (i : Fin k) :
    Option (Fin k) :=
  (List.finRange k).find? fun j ↦ decide (p j = w i ∧ st j = none)

/-- One step of the marking procedure, for the index `i` of the secret word `w`. The state
records the marks given so far (`none` = unmarked). -/
@[expose] def markStep (p w : Fin k → α) (st : Fin k → Option Color) (i : Fin k) :
    Fin k → Option Color :=
  if w i = p i then Function.update st i (some .green)
  else (yellowTarget p w st i).elim st fun j ↦ Function.update st j (some .yellow)

/-- The marks after iterating over all indices `i = 0, …, k - 1`. -/
@[expose] def markState (p w : Fin k → α) : Fin k → Option Color :=
  (List.finRange k).foldl (markStep p w) (fun _ ↦ none)

/-- The marking of the guess `p` when the secret word is `w`; unmarked letters are gray. -/
@[expose] def mark (p w : Fin k → α) (j : Fin k) : Color := (markState p w j).getD .gray

/-- `CanWin D C ℓ`: guessing words of `D`, the guesser can guarantee to find a secret word known
to lie in `C` within `ℓ` guesses. After a wrong guess `g` with secret `w`, the remaining
candidates are the words `x ∈ C` with `mark g x = mark g w`. -/
def CanWin (D : Finset (Fin k → α)) : Finset (Fin k → α) → ℕ → Prop
  | C, 0 => C = ∅
  | C, ℓ + 1 => C = ∅ ∨ ∃ g ∈ D, ∀ w ∈ C, g = w ∨
      CanWin D (C.filter fun x ↦ mark g x = mark g w) ℓ

/-- The decision problem `Wordle`: `(D, ℓ)` is a positive instance iff there is a winning
strategy for the guesser with at most `ℓ` guesses. -/
def IsWordleYes (D : Finset (Fin k → α)) (ℓ : ℕ) : Prop := CanWin D D ℓ

theorem canWin_zero {D C : Finset (Fin k → α)} : CanWin D C 0 ↔ C = ∅ := by
  rw [CanWin]

theorem canWin_succ {D C : Finset (Fin k → α)} {ℓ : ℕ} :
    CanWin D C (ℓ + 1) ↔ C = ∅ ∨ ∃ g ∈ D, ∀ w ∈ C, g = w ∨
      CanWin D (C.filter fun x ↦ mark g x = mark g w) ℓ := by
  rw [CanWin]

theorem isWordleYes_iff {D : Finset (Fin k → α)} {ℓ : ℕ} : IsWordleYes D ℓ ↔ CanWin D D ℓ :=
  Iff.rfl

instance decidableCanWin (D : Finset (Fin k → α)) :
    ∀ (C : Finset (Fin k → α)) (ℓ : ℕ), Decidable (CanWin D C ℓ)
  | _, 0 => decidable_of_iff _ canWin_zero.symm
  | _, ℓ + 1 =>
    haveI := fun C' ↦ decidableCanWin D C' ℓ
    decidable_of_iff _ canWin_succ.symm

instance (D : Finset (Fin k → α)) (ℓ : ℕ) : Decidable (IsWordleYes D ℓ) :=
  decidable_of_iff _ isWordleYes_iff.symm

/-! ### The marking procedure -/

section Mark

variable {p w : Fin k → α}

theorem yellowTarget_spec {st : Fin k → Option Color} {i j₀ : Fin k}
    (hf : yellowTarget p w st i = some j₀) : p j₀ = w i ∧ st j₀ = none := by
  unfold yellowTarget at hf
  simpa using List.find?_some hf

theorem markStep_of_eq {st : Fin k → Option Color} {i : Fin k} (hwi : w i = p i) :
    markStep p w st i = Function.update st i (some .green) := by
  unfold markStep
  rw [ite_eq_left hwi]

theorem markStep_of_ne_none {st : Fin k → Option Color} {i : Fin k} (hwi : ¬w i = p i)
    (hf : yellowTarget p w st i = none) : markStep p w st i = st := by
  unfold markStep
  rw [ite_eq_right hwi, hf]
  rfl

theorem markStep_of_ne_some {st : Fin k → Option Color} {i j₀ : Fin k} (hwi : ¬w i = p i)
    (hf : yellowTarget p w st i = some j₀) :
    markStep p w st i = Function.update st j₀ (some .yellow) := by
  unfold markStep
  rw [ite_eq_right hwi, hf]
  rfl

theorem markStep_green_sound {st : Fin k → Option Color}
    (h : ∀ j, st j = some .green → p j = w j) (i : Fin k) :
    ∀ j, markStep p w st i j = some .green → p j = w j := by
  intro j hj
  by_cases hwi : w i = p i
  · rw [markStep_of_eq hwi] at hj
    by_cases hji : j = i
    · subst hji; exact hwi.symm
    · rw [Function.update_of_ne hji] at hj; exact h j hj
  · rcases hf : yellowTarget p w st i with _ | j₀
    · rw [markStep_of_ne_none hwi hf] at hj; exact h j hj
    · rw [markStep_of_ne_some hwi hf] at hj
      by_cases hj₀ : j = j₀
      · subst hj₀; simp at hj
      · rw [Function.update_of_ne hj₀] at hj; exact h j hj

theorem markStep_green_mono {st : Fin k → Option Color} {j : Fin k}
    (h : st j = some .green) (i : Fin k) : markStep p w st i j = some .green := by
  by_cases hwi : w i = p i
  · rw [markStep_of_eq hwi]
    by_cases hji : j = i
    · subst hji; simp
    · rw [Function.update_of_ne hji]; exact h
  · rcases hf : yellowTarget p w st i with _ | j₀
    · rw [markStep_of_ne_none hwi hf]; exact h
    · rw [markStep_of_ne_some hwi hf]
      have hne : j ≠ j₀ := by
        rintro rfl
        have hnone := (yellowTarget_spec hf).right
        rw [h] at hnone
        exact absurd hnone (by simp)
      rw [Function.update_of_ne hne]; exact h

theorem markStep_self_green {st : Fin k → Option Color} {i : Fin k} (h : w i = p i) :
    markStep p w st i i = some .green := by
  rw [markStep_of_eq h]
  simp

theorem markStep_yellow_sound {st : Fin k → Option Color}
    (h : ∀ j, st j = some .yellow → ∃ i, w i = p j) (i : Fin k) :
    ∀ j, markStep p w st i j = some .yellow → ∃ i, w i = p j := by
  intro j hj
  by_cases hwi : w i = p i
  · rw [markStep_of_eq hwi] at hj
    by_cases hji : j = i
    · subst hji; simp at hj
    · rw [Function.update_of_ne hji] at hj; exact h j hj
  · rcases hf : yellowTarget p w st i with _ | j₀
    · rw [markStep_of_ne_none hwi hf] at hj; exact h j hj
    · rw [markStep_of_ne_some hwi hf] at hj
      by_cases hj₀ : j = j₀
      · subst hj₀
        exact ⟨i, (yellowTarget_spec hf).left.symm⟩
      · rw [Function.update_of_ne hj₀] at hj; exact h j hj

theorem markStep_yellow_mono {st : Fin k → Option Color} {j : Fin k}
    (h : st j = some .yellow) (hj : w j ≠ p j) (i : Fin k) :
    markStep p w st i j = some .yellow := by
  by_cases hwi : w i = p i
  · rw [markStep_of_eq hwi]
    have hji : j ≠ i := by rintro rfl; exact hj hwi
    rw [Function.update_of_ne hji]; exact h
  · rcases hf : yellowTarget p w st i with _ | j₀
    · rw [markStep_of_ne_none hwi hf]; exact h
    · rw [markStep_of_ne_some hwi hf]
      have hne : j ≠ j₀ := by
        rintro rfl
        have hnone := (yellowTarget_spec hf).right
        rw [h] at hnone
        exact absurd hnone (by simp)
      rw [Function.update_of_ne hne]; exact h

/-- Invariants of a single step are preserved along the fold. -/
theorem foldl_markStep_induction (P : (Fin k → Option Color) → Prop)
    (hP : ∀ st i, P st → P (markStep p w st i)) :
    ∀ (l : List (Fin k)) (st : Fin k → Option Color), P st → P (l.foldl (markStep p w) st)
  | [], _, h => h
  | i :: l, st, h => foldl_markStep_induction P hP l _ (hP st i h)

theorem markState_green_sound (j : Fin k) (h : markState p w j = some .green) : p j = w j := by
  have := foldl_markStep_induction (p := p) (w := w)
    (fun st ↦ ∀ j, st j = some .green → p j = w j)
    (fun st i h ↦ markStep_green_sound h i) (List.finRange k) (fun _ ↦ none) (by simp)
  exact this j h

theorem foldl_green_of_mem {j : Fin k} (hj : p j = w j) :
    ∀ (l : List (Fin k)) (st : Fin k → Option Color), (st j = some .green ∨ j ∈ l) →
      (l.foldl (markStep p w) st) j = some .green
  | [], _, h => by simpa using h
  | i :: l, st, h => by
    refine foldl_green_of_mem hj l _ ?_
    rcases h with h | h
    · exact Or.inl (markStep_green_mono h i)
    · rcases List.mem_cons.mp h with rfl | h
      · exact Or.inl (markStep_self_green hj.symm)
      · exact Or.inr h

/-- **Green marks.** `p[j]` is marked green iff `p[j] = w[j]`. -/
theorem mark_eq_green_iff {j : Fin k} : mark p w j = .green ↔ p j = w j := by
  constructor
  · intro h
    unfold mark at h
    rcases hs : markState p w j with _ | c
    · rw [hs] at h; simp at h
    · rw [hs] at h
      simp only [Option.getD_some] at h
      subst h
      exact markState_green_sound j hs
  · intro h
    unfold mark markState
    rw [foldl_green_of_mem h _ _ (Or.inr (List.mem_finRange j))]
    rfl

/-- The guess `p` is marked all green iff it is the secret word. -/
theorem mark_eq_mark_self_iff {p w : Fin k → α} : mark p w = mark p p ↔ p = w := by
  constructor
  · intro h
    funext j
    have : mark p p j = .green := mark_eq_green_iff.mpr rfl
    rw [← h] at this
    exact mark_eq_green_iff.mp this
  · rintro rfl; rfl

/-- Two words receive the same marking from `g` only if they agree with `g` at the same
positions. -/
theorem eq_iff_of_mark_eq {g x y : Fin k → α} (h : mark g x = mark g y) (j : Fin k) :
    g j = x j ↔ g j = y j := by
  rw [← mark_eq_green_iff, ← mark_eq_green_iff, h]

/-- **Yellow marks.** If `p[j]` is marked yellow, then the letter `p[j]` occurs in `w`, and
`p[j] ≠ w[j]`. -/
theorem exists_eq_of_mark_eq_yellow {j : Fin k} (h : mark p w j = .yellow) :
    (∃ i, w i = p j) ∧ p j ≠ w j := by
  refine ⟨?_, fun he ↦ by rw [mark_eq_green_iff.mpr he] at h; exact absurd h (by decide)⟩
  unfold mark at h
  rcases hs : markState p w j with _ | c
  · rw [hs] at h; simp at h
  · rw [hs] at h
    simp only [Option.getD_some] at h
    subst h
    have := foldl_markStep_induction (p := p) (w := w)
      (fun st ↦ ∀ j, st j = some .yellow → ∃ i, w i = p j)
      (fun st i h ↦ markStep_yellow_sound h i) (List.finRange k) (fun _ ↦ none) (by simp)
    exact this j hs

/-- If no letter of `p` occurs in `w`, then every letter of `p` is marked gray. -/
theorem mark_eq_gray_of_forall_ne (h : ∀ i j, w i ≠ p j) : mark p w = fun _ ↦ .gray := by
  funext j
  rcases hm : mark p w j with _ | _ | _
  · exact absurd (mark_eq_green_iff.mp hm).symm (h j j)
  · obtain ⟨⟨i, hi⟩, -⟩ := exists_eq_of_mark_eq_yellow hm
    exact absurd hi (h i j)
  · rfl

theorem markStep_eq_self {st : Fin k → Option Color} {i : Fin k} (hi : w i ≠ p i)
    (hj : ∀ j, p j ≠ w i) : markStep p w st i = st := by
  refine markStep_of_ne_none hi ?_
  unfold yellowTarget
  rw [List.find?_eq_none]
  intro j _
  simp [hj j]

theorem foldl_markStep_single {u : Fin k} (hstep : ∀ st i, i ≠ u → markStep p w st i = st) :
    ∀ (l : List (Fin k)) (st : Fin k → Option Color), l.Nodup →
      l.foldl (markStep p w) st = if u ∈ l then markStep p w st u else st
  | [], _, _ => by simp
  | i :: l, st, hl => by
    obtain ⟨hi_not_mem, hl_nodup⟩ := List.nodup_cons.mp hl
    rw [List.foldl_cons, foldl_markStep_single hstep l _ hl_nodup]
    by_cases hiu : i = u
    · subst hiu
      simp [hi_not_mem]
    · rw [hstep st i hiu]
      simp [List.mem_cons, Ne.symm hiu]

/-- **One active letter.** Suppose that `w[u] ≠ p[u]`, and that for every other index `i`,
`w[i] ≠ p[i]` and the letter `w[i]` does not occur in `p`. Then the only non-gray letter of `p`
is the first occurrence of the letter `w[u]`, which is marked yellow. -/
theorem mark_eq_of_single {u : Fin k} (hu : w u ≠ p u)
    (h : ∀ i, i ≠ u → w i ≠ p i ∧ ∀ j, p j ≠ w i) :
    mark p w = fun j ↦
      if (List.finRange k).find? (fun j ↦ decide (p j = w u)) = some j then .yellow
      else .gray := by
  have hstep : ∀ st i, i ≠ u → markStep p w st i = st := fun st i hi ↦
    markStep_eq_self (h i hi).left (h i hi).right
  funext j
  unfold mark markState
  rw [foldl_markStep_single hstep _ _ (List.nodup_finRange k),
    ite_eq_left (List.mem_finRange u)]
  have hfind : yellowTarget p w (fun _ ↦ none) u =
      (List.finRange k).find? (fun j ↦ decide (p j = w u)) := by
    unfold yellowTarget
    congr 1
    funext j
    simp
  rcases hf : (List.finRange k).find? (fun j ↦ decide (p j = w u)) with _ | j₀
  · rw [markStep_of_ne_none hu (hfind.trans hf)]
    simp
  · rw [markStep_of_ne_some hu (hfind.trans hf)]
    by_cases hj : j = j₀
    · subst hj; simp
    · rw [Function.update_of_ne hj]
      simp [Ne.symm hj]

/-- Two secrets with one active letter each, and the same active letter, are marked alike. -/
theorem mark_eq_mark_of_single {w' : Fin k → α} {u u' : Fin k} (hu : w u ≠ p u)
    (h : ∀ i, i ≠ u → w i ≠ p i ∧ ∀ j, p j ≠ w i) (hu' : w' u' ≠ p u')
    (h' : ∀ i, i ≠ u' → w' i ≠ p i ∧ ∀ j, p j ≠ w' i) (heq : w u = w' u') :
    mark p w = mark p w' := by
  rw [mark_eq_of_single hu h, mark_eq_of_single hu' h', heq]

/-- **First letter of the secret.** If the letters of `p` are distinct, `w[0] ≠ p[0]`, the letter
`w[0]` occurs in `p` at position `j`, and `w[j] ≠ p[j]`, then `p[j]` is marked yellow. -/
theorem mark_eq_yellow_of_first {n : ℕ} {p w : Fin (n + 1) → α} (hp : Function.Injective p)
    {j : Fin (n + 1)} (h0 : w 0 ≠ p 0) (hj : p j = w 0) (hwj : w j ≠ p j) :
    mark p w j = .yellow := by
  unfold mark markState
  rw [List.finRange_succ, List.foldl_cons]
  have hfirst : markStep p w (fun _ ↦ none) 0 j = some .yellow := by
    rcases hf : yellowTarget p w (fun _ ↦ none) 0 with _ | j₀
    · unfold yellowTarget at hf
      rw [List.find?_eq_none] at hf
      exact absurd (by simp [hj]) (hf j (List.mem_finRange j))
    · rw [markStep_of_ne_some h0 hf]
      have : j₀ = j := hp ((yellowTarget_spec hf).left.trans hj.symm)
      subst this
      simp
  have := foldl_markStep_induction (p := p) (w := w) (fun st ↦ st j = some .yellow)
    (fun st i h ↦ markStep_yellow_mono h hwj i) ((List.finRange n).map Fin.succ) _ hfirst
  simp only [this]
  rfl

/-- **The marking with repeated letters.** For the guess `aab` and the secret `bca`, only the
first `a` is yellow, the second `a` is gray, and `b` is yellow. -/
theorem mark_example :
    mark (![0, 0, 1] : Fin 3 → Fin 3) ![1, 2, 0] = ![.yellow, .gray, .yellow] := by
  decide

end Mark

/-! ### Strategies -/

section Strategy

variable {D : Finset (Fin k → α)}

/-- `CanWin` is monotone in the number of guesses. -/
theorem canWin_mono {C : Finset (Fin k → α)} {ℓ ℓ' : ℕ} (h : CanWin D C ℓ) (hℓ : ℓ ≤ ℓ') :
    CanWin D C ℓ' := by
  induction ℓ generalizing C ℓ' with
  | zero =>
    rw [canWin_zero] at h
    subst h
    cases ℓ' with
    | zero => exact canWin_zero.mpr rfl
    | succ ℓ' => exact canWin_succ.mpr (Or.inl rfl)
  | succ ℓ ih =>
    obtain ⟨ℓ', rfl⟩ := Nat.exists_eq_add_of_le hℓ
    rw [show ℓ + 1 + ℓ' = (ℓ + ℓ') + 1 by omega, canWin_succ]
    rcases canWin_succ.mp h with h | ⟨g, hg, hw⟩
    · exact Or.inl h
    · exact Or.inr ⟨g, hg, fun w hw' ↦ (hw w hw').imp_right fun h' ↦ ih h' (by omega)⟩

theorem mem_filter_mark_self {C : Finset (Fin k → α)} {g w : Fin k → α} (hw : w ∈ C) :
    w ∈ C.filter fun x ↦ mark g x = mark g w :=
  Finset.mem_filter.mpr ⟨hw, rfl⟩

/-- **Guessing candidates.** If `C ⊆ D` and `|C| ≤ n`, guessing the candidates one by one wins
within `n` guesses: each wrong guess eliminates itself. -/
theorem canWin_of_card_le :
    ∀ (n : ℕ) (C : Finset (Fin k → α)), C ⊆ D → C.card ≤ n → CanWin D C n
  | 0, C, _, h => canWin_zero.mpr (Finset.card_eq_zero.mp (by omega))
  | n + 1, C, hC, h => by
    refine canWin_succ.mpr ?_
    rcases C.eq_empty_or_nonempty with h0 | ⟨g, hg⟩
    · exact Or.inl h0
    refine Or.inr ⟨g, hC hg, fun w hw ↦ ?_⟩
    by_cases hgw : g = w
    · exact Or.inl hgw
    right
    refine canWin_of_card_le n _ ((Finset.filter_subset _ _).trans hC) ?_
    have hsub : (C.filter fun x ↦ mark g x = mark g w) ⊆ C.erase g := by
      intro x hx
      obtain ⟨hxC, hmx⟩ := Finset.mem_filter.mp hx
      refine Finset.mem_erase.mpr ⟨?_, hxC⟩
      rintro rfl
      exact hgw (mark_eq_mark_self_iff.mp hmx.symm)
    have := Finset.card_le_card hsub
    rw [Finset.card_erase_of_mem hg] at this
    omega

/-- Guessing the candidates one by one wins within `|C|` guesses. -/
theorem canWin_card {C : Finset (Fin k → α)} (hC : C ⊆ D) : CanWin D C C.card :=
  canWin_of_card_le _ C hC le_rfl

/-- **A fixed sequence of guesses.** Let `gs` be a list of guesses from `D`, and suppose that
every secret `w ∈ C ⊆ D` either occurs in `gs`, or all candidates `x ∈ C` consistent with the
markings of all guesses in `gs` lie in a set `K` with at most `r` elements. Then the guesser wins
within `|gs| + r` guesses. -/
theorem canWin_of_list {r : ℕ} :
    ∀ (gs : List (Fin k → α)) (C : Finset (Fin k → α)), C ⊆ D → (∀ g ∈ gs, g ∈ D) →
      (∀ w ∈ C, w ∈ gs ∨ ∃ K : Finset (Fin k → α), K.card ≤ r ∧
        ∀ x ∈ C, (∀ g ∈ gs, mark g x = mark g w) → x ∈ K) →
      CanWin D C (gs.length + r)
  | [], C, hC, _, h => by
    rw [List.length_nil, zero_add]
    rcases C.eq_empty_or_nonempty with hC0 | ⟨w, hw⟩
    · subst hC0; exact canWin_mono (canWin_zero.mpr rfl) (Nat.zero_le _)
    · rcases h w hw with h' | ⟨K, hK, hCK⟩
      · exact absurd h' List.not_mem_nil
      · refine canWin_of_card_le r C hC ((Finset.card_le_card fun x hx ↦ ?_).trans hK)
        exact hCK x hx fun g hg ↦ absurd hg List.not_mem_nil
  | g :: gs, C, hC, hgs, h => by
    rw [List.length_cons, show gs.length + 1 + r = (gs.length + r) + 1 by omega, canWin_succ]
    refine Or.inr ⟨g, hgs g List.mem_cons_self, fun w hw ↦ ?_⟩
    by_cases hgw : g = w
    · exact Or.inl hgw
    right
    refine canWin_of_list gs _ ((Finset.filter_subset _ _).trans hC)
      (fun g' hg' ↦ hgs g' (List.mem_cons_of_mem g hg')) fun w' hw' ↦ ?_
    obtain ⟨hw'C, hmw'⟩ := Finset.mem_filter.mp hw'
    rcases h w' hw'C with h' | ⟨K, hK, hCK⟩
    · rcases List.mem_cons.mp h' with rfl | h'
      · exact absurd (mark_eq_mark_self_iff.mp hmw'.symm) hgw
      · exact Or.inl h'
    · refine Or.inr ⟨K, hK, fun x hx hxw ↦ ?_⟩
      obtain ⟨hxC, hmx⟩ := Finset.mem_filter.mp hx
      refine hCK x hxC fun g' hg' ↦ ?_
      rcases List.mem_cons.mp hg' with rfl | hg'
      · exact hmx.trans hmw'.symm
      · exact hxw g' hg'

/-- Winning within one guess is only possible when at most one candidate remains. -/
theorem card_le_one_of_canWin_one {C : Finset (Fin k → α)} (h : CanWin D C 1) : C.card ≤ 1 := by
  rcases canWin_succ.mp h with rfl | ⟨g, _, hw⟩
  · simp
  · refine Finset.card_le_one.mpr fun x hx y hy ↦ ?_
    have eq_g : ∀ w ∈ C, g = w := fun w hwC ↦ by
      rcases hw w hwC with rfl | h0
      · rfl
      · rw [canWin_zero] at h0
        have hm := mem_filter_mark_self (C := C) (g := g) hwC
        rw [h0] at hm
        exact absurd hm (Finset.notMem_empty _)
    exact (eq_g x hx).symm.trans (eq_g y hy)

/-- **Adversary argument.** Let `e : β → word` be injective on `E`, with `e '' E ⊆ C`. Suppose
that every guess `g ∈ D` *touches* a set `T g`, and that the secrets `e u` with `u ∈ E \ T g` are
all different from `g` and all receive the same marking from `g`. If the guesser can win within
`ℓ` guesses, then some at most `ℓ - 1` guesses touch all but at most one element of `E`. -/
theorem exists_touch_of_canWin {β : Type*} [DecidableEq β] (e : β → Fin k → α)
    (T : (Fin k → α) → Finset β)
    (hT : ∀ g ∈ D, ∀ u v : β, u ∉ T g → v ∉ T g → e u ≠ g ∧ mark g (e u) = mark g (e v)) :
    ∀ (ℓ : ℕ) (C : Finset (Fin k → α)) (E : Finset β), Set.InjOn e E →
      (∀ u ∈ E, e u ∈ C) → CanWin D C ℓ →
      ∃ G ⊆ D, G.card ≤ ℓ - 1 ∧ (E \ G.biUnion T).card ≤ 1 := by
  intro ℓ
  induction ℓ with
  | zero =>
    intro C E _ hE hC
    rw [canWin_zero] at hC
    subst hC
    refine ⟨∅, Finset.empty_subset _, by simp, ?_⟩
    rcases E.eq_empty_or_nonempty with rfl | ⟨u, hu⟩
    · simp
    · exact absurd (hE u hu) (Finset.notMem_empty _)
  | succ ℓ ih =>
    intro C E hinj hE hC
    by_cases hE1 : E.card ≤ 1
    · exact ⟨∅, Finset.empty_subset _, by simp, by simpa using hE1⟩
    obtain ⟨u₁, hu₁, u₂, hu₂, hne⟩ := Finset.one_lt_card.mp (not_le.mp hE1)
    cases ℓ with
    | zero =>
      exfalso
      have hC1 := Finset.card_le_one.mp (card_le_one_of_canWin_one hC)
      exact hne (hinj hu₁ hu₂ (hC1 (e u₁) (hE u₁ hu₁) (e u₂) (hE u₂ hu₂)))
    | succ ℓ =>
      rcases canWin_succ.mp hC with hC0 | ⟨g, hg, hw⟩
      · subst hC0; exact absurd (hE u₁ hu₁) (Finset.notMem_empty _)
      by_cases hE' : (E \ T g).Nonempty
      · obtain ⟨u, hu⟩ := hE'
        obtain ⟨huE, huT⟩ := Finset.mem_sdiff.mp hu
        rcases hw (e u) (hE u huE) with hgu | hrest
        · exact absurd hgu.symm (hT g hg u u huT huT).left
        obtain ⟨G', hG'D, hG'c, hG'⟩ := ih _ (E \ T g) (hinj.mono (by simp))
          (fun v hv ↦ by
            obtain ⟨hvE, hvT⟩ := Finset.mem_sdiff.mp hv
            exact Finset.mem_filter.mpr ⟨hE v hvE, (hT g hg v u hvT huT).right⟩) hrest
        refine ⟨insert g G', Finset.insert_subset hg hG'D, ?_, ?_⟩
        · have := Finset.card_insert_le g G'
          omega
        · refine le_trans (Finset.card_le_card ?_) hG'
          intro v hv
          simp only [Finset.mem_sdiff, Finset.biUnion_insert, Finset.mem_union, not_or] at hv ⊢
          obtain ⟨hvE, hvTg, hvG'⟩ := hv
          exact ⟨⟨hvE, hvTg⟩, hvG'⟩
      · rw [Finset.not_nonempty_iff_eq_empty, Finset.sdiff_eq_empty_iff_subset] at hE'
        refine ⟨{g}, Finset.singleton_subset_iff.mpr hg, by simp, ?_⟩
        rw [Finset.singleton_biUnion, Finset.sdiff_eq_empty_iff_subset.mpr hE']
        simp

end Strategy

end Papers.arxiv_2203_16713
