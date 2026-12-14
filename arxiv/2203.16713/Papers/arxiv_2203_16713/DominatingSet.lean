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
public import Mathlib.Combinatorics.SimpleGraph.Finite
public import CslibFrontier.Foundations.Combinatorics.SimpleGraph.DominatingSet
import Mathlib.Data.Fintype.Card

/-!
# Theorem 2: words of length 5 and dominating sets

The proof of Theorem 2 of Lokshtanov–Subercaseaux, *Wordle is NP-hard*.

Let `G` be a `4`-regular graph. The alphabet is the vertex set, and the dictionary `D_G`
contains, for every vertex `v`, two words of length `5`:

- `w_v` (`wordV nb v`): the letter `v` followed by the four neighbours of `v`, in an arbitrary
  order `nb v`;
- `w'_v` (`wordC v`): the letter `v` repeated `5` times.

With `W(D)` the least number of guesses that guarantees a win, the paper shows
`γ(G) ∈ [W(D_G) - 4, W(D_G)]`, where `γ(G)` is the domination number. We prove both
inequalities:

- `thm_2_lower`: if the guesser can win within `ℓ` guesses, then `G` has a dominating set of size
  at most `ℓ`, so `γ(G) ≤ W(D_G)`;
- `thm_2_upper`: a dominating set of size `d` yields a win within `d + 4` guesses, so
  `W(D_G) ≤ γ(G) + 4`.

The neighbour order is a parameter `nb` with `IsNbEnum G nb`. Such an order exists for every
`4`-regular graph (`exists_isNbEnum`).
-/

public section

open Finset

namespace Papers.arxiv_2203_16713

variable {V : Type*} (G : SimpleGraph V)

/-- `nb v` lists the four neighbours of `v` without repetition. -/
structure IsNbEnum (nb : V → Fin 4 → V) : Prop where
  /-- The four neighbours of `v` are distinct. -/
  inj : ∀ v, Function.Injective (nb v)
  /-- `u` is adjacent to `v` iff it appears in `nb v`. -/
  adj_iff : ∀ v u, G.Adj v u ↔ ∃ j, nb v j = u

/-- The word `w_v`: the vertex `v` followed by its neighbours. -/
def wordV (nb : V → Fin 4 → V) (v : V) : Fin 5 → V := Fin.cons v (nb v)

/-- The word `w'_v`: the vertex `v` repeated five times. -/
def wordC (v : V) : Fin 5 → V := fun _ ↦ v

/-- The dictionary `D_G`. -/
def dictG [Fintype V] [DecidableEq V] (nb : V → Fin 4 → V) : Finset (Fin 5 → V) :=
  univ.image (wordV nb) ∪ univ.image wordC

variable {G}

theorem isNbEnum_iff {nb : V → Fin 4 → V} :
    IsNbEnum G nb ↔ ∀ v, Function.Injective (nb v) ∧ ∀ u, G.Adj v u ↔ ∃ j, nb v j = u :=
  ⟨fun h v ↦ ⟨h.inj v, h.adj_iff v⟩, fun h ↦ ⟨fun v ↦ (h v).left, fun v ↦ (h v).right⟩⟩

/-- Every `4`-regular graph admits a neighbour enumeration. -/
theorem exists_isNbEnum [Fintype V] [DecidableRel G.Adj] (h : G.IsRegularOfDegree 4) :
    ∃ nb, IsNbEnum G nb := by
  classical
  have hcard : ∀ v, #(G.neighborFinset v) = 4 := fun v ↦ by
    rw [G.card_neighborFinset_eq_degree, h v]
  refine ⟨fun v j ↦ ((G.neighborFinset v).equivFinOfCardEq (hcard v)).symm j,
    ⟨fun v j j' hj ↦ ?_, fun v u ↦ ⟨fun hu ↦ ?_, ?_⟩⟩⟩
  · exact ((G.neighborFinset v).equivFinOfCardEq (hcard v)).symm.injective (Subtype.ext hj)
  · refine ⟨(G.neighborFinset v).equivFinOfCardEq (hcard v)
      ⟨u, (G.mem_neighborFinset v u).mpr hu⟩, ?_⟩
    simp
  · rintro ⟨j, rfl⟩
    exact (G.mem_neighborFinset v _).mp (Subtype.prop _)

variable {nb : V → Fin 4 → V}

theorem wordV_zero (v : V) : wordV nb v 0 = v := by
  rw [wordV]; rfl

theorem wordV_succ (v : V) (j : Fin 4) : wordV nb v j.succ = nb v j := by
  rw [wordV]; rfl

theorem wordC_apply (v : V) (i : Fin 5) : wordC v i = v := by
  rw [wordC]

theorem mem_dictG [Fintype V] [DecidableEq V] {x : Fin 5 → V} :
    x ∈ dictG nb ↔ (∃ v, wordV nb v = x) ∨ ∃ v, wordC v = x := by
  simp [dictG]

theorem adj_nb (hnb : IsNbEnum G nb) (v : V) (j : Fin 4) : G.Adj v (nb v j) :=
  (hnb.adj_iff v _).mpr ⟨j, rfl⟩

/-- The letters of `w_v` are `v` and its neighbours. -/
theorem exists_wordV_eq_iff (hnb : IsNbEnum G nb) {v u : V} :
    (∃ i, wordV nb v i = u) ↔ u = v ∨ G.Adj v u := by
  constructor
  · rintro ⟨i, rfl⟩
    refine Fin.cases ?_ (fun j ↦ ?_) i
    · left; rw [wordV_zero]
    · right; rw [wordV_succ]; exact adj_nb hnb v j
  · rintro (rfl | hu)
    · exact ⟨0, wordV_zero _⟩
    · obtain ⟨j, rfl⟩ := (hnb.adj_iff v u).mp hu
      exact ⟨j.succ, wordV_succ _ _⟩

/-- The letters of `w_v` are distinct. -/
theorem wordV_injective (hnb : IsNbEnum G nb) (v : V) : Function.Injective (wordV nb v) := by
  intro i i' h
  cases i using Fin.cases with
  | zero =>
    cases i' using Fin.cases with
    | zero => rfl
    | succ j' =>
      rw [wordV_zero, wordV_succ] at h
      exact absurd h.symm (adj_nb hnb v j').ne'
  | succ j =>
    cases i' using Fin.cases with
    | zero =>
      rw [wordV_zero, wordV_succ] at h
      exact absurd h (adj_nb hnb v j).ne'
    | succ j' =>
      rw [wordV_succ, wordV_succ] at h
      rw [hnb.inj v h]

theorem wordV_ne_wordC (hnb : IsNbEnum G nb) (v u : V) : wordV nb v ≠ wordC u := by
  intro h
  have h0 := congrFun h 0
  have h1 := congrFun h (Fin.succ 0)
  rw [wordV_zero, wordC_apply] at h0
  rw [wordV_succ, wordC_apply, ← h0] at h1
  exact (adj_nb hnb v 0).ne' h1

theorem wordV_inj {v v' : V} (h : wordV nb v = wordV nb v') : v = v' := by
  have := congrFun h 0
  rwa [wordV_zero, wordV_zero] at this

/-- **Theorem 2, lower bound: `γ(G) ≤ W(D_G)`.** If the guesser can win on `D_G` within `ℓ`
guesses, then `G` has a dominating set of size at most `ℓ`. -/
theorem thm_2_lower [Fintype V] [DecidableEq V] (hnb : IsNbEnum G nb) {ℓ : ℕ}
    (h : IsWordleYes (dictG nb) ℓ) :
    ∃ S : Finset V, G.IsDominatingSet (S : Set V) ∧ #S ≤ ℓ := by
  rw [isWordleYes_iff] at h
  cases ℓ with
  | zero =>
    rw [canWin_zero] at h
    refine ⟨∅, SimpleGraph.isDominatingSet_iff.mpr fun u ↦ ?_, by simp⟩
    have : wordC u ∈ dictG nb := mem_dictG.mpr (Or.inr ⟨u, rfl⟩)
    rw [h] at this
    exact absurd this (notMem_empty _)
  | succ ℓ =>
    set T : (Fin 5 → V) → Finset V := fun g ↦ univ.filter fun u ↦ ∃ i, g i = u
    have hT : ∀ g ∈ dictG nb, ∀ u v : V, u ∉ T g → v ∉ T g →
        wordC u ≠ g ∧ mark g (wordC u) = mark g (wordC v) := by
      intro g _ u v hu hv
      simp only [T, mem_filter, mem_univ, true_and, not_exists] at hu hv
      refine ⟨fun h ↦ hu 0 (by rw [← h, wordC_apply]), ?_⟩
      rw [mark_eq_gray_of_forall_ne (fun i j h ↦ hu j (by rw [← h, wordC_apply])),
        mark_eq_gray_of_forall_ne (fun i j h ↦ hv j (by rw [← h, wordC_apply]))]
    have hinj : Set.InjOn wordC ((univ : Finset V) : Set V) := by
      intro u _ v _ huv
      have := congrFun huv 0
      rwa [wordC_apply, wordC_apply] at this
    obtain ⟨G', hG'D, hG'c, hG'⟩ := exists_touch_of_canWin wordC T hT (ℓ + 1) (dictG nb) univ
      hinj (fun u _ ↦ mem_dictG.mpr (Or.inr ⟨u, rfl⟩)) h
    refine ⟨G'.image (fun g ↦ g 0) ∪ (univ \ G'.biUnion T),
      SimpleGraph.isDominatingSet_iff.mpr fun u ↦ ?_, ?_⟩
    · by_cases hu : u ∈ G'.biUnion T
      · obtain ⟨g, hg, hug⟩ := mem_biUnion.mp hu
        simp only [T, mem_filter, mem_univ, true_and] at hug
        have hg0 : g 0 ∈ G'.image (fun g ↦ g 0) ∪ (univ \ G'.biUnion T) :=
          mem_union_left _ (mem_image_of_mem _ hg)
        rcases mem_dictG.mp (hG'D hg) with ⟨x, rfl⟩ | ⟨x, rfl⟩
        · rw [wordV_zero] at hg0
          rcases (exists_wordV_eq_iff hnb).mp hug with rfl | hadj
          · exact Or.inl (mem_coe.mpr hg0)
          · exact Or.inr ⟨x, mem_coe.mpr hg0, hadj.symm⟩
        · obtain ⟨i, hi⟩ := hug
          rw [wordC_apply] at hi
          subst hi
          rw [wordC_apply] at hg0
          exact Or.inl (mem_coe.mpr hg0)
      · exact Or.inl (mem_coe.mpr (mem_union_right _ (mem_sdiff.mpr ⟨mem_univ _, hu⟩)))
    · refine (card_union_le _ _).trans ?_
      have := card_image_le (s := G') (f := fun g ↦ g 0)
      omega

theorem card_image_nb [DecidableEq V] (hnb : IsNbEnum G nb) (u : V) :
    #(univ.image (nb u)) = 4 := by
  rw [card_image_of_injective _ (hnb.inj u)]
  simp

theorem mem_image_nb_of_adj [DecidableEq V] (hnb : IsNbEnum G nb) {u y : V} (h : G.Adj u y) :
    y ∈ univ.image (nb u) := by
  obtain ⟨j, rfl⟩ := (hnb.adj_iff u y).mp h
  exact mem_image_of_mem _ (mem_univ j)

theorem card_erase_image_nb [DecidableEq V] (hnb : IsNbEnum G nb) {u v : V} (hvu : G.Adj v u) :
    #((univ.image (nb u)).erase v) = 3 := by
  rw [card_erase_of_mem (mem_image_nb_of_adj hnb hvu.symm), card_image_nb hnb u]

/-- Single-guess narrowing for secret `w_u` when guessing a neighbour `w_v` (`v ~ u`). -/
theorem mem_candidates_of_mark_wordV [Fintype V] [DecidableEq V] (hnb : IsNbEnum G nb)
    {u v : V} (hvu : G.Adj v u) {x : Fin 5 → V} (hxD : x ∈ dictG nb)
    (hmx : mark (wordV nb v) x = mark (wordV nb v) (wordV nb u)) :
    x ∈ insert (wordV nb u) (((univ.image (nb u)).erase v).image (wordV nb)) := by
  obtain ⟨j, hj⟩ := (hnb.adj_iff v u).mp hvu
  have hyellow : mark (wordV nb v) (wordV nb u) j.succ = .yellow := by
    refine mark_eq_yellow_of_first (wordV_injective hnb v) ?_ ?_ ?_
    · rw [wordV_zero, wordV_zero]; exact hvu.ne'
    · rw [wordV_succ, wordV_zero, hj]
    · rw [wordV_succ, wordV_succ, hj]; exact (adj_nb hnb u j).ne'
  have hyx : mark (wordV nb v) x j.succ = .yellow := by rw [hmx]; exact hyellow
  obtain ⟨⟨i, hi⟩, hne⟩ := exists_eq_of_mark_eq_yellow hyx
  rw [wordV_succ, hj] at hi hne
  rcases mem_dictG.mp hxD with ⟨y, rfl⟩ | ⟨y, rfl⟩
  · rcases (exists_wordV_eq_iff hnb).mp ⟨i, hi⟩ with rfl | hyu
    · exact mem_insert_self _ _
    · refine mem_insert_of_mem (mem_image.mpr ⟨y, mem_erase.mpr ⟨?_, ?_⟩, rfl⟩)
      · rintro rfl
        exact hvu.ne (wordV_inj (mark_eq_mark_self_iff.mp hmx.symm))
      · exact mem_image_nb_of_adj hnb hyu.symm
  · rw [wordC_apply] at hi hne
    exact absurd hi hne.symm

/-- Single-guess narrowing for secret `w'_u` when guessing `w_u` itself. -/
theorem eq_wordC_of_mark_wordV_self [Fintype V] [DecidableEq V] (hnb : IsNbEnum G nb)
    {u : V} {x : Fin 5 → V} (hxD : x ∈ dictG nb)
    (hmx : mark (wordV nb u) x = mark (wordV nb u) (wordC u)) :
    x = wordC u := by
  have h0 := (eq_iff_of_mark_eq hmx 0).mpr (by rw [wordV_zero, wordC_apply])
  rw [wordV_zero] at h0
  rcases mem_dictG.mp hxD with ⟨y, rfl⟩ | ⟨y, rfl⟩
  · rw [wordV_zero] at h0
    subst h0
    exact absurd (mark_eq_mark_self_iff.mp hmx.symm) (wordV_ne_wordC hnb _ _)
  · rw [wordC_apply] at h0
    rw [h0]

/-- Single-guess narrowing for secret `w'_u` when guessing a neighbour `w_v` (`v ~ u`). -/
theorem mem_candidates_of_mark_wordC [Fintype V] [DecidableEq V] (hnb : IsNbEnum G nb)
    {u v : V} (hvu : G.Adj v u) {x : Fin 5 → V} (hxD : x ∈ dictG nb)
    (hmx : mark (wordV nb v) x = mark (wordV nb v) (wordC u)) :
    x ∈ insert (wordC u) (((univ.image (nb u)).erase v).image (wordV nb)) := by
  obtain ⟨j, hj⟩ := (hnb.adj_iff v u).mp hvu
  have hgr := (eq_iff_of_mark_eq hmx j.succ).mpr (by rw [wordV_succ, wordC_apply, hj])
  rw [wordV_succ, hj] at hgr
  rcases mem_dictG.mp hxD with ⟨y, rfl⟩ | ⟨y, rfl⟩
  · rw [wordV_succ] at hgr
    refine mem_insert_of_mem (mem_image.mpr ⟨y, mem_erase.mpr ⟨?_, ?_⟩, rfl⟩)
    · rintro rfl
      exact wordV_ne_wordC hnb _ _ (mark_eq_mark_self_iff.mp hmx.symm)
    · exact mem_image_nb_of_adj hnb (by rw [hgr]; exact (adj_nb hnb y j).symm)
  · rw [wordC_apply] at hgr
    rw [← hgr]
    exact mem_insert_self _ _

/-- **Theorem 2, upper bound: `W(D_G) ≤ γ(G) + 4`.** If `S` is a dominating set of the
`4`-regular graph `G`, then guessing the words `w_v` (`v ∈ S`) leaves at most four candidates
for every secret not yet guessed, so the guesser wins within `|S| + 4` guesses. -/
theorem thm_2_upper [Fintype V] [DecidableEq V] (hnb : IsNbEnum G nb) {S : Finset V}
    (hS : G.IsDominatingSet (S : Set V)) : IsWordleYes (dictG nb) (#S + 4) := by
  rw [isWordleYes_iff]
  set gs := S.toList.map (wordV nb)
  have hgsD : ∀ g ∈ gs, g ∈ dictG nb := by
    intro g hg
    obtain ⟨v, -, rfl⟩ := List.mem_map.mp hg
    exact mem_dictG.mpr (Or.inl ⟨v, rfl⟩)
  have hmem : ∀ v ∈ S, wordV nb v ∈ gs := fun v hv ↦
    List.mem_map.mpr ⟨v, mem_toList.mpr hv, rfl⟩
  have hlen : gs.length = #S := by simp [gs]
  rw [← hlen]
  refine canWin_of_list gs (dictG nb) subset_rfl hgsD fun w hw ↦ ?_
  have hcard4 : ∀ (y : Fin 5 → V) (u v : V), G.Adj v u →
      #(insert y (((univ.image (nb u)).erase v).image (wordV nb))) ≤ 4 := by
    intro y u v hvu
    have h1 := card_insert_le y (((univ.image (nb u)).erase v).image (wordV nb))
    have h2 := card_image_le (s := (univ.image (nb u)).erase v) (f := wordV nb)
    have h3 := card_erase_image_nb hnb hvu
    omega
  rcases mem_dictG.mp hw with ⟨u, rfl⟩ | ⟨u, rfl⟩
  · by_cases hu : u ∈ S
    · exact Or.inl (hmem u hu)
    · obtain ⟨v, hvS, huv⟩ := (SimpleGraph.isDominatingSet_iff.mp hS u).resolve_left (by simpa)
      exact Or.inr ⟨_, hcard4 _ u v huv.symm, fun x hxD hx ↦
        mem_candidates_of_mark_wordV hnb huv.symm hxD (hx _ (hmem v (mem_coe.mp hvS)))⟩
  · by_cases hu : u ∈ S
    · exact Or.inr ⟨{wordC u}, by simp, fun x hxD hx ↦
        mem_singleton.mpr (eq_wordC_of_mark_wordV_self hnb hxD (hx _ (hmem u hu)))⟩
    · obtain ⟨v, hvS, huv⟩ := (SimpleGraph.isDominatingSet_iff.mp hS u).resolve_left (by simpa)
      exact Or.inr ⟨_, hcard4 _ u v huv.symm, fun x hxD hx ↦
        mem_candidates_of_mark_wordC hnb huv.symm hxD (hx _ (hmem v (mem_coe.mp hvS)))⟩

/-! ### Assembled Theorem 2 sandwich and dictionary size bound -/

/-- Every finite dictionary `D` is winnable within `#D` guesses. -/
theorem isWordleYes_card {α : Type*} [DecidableEq α] {k : ℕ} (D : Finset (Fin k → α)) :
    IsWordleYes D #D :=
  isWordleYes_iff.mpr (canWin_card subset_rfl)

/-- `W(D)`: the minimum number of guesses `ℓ` such that `(D, ℓ) ∈ Wordle`. -/
noncomputable def wordleNum {α : Type*} [DecidableEq α] {k : ℕ}
    (D : Finset (Fin k → α)) : ℕ :=
  @Nat.find (fun ℓ ↦ IsWordleYes D ℓ) (Classical.decPred _) ⟨#D, isWordleYes_card D⟩

/-- `IsWordleYes D (wordleNum D)` holds for every finite dictionary `D`. -/
theorem isWordleYes_wordleNum {α : Type*} [DecidableEq α] {k : ℕ} (D : Finset (Fin k → α)) :
    IsWordleYes D (wordleNum D) :=
  @Nat.find_spec (fun ℓ ↦ IsWordleYes D ℓ) (Classical.decPred _) ⟨#D, isWordleYes_card D⟩

theorem wordleNum_le_of_isWordleYes {α : Type*} [DecidableEq α] {k : ℕ}
    {D : Finset (Fin k → α)} {ℓ : ℕ} (h : IsWordleYes D ℓ) : wordleNum D ≤ ℓ :=
  @Nat.find_min' (fun ℓ ↦ IsWordleYes D ℓ) (Classical.decPred _) ⟨#D, isWordleYes_card D⟩ ℓ h

private lemma exists_dominating_card [Finite V] (G : SimpleGraph V) :
    ∃ k : ℕ, ∃ S : Finset V, G.IsDominatingSet (S : Set V) ∧ #S = k := by
  have := Fintype.ofFinite V
  exact ⟨Fintype.card V, univ, by
    rw [SimpleGraph.isDominatingSet_iff]
    intro v
    exact Or.inl (mem_coe.mpr (mem_univ v)), card_univ⟩

/-- `γ(G)`: the domination number of a finite graph `G`. -/
noncomputable def domNum {V : Type*} [Finite V] (G : SimpleGraph V) : ℕ :=
  @Nat.find _ (Classical.decPred _) (exists_dominating_card G)

/-- Every finite graph admits a dominating set of size `domNum G`. -/
theorem exists_isDominatingSet_domNum [Finite V] (G : SimpleGraph V) :
    ∃ S : Finset V, G.IsDominatingSet (S : Set V) ∧ #S = domNum G :=
  @Nat.find_spec _ (Classical.decPred _) (exists_dominating_card G)

theorem domNum_le_of_isDominatingSet [Finite V] {G : SimpleGraph V}
    {S : Finset V} (hS : G.IsDominatingSet (S : Set V)) : domNum G ≤ #S :=
  @Nat.find_min' _ (Classical.decPred _) (exists_dominating_card G) #S ⟨S, hS, rfl⟩

/-- **Assembled Theorem 2 sandwich inequality:** for any `4`-regular graph `G` with neighbor
enumeration `nb`, `γ(G) ≤ W(D_G) ≤ γ(G) + 4`. -/
theorem thm_2_sandwich [Fintype V] [DecidableEq V] (hnb : IsNbEnum G nb) :
    domNum G ≤ wordleNum (dictG nb) ∧ wordleNum (dictG nb) ≤ domNum G + 4 := by
  refine ⟨?_, ?_⟩
  · obtain ⟨S, hS, hle⟩ := thm_2_lower hnb (isWordleYes_wordleNum (dictG nb))
    exact (domNum_le_of_isDominatingSet hS).trans hle
  · obtain ⟨S, hS, hcard⟩ := exists_isDominatingSet_domNum G
    have hwin := thm_2_upper hnb hS
    rw [hcard] at hwin
    exact wordleNum_le_of_isWordleYes hwin

/-- Dictionary size bound for `dictG nb`: `#(dictG nb) ≤ 2 * |V|`. -/
theorem dictG_card_le [Fintype V] [DecidableEq V] (nb : V → Fin 4 → V) :
    #(dictG nb) ≤ 2 * Fintype.card V := by
  calc
    #(dictG nb) ≤ #(univ.image (wordV nb)) + #(univ.image wordC) := card_union_le _ _
    _ ≤ #univ + #univ := add_le_add card_image_le card_image_le
    _ = 2 * Fintype.card V := by simp [two_mul]

end Papers.arxiv_2203_16713
