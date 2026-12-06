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
import Mathlib.Data.Fintype.Card

/-!
# Theorem 2: words of length 5 and dominating sets

The proof of Theorem 2 of Lokshtanov–Subercaseaux, *Wordle is NP-hard* (`wordle.tex:265–303`).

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
def IsNbEnum (nb : V → Fin 4 → V) : Prop :=
  ∀ v, Function.Injective (nb v) ∧ ∀ u, G.Adj v u ↔ ∃ j, nb v j = u

/-- The word `w_v`: the vertex `v` followed by its neighbours. -/
def wordV (nb : V → Fin 4 → V) (v : V) : Fin 5 → V := Fin.cons v (nb v)

/-- The word `w'_v`: the vertex `v` repeated five times. -/
def wordC (v : V) : Fin 5 → V := fun _ ↦ v

/-- The dictionary `D_G`. -/
def dictG [Fintype V] [DecidableEq V] (nb : V → Fin 4 → V) : Finset (Fin 5 → V) :=
  univ.image (wordV nb) ∪ univ.image wordC

/-- `S` is a dominating set of `G`. -/
def IsDominating (S : Finset V) : Prop := ∀ u, u ∈ S ∨ ∃ v ∈ S, G.Adj v u

variable {G}

theorem isNbEnum_iff {nb : V → Fin 4 → V} :
    IsNbEnum G nb ↔ ∀ v, Function.Injective (nb v) ∧ ∀ u, G.Adj v u ↔ ∃ j, nb v j = u :=
  Iff.rfl

theorem isDominating_iff {S : Finset V} : IsDominating G S ↔ ∀ u, u ∈ S ∨ ∃ v ∈ S, G.Adj v u :=
  Iff.rfl

/-- Every `4`-regular graph admits a neighbour enumeration. -/
theorem exists_isNbEnum [Fintype V] [DecidableRel G.Adj] (h : G.IsRegularOfDegree 4) :
    ∃ nb, IsNbEnum G nb := by
  classical
  have hcard : ∀ v, #(G.neighborFinset v) = 4 := fun v ↦ by
    rw [G.card_neighborFinset_eq_degree, h v]
  refine ⟨fun v j ↦ ((G.neighborFinset v).equivFinOfCardEq (hcard v)).symm j, fun v ↦
    ⟨fun j j' hj ↦ ?_, fun u ↦ ⟨fun hu ↦ ?_, ?_⟩⟩⟩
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
  ((hnb v).2 _).mpr ⟨j, rfl⟩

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
    · obtain ⟨j, rfl⟩ := ((hnb v).2 u).mp hu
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
      rw [(hnb v).1 h]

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
    ∃ S : Finset V, IsDominating G S ∧ #S ≤ ℓ := by
  rw [isWordleYes_iff] at h
  cases ℓ with
  | zero =>
    rw [canWin_zero] at h
    refine ⟨∅, fun u ↦ ?_, by simp⟩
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
    refine ⟨G'.image (fun g ↦ g 0) ∪ (univ \ G'.biUnion T), fun u ↦ ?_, ?_⟩
    · by_cases hu : u ∈ G'.biUnion T
      · obtain ⟨g, hg, hug⟩ := mem_biUnion.mp hu
        simp only [T, mem_filter, mem_univ, true_and] at hug
        have hg0 : g 0 ∈ G'.image (fun g ↦ g 0) ∪ (univ \ G'.biUnion T) :=
          mem_union_left _ (mem_image_of_mem _ hg)
        rcases mem_dictG.mp (hG'D hg) with ⟨x, rfl⟩ | ⟨x, rfl⟩
        · rw [wordV_zero] at hg0
          rcases (exists_wordV_eq_iff hnb).mp hug with rfl | hadj
          · exact Or.inl hg0
          · exact Or.inr ⟨x, hg0, hadj⟩
        · obtain ⟨i, hi⟩ := hug
          rw [wordC_apply] at hi
          subst hi
          rw [wordC_apply] at hg0
          exact Or.inl hg0
      · exact Or.inl (mem_union_right _ (mem_sdiff.mpr ⟨mem_univ _, hu⟩))
    · refine (card_union_le _ _).trans ?_
      have := card_image_le (s := G') (f := fun g ↦ g 0)
      omega

/-- **Theorem 2, upper bound: `W(D_G) ≤ γ(G) + 4`.** If `S` is a dominating set of the
`4`-regular graph `G`, then guessing the words `w_v` (`v ∈ S`) leaves at most four candidates
for every secret not yet guessed, so the guesser wins within `|S| + 4` guesses. -/
theorem thm_2_upper [Fintype V] [DecidableEq V] (hnb : IsNbEnum G nb) {S : Finset V}
    (hS : IsDominating G S) : IsWordleYes (dictG nb) (#S + 4) := by
  rw [isWordleYes_iff]
  set N : V → Finset V := fun u ↦ univ.image (nb u)
  have hN : ∀ u, #(N u) = 4 := by
    intro u
    simp only [N]
    rw [card_image_of_injective _ (hnb u).1]
    simp
  have hmemN : ∀ u y, G.Adj u y → y ∈ N u := by
    intro u y h
    obtain ⟨j, rfl⟩ := ((hnb u).2 y).mp h
    exact mem_image_of_mem _ (mem_univ j)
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
  -- the consistent candidates lie in a set of at most four words
  have hbound : ∀ (y : Fin 5 → V) (A : Finset V), #A ≤ 3 →
      (∀ x ∈ dictG nb, (∀ g ∈ gs, mark g x = mark g w) → x ∈ insert y (A.image (wordV nb))) →
      ∃ K : Finset (Fin 5 → V), #K ≤ 4 ∧
        ∀ x ∈ dictG nb, (∀ g ∈ gs, mark g x = mark g w) → x ∈ K := by
    intro y A hA hK
    refine ⟨insert y (A.image (wordV nb)), (card_insert_le _ _).trans ?_, hK⟩
    have := card_image_le (s := A) (f := wordV nb)
    omega
  have hcardErase : ∀ u v, G.Adj v u → #((N u).erase v) ≤ 3 := by
    intro u v hvu
    rw [card_erase_of_mem (hmemN u v hvu.symm), hN]
  -- the guess `g ∈ gs` gives `g = x` (all green) only for the secret itself
  have hself : ∀ v ∈ S, ∀ x, (∀ g ∈ gs, mark g x = mark g w) →
      x = wordV nb v → wordV nb v = w := by
    intro v hv x hx hxv
    have := hx _ (hmem v hv)
    rw [hxv] at this
    exact mark_eq_mark_self_iff.mp this.symm
  rcases mem_dictG.mp hw with ⟨u, rfl⟩ | ⟨u, rfl⟩
  · -- the secret is `w_u`
    by_cases hu : u ∈ S
    · exact Or.inl (hmem u hu)
    right
    obtain ⟨v, hvS, hvu⟩ := (hS u).resolve_left hu
    obtain ⟨j, hj⟩ := ((hnb v).2 u).mp hvu
    have hyellow : mark (wordV nb v) (wordV nb u) j.succ = .yellow := by
      refine mark_eq_yellow_of_first (wordV_injective hnb v) ?_ ?_ ?_
      · rw [wordV_zero, wordV_zero]; exact hvu.ne'
      · rw [wordV_succ, wordV_zero, hj]
      · rw [wordV_succ, wordV_succ, hj]; exact (adj_nb hnb u j).ne'
    refine hbound (wordV nb u) ((N u).erase v) (hcardErase u v hvu) fun x hxD hx ↦ ?_
    have hmx := hx _ (hmem v hvS)
    have hyx : mark (wordV nb v) x j.succ = .yellow := by rw [hmx]; exact hyellow
    obtain ⟨⟨i, hi⟩, hne⟩ := exists_eq_of_mark_eq_yellow hyx
    rw [wordV_succ, hj] at hi hne
    rcases mem_dictG.mp hxD with ⟨y, rfl⟩ | ⟨y, rfl⟩
    · rcases (exists_wordV_eq_iff hnb).mp ⟨i, hi⟩ with rfl | hyu
      · exact mem_insert_self _ _
      · refine mem_insert_of_mem (mem_image.mpr ⟨y, mem_erase.mpr ⟨?_, ?_⟩, rfl⟩)
        · rintro rfl
          exact hu (wordV_inj (hself y hvS _ hx rfl) ▸ hvS)
        · exact hmemN u y hyu.symm
    · rw [wordC_apply] at hi hne
      exact absurd hi hne.symm
  · -- the secret is `w'_u`
    right
    by_cases hu : u ∈ S
    · refine hbound (wordC u) ∅ (by simp) fun x hxD hx ↦ ?_
      have hmx := hx _ (hmem u hu)
      have h0 := (eq_iff_of_mark_eq hmx 0).mpr (by rw [wordV_zero, wordC_apply])
      rw [wordV_zero] at h0
      rcases mem_dictG.mp hxD with ⟨y, rfl⟩ | ⟨y, rfl⟩
      · rw [wordV_zero] at h0
        subst h0
        exact absurd (hself u hu _ hx rfl) (wordV_ne_wordC hnb _ _)
      · rw [wordC_apply] at h0
        rw [← h0]
        exact mem_insert_self _ _
    · obtain ⟨v, hvS, hvu⟩ := (hS u).resolve_left hu
      obtain ⟨j, hj⟩ := ((hnb v).2 u).mp hvu
      refine hbound (wordC u) ((N u).erase v) (hcardErase u v hvu) fun x hxD hx ↦ ?_
      have hmx := hx _ (hmem v hvS)
      have hgr := (eq_iff_of_mark_eq hmx j.succ).mpr (by rw [wordV_succ, wordC_apply, hj])
      rw [wordV_succ, hj] at hgr
      rcases mem_dictG.mp hxD with ⟨y, rfl⟩ | ⟨y, rfl⟩
      · rw [wordV_succ] at hgr
        refine mem_insert_of_mem (mem_image.mpr ⟨y, mem_erase.mpr ⟨?_, ?_⟩, rfl⟩)
        · rintro rfl
          exact wordV_ne_wordC hnb _ _ (hself y hvS _ hx rfl)
        · exact hmemN u y (by rw [hgr]; exact (adj_nb hnb y j).symm)
      · rw [wordC_apply] at hgr
        rw [← hgr]
        exact mem_insert_self _ _

end Papers.arxiv_2203_16713
