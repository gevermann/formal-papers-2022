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
public import Mathlib.Data.Fintype.Prod
import Mathlib.Data.Fintype.Card

/-!
# Theorem 1: the reduction from `Almost Set Cover`

Lemma 1 and the proof of Theorem 1 of Lokshtanov–Subercaseaux, *Wordle is NP-hard*
(`wordle.tex:165–263`).

An instance of `Almost Set Cover` is a family `F` of subsets of a universe, with union
`U = ⋃ F` (`cover F`), and an integer `c`; it is positive if at most `c` sets of `F` cover all of
`U` except at most one element. For `F` a family of subsets of `Fin n`, the paper builds the
dictionary `D_F` over the alphabet `{⊥, 1, s_1, …, s_n}` consisting of

- the *element-words* `w_u` (`elemWord u`): `1` at position `u`, `s_u` elsewhere, for `u ∈ U`;
- the *set-words* `w_S` (`setWord S`): `1` at the positions in `S`, `⊥` elsewhere, for `S ∈ F`.

The paper claims that `(F, c) ∈ Almost Set Cover` iff `(D_F, c + 1) ∈ Wordle`.

* The backward direction holds (`thm_1_backward`).
* The forward direction is **false**. A counterexample with `n = 2`, `F = {{0, 1}, {0}}` and
  `c = 1` is `thm_1_counterexample`. After the guess `w_{0,1} = 11`, the secrets `w_{{0}} = 1⊥`
  and `w_{u_0} = 1 s_0` receive the same marking.
* Adding one marker position fixes the reduction: set-words start with a new letter `⋆`, and
  element-words start with `s_u` (`dictF'`). The resulting equivalence is `thm_1_repaired`.

## Main declarations

- `lemma_1`: `Set Cover` reduces to `Almost Set Cover` by doubling every element.
- `thm_1_backward`, `thm_1_counterexample`, `thm_1_repaired`.
-/

public section

open Finset

namespace Papers.arxiv_2203_16713

/-! ### Set cover problems -/

section SetCover

variable {β : Type*} [DecidableEq β]

/-- The universe `U = ⋃ F` of a family of sets. -/
def cover (F : Finset (Finset β)) : Finset β := F.biUnion id

/-- `(F, c) ∈ Set Cover`: at most `c` sets of `F` cover `⋃ F`. -/
def SetCover (F : Finset (Finset β)) (c : ℕ) : Prop :=
  ∃ F₀ ⊆ F, #F₀ ≤ c ∧ cover F ⊆ cover F₀

/-- `(F, c) ∈ Almost Set Cover`: at most `c` sets of `F` cover all of `⋃ F` except at most one
element. -/
def AlmostSetCover (F : Finset (Finset β)) (c : ℕ) : Prop :=
  ∃ F₀ ⊆ F, #F₀ ≤ c ∧ #(cover F \ cover F₀) ≤ 1

theorem mem_cover {F : Finset (Finset β)} {u : β} : u ∈ cover F ↔ ∃ S ∈ F, u ∈ S := by
  simp [cover]

theorem setCover_iff {F : Finset (Finset β)} {c : ℕ} :
    SetCover F c ↔ ∃ F₀ ⊆ F, #F₀ ≤ c ∧ cover F ⊆ cover F₀ := Iff.rfl

theorem almostSetCover_iff {F : Finset (Finset β)} {c : ℕ} :
    AlmostSetCover F c ↔ ∃ F₀ ⊆ F, #F₀ ≤ c ∧ #(cover F \ cover F₀) ≤ 1 := Iff.rfl

theorem cover_mono {F₀ F : Finset (Finset β)} (h : F₀ ⊆ F) : cover F₀ ⊆ cover F := by
  intro u hu
  obtain ⟨S, hS, huS⟩ := mem_cover.mp hu
  exact mem_cover.mpr ⟨S, h hS, huS⟩

/-- The doubled family: every element `u` is replaced by `u⁺ = (u, true)` and
`u⁻ = (u, false)`. -/
def doubleFamily (F : Finset (Finset β)) : Finset (Finset (β × Bool)) :=
  F.image fun S ↦ S ×ˢ univ

omit [DecidableEq β] in
theorem doubleSet_injective : Function.Injective fun S : Finset β ↦ S ×ˢ (univ : Finset Bool) := by
  intro S S' h
  ext x
  have := congrArg (fun T ↦ (x, true) ∈ T) h
  simpa using this

theorem mem_cover_doubleFamily {F : Finset (Finset β)} {u : β} {b : Bool} :
    (u, b) ∈ cover (doubleFamily F) ↔ u ∈ cover F := by
  simp only [mem_cover, doubleFamily, mem_image, exists_exists_and_eq_and, mem_product,
    mem_univ, and_true]

/-- **Lemma 1.** `(F, c) ∈ Set Cover` iff `(F', c) ∈ Almost Set Cover`, where `F'` replaces every
element `u` by two copies `u⁺, u⁻`. -/
theorem lemma_1 (F : Finset (Finset β)) (c : ℕ) :
    SetCover F c ↔ AlmostSetCover (doubleFamily F) c := by
  constructor
  · rintro ⟨F₀, hF₀, hc, hcov⟩
    refine ⟨doubleFamily F₀, image_subset_image hF₀, card_image_le.trans hc, ?_⟩
    have : cover (doubleFamily F) \ cover (doubleFamily F₀) = ∅ := by
      rw [sdiff_eq_empty_iff_subset]
      rintro ⟨u, b⟩ hu
      exact mem_cover_doubleFamily.mpr (hcov (mem_cover_doubleFamily.mp hu))
    rw [this, card_empty]
    exact Nat.zero_le _
  · rintro ⟨G₀, hG₀, hc, hcov⟩
    set F₀ := F.filter fun S ↦ S ×ˢ (univ : Finset Bool) ∈ G₀
    refine ⟨F₀, filter_subset _ _, ?_, ?_⟩
    · have hsub : F₀.image (fun S ↦ S ×ˢ (univ : Finset Bool)) ⊆ G₀ := by
        intro T hT
        obtain ⟨S, hS, rfl⟩ := mem_image.mp hT
        exact (mem_filter.mp hS).2
      rw [← card_image_of_injective _ doubleSet_injective]
      exact (card_le_card hsub).trans hc
    · intro u hu
      by_contra hu₀
      have hnot : ∀ b : Bool, (u, b) ∈ cover (doubleFamily F) \ cover G₀ := by
        intro b
        refine mem_sdiff.mpr ⟨mem_cover_doubleFamily.mpr hu, fun h ↦ hu₀ ?_⟩
        obtain ⟨T, hT, huT⟩ := mem_cover.mp h
        obtain ⟨S, hS, rfl⟩ := mem_image.mp (hG₀ hT)
        exact mem_cover.mpr ⟨S, mem_filter.mpr ⟨hS, hT⟩, (mem_product.mp huT).1⟩
      have h2 : ({(u, true), (u, false)} : Finset (β × Bool)) ⊆
          cover (doubleFamily F) \ cover G₀ := by
        intro x hx
        rcases mem_insert.mp hx with rfl | hx
        · exact hnot true
        · rw [mem_singleton.mp hx]; exact hnot false
      have := card_le_card h2
      rw [card_pair (by simp)] at this
      omega

end SetCover

/-! ### The dictionary `D_F` -/

/-- The alphabet `{⊥, 1, ⋆, s_0, …, s_{n-1}}`; the letter `⋆` is only used by the repaired
reduction. -/
inductive Sym (n : ℕ)
  | bot
  | one
  | star
  | s (i : Fin n)
  deriving DecidableEq

variable {n : ℕ}

/-- The element-word `w_u`: `1` at position `u` and `s_u` elsewhere. -/
def elemWord (u : Fin n) : Fin n → Sym n := fun j ↦ if j = u then .one else .s u

/-- The set-word `w_S`: `1` at the positions in `S` and `⊥` elsewhere. -/
def setWord (S : Finset (Fin n)) : Fin n → Sym n := fun j ↦ if j ∈ S then .one else .bot

/-- The dictionary `D_F` of the paper. -/
def dictF (F : Finset (Finset (Fin n))) : Finset (Fin n → Sym n) :=
  (cover F).image elemWord ∪ F.image setWord

/-- The repaired element-word: `s_u`, followed by `w_u`. -/
def elemWord' (u : Fin n) : Fin (n + 1) → Sym n := Fin.cons (.s u) (elemWord u)

/-- The repaired set-word: the marker `⋆`, followed by `w_S`. -/
def setWord' (S : Finset (Fin n)) : Fin (n + 1) → Sym n := Fin.cons .star (setWord S)

/-- The repaired dictionary `D'_F`. -/
def dictF' (F : Finset (Finset (Fin n))) : Finset (Fin (n + 1) → Sym n) :=
  (cover F).image elemWord' ∪ F.image setWord'

theorem elemWord_apply (u j : Fin n) : elemWord u j = if j = u then .one else .s u := by
  rw [elemWord]

theorem setWord_apply (S : Finset (Fin n)) (j : Fin n) :
    setWord S j = if j ∈ S then .one else .bot := by
  rw [setWord]

theorem elemWord'_apply (u : Fin n) (j : Fin (n + 1)) :
    elemWord' u j = if j = u.succ then .one else .s u := by
  rw [elemWord']
  refine Fin.cases ?_ (fun i ↦ ?_) j
  · rw [Fin.cons_zero, ite_eq_right (Fin.succ_ne_zero u).symm]
  · simp [elemWord_apply, Fin.succ_inj]

theorem setWord'_apply (S : Finset (Fin n)) (j : Fin (n + 1)) :
    setWord' S j = Fin.cases .star (fun i ↦ if i ∈ S then .one else .bot) j := by
  rw [setWord']
  refine Fin.cases ?_ (fun i ↦ ?_) j
  · simp
  · simp [setWord_apply]

theorem mem_dictF {F : Finset (Finset (Fin n))} {x : Fin n → Sym n} :
    x ∈ dictF F ↔ (∃ u ∈ cover F, elemWord u = x) ∨ ∃ S ∈ F, setWord S = x := by
  simp [dictF]

theorem mem_dictF' {F : Finset (Finset (Fin n))} {x : Fin (n + 1) → Sym n} :
    x ∈ dictF' F ↔ (∃ u ∈ cover F, elemWord' u = x) ∨ ∃ S ∈ F, setWord' S = x := by
  simp [dictF']

/-! ### The backward direction -/

/-- The backward direction, for any dictionary of element-words and set-words placed at the
positions `π u`. -/
theorem almostSetCover_of_canWin {k : ℕ} {F : Finset (Finset (Fin n))} {c : ℕ}
    (π : Fin n → Fin k) (hπ : Function.Injective π) (e : Fin n → Fin k → Sym n)
    (sw : Finset (Fin n) → Fin k → Sym n)
    (he : ∀ u i, e u i = if i = π u then .one else .s u)
    (hs : ∀ S u, sw S (π u) = .one ↔ u ∈ S) (hs' : ∀ S i u, sw S i ≠ .s u)
    (h : CanWin ((cover F).image e ∪ F.image sw) ((cover F).image e ∪ F.image sw) (c + 1)) :
    AlmostSetCover F c := by
  classical
  set D := (cover F).image e ∪ F.image sw
  set T : (Fin k → Sym n) → Finset (Fin n) := fun g ↦ univ.filter fun u ↦ g (π u) = .one
  have heu : ∀ u, e u (π u) = .one := fun u ↦ by rw [he, ite_eq_left rfl]
  have hmemD : ∀ g ∈ D, (∃ u ∈ cover F, e u = g) ∨ ∃ S ∈ F, sw S = g := by
    intro g hg
    simpa [D] using hg
  have hT : ∀ g ∈ D, ∀ u v : Fin n, u ∉ T g → v ∉ T g →
      e u ≠ g ∧ mark g (e u) = mark g (e v) := by
    intro g hg u v hu hv
    -- the letters `s_u` (for `u ∉ T g`) do not occur in `g`
    have hnos : ∀ x, x ∉ T g → ∀ j, g j ≠ .s x := by
      intro x hx j hj
      simp only [T, mem_filter, mem_univ, true_and] at hx
      rcases hmemD g hg with ⟨y, -, rfl⟩ | ⟨S, -, rfl⟩
      · rw [he] at hj
        by_cases hjy : j = π y
        · rw [ite_eq_left hjy] at hj
          exact absurd hj (by simp)
        · rw [ite_eq_right hjy] at hj
          cases hj
          exact hx (heu _)
      · exact hs' S j x hj
    have hsingle : ∀ x, x ∉ T g → (e x (π x) ≠ g (π x) ∧
        ∀ i, i ≠ π x → e x i ≠ g i ∧ ∀ j, g j ≠ e x i) := by
      intro x hx
      have hx' : g (π x) ≠ .one := by simpa [T] using hx
      refine ⟨by rw [heu]; exact Ne.symm hx', fun i hi ↦ ?_⟩
      rw [he, ite_eq_right hi]
      exact ⟨fun h' ↦ hnos x hx i h'.symm, fun j ↦ hnos x hx j⟩
    refine ⟨fun hug ↦ hu (by
      simp only [T, mem_filter, mem_univ, true_and]
      rw [← hug]
      exact heu u), ?_⟩
    obtain ⟨hu1, hu2⟩ := hsingle u hu
    obtain ⟨hv1, hv2⟩ := hsingle v hv
    exact mark_eq_mark_of_single hu1 hu2 hv1 hv2 (by rw [heu, heu])
  have hinj : Set.InjOn e (cover F : Set (Fin n)) := by
    intro u _ v _ huv
    have := congrFun huv (π u)
    rw [heu, he] at this
    by_cases h' : π u = π v
    · exact hπ h'
    · rw [ite_eq_right h'] at this
      exact absurd this (by simp)
  obtain ⟨G, hGD, hGc, hG⟩ := exists_touch_of_canWin e T hT (c + 1) D (cover F) hinj
    (fun u hu ↦ mem_union_left _ (mem_image_of_mem e hu)) h
  have hchoose : ∀ g ∈ D, ∃ S ∈ F, T g ⊆ S := by
    intro g hg
    rcases hmemD g hg with ⟨y, hy, rfl⟩ | ⟨S, hS, rfl⟩
    · obtain ⟨S, hS, hyS⟩ := mem_cover.mp hy
      refine ⟨S, hS, fun u hu ↦ ?_⟩
      simp only [T, mem_filter, mem_univ, true_and] at hu
      rw [he] at hu
      by_cases h' : π u = π y
      · rw [hπ h']; exact hyS
      · rw [ite_eq_right h'] at hu
        exact absurd hu (by simp)
    · refine ⟨S, hS, fun u hu ↦ ?_⟩
      simp only [T, mem_filter, mem_univ, true_and] at hu
      exact (hs S u).mp hu
  choose! f hfF hfT using hchoose
  refine ⟨G.image f, fun S hS ↦ ?_, card_image_le.trans (by omega), ?_⟩
  · obtain ⟨g, hg, rfl⟩ := mem_image.mp hS
    exact hfF g (hGD hg)
  · refine le_trans (card_le_card fun u hu ↦ ?_) hG
    rw [mem_sdiff] at hu ⊢
    refine ⟨hu.1, fun hu' ↦ hu.2 ?_⟩
    obtain ⟨g, hg, hug⟩ := mem_biUnion.mp hu'
    exact mem_cover.mpr ⟨f g, mem_image_of_mem f hg, hfT g (hGD hg) hug⟩

/-- **Theorem 1, backward direction** (as in the paper). If the guesser can win on `D_F` within
`c + 1` guesses, then `(F, c) ∈ Almost Set Cover`. -/
theorem thm_1_backward {F : Finset (Finset (Fin n))} {c : ℕ}
    (h : IsWordleYes (dictF F) (c + 1)) : AlmostSetCover F c :=
  almostSetCover_of_canWin id Function.injective_id elemWord setWord
    (fun u i ↦ by rw [elemWord_apply]; rfl) (fun S u ↦ by rw [setWord_apply]; simp)
    (fun S i u ↦ by rw [setWord_apply]; split_ifs <;> simp) (isWordleYes_iff.mp h)

/-! ### The counterexample to the forward direction -/

/-- The family `F = {{0, 1}, {0}}` on the universe `Fin 2`. -/
def cexFamily : Finset (Finset (Fin 2)) := {univ, {0}}

/-- **Theorem 1, forward direction: counterexample.** `({{0, 1}, {0}}, 1)` is a positive instance
of `Almost Set Cover` (the single set `{0, 1}` covers everything), but the guesser cannot
guarantee a win on `D_F` within `c + 1 = 2` guesses. -/
theorem thm_1_counterexample :
    AlmostSetCover cexFamily 1 ∧ ¬IsWordleYes (dictF cexFamily) (1 + 1) := by
  refine ⟨⟨{univ}, by decide, by decide, by decide⟩, ?_⟩
  rw [isWordleYes_iff]
  decide

/-- With one more guess, the guesser does win on `D_F` for `F = {{0, 1}, {0}}`; so the
hypothesis of `thm_1_backward` is satisfiable, with `c = 2`. -/
theorem thm_1_backward_example : IsWordleYes (dictF cexFamily) (2 + 1) := by
  rw [isWordleYes_iff]
  decide

/-! ### The repaired reduction -/

theorem elemWord'_succ (u : Fin n) : elemWord' u u.succ = .one := by
  rw [elemWord'_apply, ite_eq_left rfl]

theorem elemWord'_zero (u : Fin n) : elemWord' u 0 = .s u := by
  rw [elemWord'_apply, ite_eq_right (Fin.succ_ne_zero u).symm]

theorem setWord'_zero (S : Finset (Fin n)) : setWord' S 0 = .star := by
  rw [setWord'_apply]; rfl

theorem setWord'_succ (S : Finset (Fin n)) (i : Fin n) :
    setWord' S i.succ = if i ∈ S then .one else .bot := by
  rw [setWord'_apply]; rfl

/-- **Theorem 1, backward direction for the repaired dictionary.** -/
theorem thm_1_repaired_backward {F : Finset (Finset (Fin n))} {c : ℕ}
    (h : IsWordleYes (dictF' F) (c + 1)) : AlmostSetCover F c :=
  almostSetCover_of_canWin Fin.succ (Fin.succ_injective n) elemWord' setWord'
    (fun u i ↦ by rw [elemWord'_apply]) (fun S u ↦ by rw [setWord'_succ]; simp)
    (fun S i u ↦ by
      rw [setWord'_apply]
      refine Fin.cases ?_ (fun j ↦ ?_) i
      · simp
      · simp only [Fin.cases_succ]; split_ifs <;> simp) (isWordleYes_iff.mp h)

/-- **Theorem 1, forward direction for the repaired dictionary.** If `c ≥ 1` and
`(F, c) ∈ Almost Set Cover`, then guessing the set-words of an almost-cover, followed by the
unique remaining candidate, wins within `c + 1` guesses. -/
theorem thm_1_repaired_forward {F : Finset (Finset (Fin n))} {c : ℕ} (hc : 1 ≤ c)
    (h : AlmostSetCover F c) : IsWordleYes (dictF' F) (c + 1) := by
  obtain ⟨F₀, hF₀, hF₀c, hF₀cov⟩ := h
  rw [isWordleYes_iff]
  rcases F.eq_empty_or_nonempty with rfl | ⟨S₁, hS₁⟩
  · have : dictF' (∅ : Finset (Finset (Fin n))) = ∅ := by simp [dictF', cover]
    rw [this, canWin_succ]
    exact Or.inl rfl
  -- a nonempty almost-cover
  set F₁ := if F₀.Nonempty then F₀ else {S₁}
  have hF₁F : F₁ ⊆ F := by
    simp only [F₁]; split_ifs
    · exact hF₀
    · exact singleton_subset_iff.mpr hS₁
  have hF₁ne : F₁.Nonempty := by
    simp only [F₁]; split_ifs with h'
    · exact h'
    · exact singleton_nonempty _
  have hF₁c : #F₁ ≤ c := by
    simp only [F₁]; split_ifs
    · exact hF₀c
    · simpa using hc
  have hF₁cov : #(cover F \ cover F₁) ≤ 1 := by
    refine le_trans (card_le_card (sdiff_subset_sdiff subset_rfl ?_)) hF₀cov
    simp only [F₁]; split_ifs with h'
    · exact subset_rfl
    · rw [not_nonempty_iff_eq_empty.mp h']
      intro u hu
      simp [cover] at hu
  obtain ⟨S₀, hS₀⟩ := hF₁ne
  set gs := F₁.toList.map setWord'
  have hgsD : ∀ g ∈ gs, g ∈ dictF' F := by
    intro g hg
    obtain ⟨S, hS, rfl⟩ := List.mem_map.mp hg
    exact mem_dictF'.mpr (Or.inr ⟨S, hF₁F (mem_toList.mp hS), rfl⟩)
  have hmem_gs : ∀ S ∈ F₁, setWord' S ∈ gs := fun S hS ↦
    List.mem_map.mpr ⟨S, mem_toList.mpr hS, rfl⟩
  have hlen : gs.length = #F₁ := by simp [gs]
  have key := canWin_of_list (D := dictF' F) (r := 1) gs (dictF' F) subset_rfl hgsD ?_
  · exact canWin_mono key (by omega)
  intro w hw
  -- it suffices to show that the consistent candidates are `⊆ {w}`
  suffices hK : ∀ x ∈ dictF' F, (∀ g ∈ gs, mark g x = mark g w) → x = w by
    exact Or.inr ⟨{w}, (card_singleton w).le, fun x hx hxw ↦ mem_singleton.mpr (hK x hx hxw)⟩
  intro x hx hxw
  rcases mem_dictF'.mp hw with ⟨u, hu, rfl⟩ | ⟨S', hS', rfl⟩
  · -- the secret is an element-word `w_u`
    have hgS : ∀ S ∈ F₁, ∀ j, (setWord' S j = x j ↔ setWord' S j = elemWord' u j) :=
      fun S hS j ↦ eq_iff_of_mark_eq (hxw _ (hmem_gs S hS)) j
    -- `x` is not a set-word: the marker position is not green
    have hx0 : x 0 ≠ .star := by
      intro h0
      have := (hgS S₀ hS₀ 0).mp (by rw [setWord'_zero, h0])
      rw [setWord'_zero, elemWord'_zero] at this
      exact absurd this (by simp)
    rcases mem_dictF'.mp hx with ⟨v, hv, rfl⟩ | ⟨S'', -, rfl⟩
    · by_cases huv : v = u
      · rw [huv]
      · exfalso
        -- one of `u, v` is covered by `F₁`
        have : u ∈ cover F₁ ∨ v ∈ cover F₁ := by
          by_contra hn
          push Not at hn
          have h2 : ({u, v} : Finset (Fin n)) ⊆ cover F \ cover F₁ := by
            intro y hy
            rcases mem_insert.mp hy with rfl | hy
            · exact mem_sdiff.mpr ⟨hu, hn.1⟩
            · rw [mem_singleton.mp hy]; exact mem_sdiff.mpr ⟨hv, hn.2⟩
          have := card_le_card h2
          rw [card_pair (Ne.symm huv)] at this
          omega
        rcases this with h' | h'
        · obtain ⟨S, hS, huS⟩ := mem_cover.mp h'
          have := (hgS S hS u.succ).mpr (by rw [setWord'_succ, ite_eq_left huS, elemWord'_succ])
          rw [setWord'_succ, ite_eq_left huS, elemWord'_apply,
            ite_eq_right (fun h ↦ huv (Fin.succ_injective _ h).symm)] at this
          exact absurd this (by simp)
        · obtain ⟨S, hS, hvS⟩ := mem_cover.mp h'
          have := (hgS S hS v.succ).mp (by rw [setWord'_succ, ite_eq_left hvS, elemWord'_succ])
          rw [setWord'_succ, ite_eq_left hvS, elemWord'_apply,
            ite_eq_right (fun h ↦ huv (Fin.succ_injective _ h))] at this
          exact absurd this (by simp)
    · exact absurd (setWord'_zero S'') hx0
  · -- the secret is a set-word `w_{S'}`
    by_cases hS'₁ : S' ∈ F₁
    · -- then it is among the guesses: `x` receives the all-green marking from `w_{S'}`
      have := hxw _ (hmem_gs S' hS'₁)
      exact (mark_eq_mark_self_iff.mp this).symm
    have hg := fun j ↦ eq_iff_of_mark_eq (hxw _ (hmem_gs S₀ hS₀)) j
    rcases mem_dictF'.mp hx with ⟨v, -, rfl⟩ | ⟨S'', -, rfl⟩
    · have := (hg 0).mpr (by rw [setWord'_zero, setWord'_zero])
      rw [setWord'_zero, elemWord'_zero] at this
      exact absurd this (by simp)
    · congr 1
      ext i
      have := hg i.succ
      simp only [setWord'_succ] at this
      by_cases h₀ : i ∈ S₀ <;> by_cases h₁ : i ∈ S'' <;> by_cases h₂ : i ∈ S' <;>
        simp_all

/-- **Theorem 1, repaired.** For `c ≥ 1`, `(F, c) ∈ Almost Set Cover` iff
`(D'_F, c + 1) ∈ Wordle`, where `D'_F` adds a marker position to the paper's dictionary. -/
theorem thm_1_repaired {F : Finset (Finset (Fin n))} {c : ℕ} (hc : 1 ≤ c) :
    AlmostSetCover F c ↔ IsWordleYes (dictF' F) (c + 1) :=
  ⟨thm_1_repaired_forward hc, thm_1_repaired_backward⟩

end Papers.arxiv_2203_16713
