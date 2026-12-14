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
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity

/-!
# Theorem 1.4 (`thm:KK`)

Section 2.2 of Park–Pham, *A Proof of the Kahn–Kalai Conjecture* (`main.tex:342–345, 440–491`).

By sampling pairwise disjoint subsets `W₁, …, W_γ` sequentially (modeled here via `seqList`),
their union `W = ⋃_{i=1}^γ W_i` is uniformly distributed over `m`-subsets of `X` (`m = ∑ w_i`),
while each round's expected cover cost is bounded by Lemma 2.1 (`lemma_2_1`). Applying
Proposition 2.3 (`prop_2_3_cost`) and Markov's inequality yields Theorem 1.4 (`thm:KK`):
for a universal constant `L`, a uniformly random `⌊(L p log ℓ) |X|⌋`-subset of `X` belongs to
`⟨H⟩` with probability `1 - o_{ℓ → ∞}(1)`.
-/

public section

open Finset

namespace Papers.arxiv_2203_17207

section SeqList

variable {X : Type*} [DecidableEq X]

/-- The union of a list of finite sets. -/
def listUnion (L : List (Finset X)) : Finset X :=
  L.foldr (· ∪ ·) ∅

theorem listUnion_nil : listUnion ([] : List (Finset X)) = ∅ := by simp [listUnion]

theorem listUnion_cons (W : Finset X) (L : List (Finset X)) :
    listUnion (W :: L) = W ∪ listUnion L := by simp [listUnion]

/-- All lists `(W_0, …, W_{γ-1})` of pairwise disjoint subsets of `U` with `#W_i = ws[i]`. -/
def seqList (U : Finset X) : List ℕ → Finset (List (Finset X))
  | [] => {[]}
  | w :: ws => (powersetCard w U).biUnion fun W ↦ (seqList (U \ W) ws).image (W :: ·)

theorem mem_seqList_nil {U : Finset X} {L : List (Finset X)} :
    L ∈ seqList U [] ↔ L = [] := by
  simp [seqList]

theorem mem_seqList_cons {U : Finset X} {w : ℕ} {ws : List ℕ} {L : List (Finset X)} :
    L ∈ seqList U (w :: ws) ↔
      ∃ W ∈ powersetCard w U, ∃ L' ∈ seqList (U \ W) ws, L = W :: L' := by
  simp only [seqList, mem_biUnion, mem_image]
  constructor
  · rintro ⟨W, hW, L', hL', rfl⟩
    exact ⟨W, hW, L', hL', rfl⟩
  · rintro ⟨W, hW, L', hL', rfl⟩
    exact ⟨W, hW, L', hL', rfl⟩

theorem length_of_mem_seqList :
    ∀ {ws : List ℕ} {U : Finset X} {L : List (Finset X)},
      L ∈ seqList U ws → L.length = ws.length
  | [], _, L, hL => by rw [mem_seqList_nil.mp hL]; rfl
  | _ :: _, U, L, hL => by
    rcases mem_seqList_cons.mp hL with ⟨_, _, L', hL', rfl⟩
    simp [length_of_mem_seqList hL']

theorem listUnion_subset_of_mem_seqList :
    ∀ {ws : List ℕ} {U : Finset X} {L : List (Finset X)},
      L ∈ seqList U ws → listUnion L ⊆ U
  | [], U, L, hL => by
    rw [mem_seqList_nil.mp hL, listUnion_nil]
    exact empty_subset U
  | _ :: _, U, L, hL => by
    rcases mem_seqList_cons.mp hL with ⟨W, hW, L', hL', rfl⟩
    rw [listUnion_cons]
    exact union_subset (mem_powersetCard.mp hW).1
      ((listUnion_subset_of_mem_seqList hL').trans sdiff_subset)

theorem card_listUnion_of_mem_seqList :
    ∀ {ws : List ℕ} {U : Finset X} {L : List (Finset X)},
      L ∈ seqList U ws → #(listUnion L) = ws.sum
  | [], U, L, hL => by
    rw [mem_seqList_nil.mp hL, listUnion_nil, card_empty, List.sum_nil]
  | w :: ws, U, L, hL => by
    rcases mem_seqList_cons.mp hL with ⟨W, hW, L', hL', rfl⟩
    have hdisj : Disjoint W (listUnion L') :=
      disjoint_sdiff_self_right.mono_right (listUnion_subset_of_mem_seqList hL')
    rw [listUnion_cons, card_union_of_disjoint hdisj, (mem_powersetCard.mp hW).2,
      card_listUnion_of_mem_seqList hL', List.sum_cons]

/-- The number of `L ∈ seqList U ws` having a fixed union `S ⊆ U` of size `ws.sum`. -/
def fiberCard : List ℕ → ℕ
  | [] => 1
  | w :: ws => (w + ws.sum).choose w * fiberCard ws

theorem fiberCard_pos : ∀ ws : List ℕ, 0 < fiberCard ws
  | [] => Nat.one_pos
  | w :: ws => mul_pos (Nat.choose_pos (Nat.le_add_right w ws.sum)) (fiberCard_pos ws)

theorem card_seqList_filter_listUnion :
    ∀ (ws : List ℕ) (U : Finset X) {S : Finset X},
      S ⊆ U → #S = ws.sum →
      #{L ∈ seqList U ws | listUnion L = S} = fiberCard ws
  | [], U, S, _, hS => by
    have hSe : S = ∅ := card_eq_zero.mp (hS.trans List.sum_nil)
    subst hSe
    have hfilt : {L ∈ seqList U [] | listUnion L = ∅} = {[]} := by
      ext L
      simp only [mem_filter, mem_seqList_nil, mem_singleton]
      exact ⟨fun ⟨h, _⟩ ↦ h, fun h ↦ ⟨h, by rw [h, listUnion_nil]⟩⟩
    rw [hfilt, card_singleton, fiberCard]
  | w :: ws, U, S, hSU, hS => by
    have hfilt :
        {L ∈ seqList U (w :: ws) | listUnion L = S} =
          (powersetCard w S).biUnion fun W ↦
            ({L' ∈ seqList (U \ W) ws | listUnion L' = S \ W}).image (W :: ·) := by
      ext L
      simp only [mem_filter, mem_seqList_cons, mem_biUnion, mem_image, mem_powersetCard]
      constructor
      · rintro ⟨⟨W, ⟨hWU, hWc⟩, L', hL', rfl⟩, hU_eq⟩
        have hdisj : Disjoint W (listUnion L') :=
          disjoint_sdiff_self_right.mono_right (listUnion_subset_of_mem_seqList hL')
        have hWS : W ⊆ S := by
          rw [← hU_eq, listUnion_cons]
          exact subset_union_left
        refine ⟨W, ⟨hWS, hWc⟩, L', ⟨hL', ?_⟩, rfl⟩
        rw [← hU_eq, listUnion_cons, union_sdiff_left, hdisj.sdiff_eq_right]
      · rintro ⟨W, ⟨hWS, hWc⟩, L', ⟨hL', hL'U⟩, rfl⟩
        refine ⟨⟨W, ⟨hWS.trans hSU, hWc⟩, L', hL', rfl⟩, ?_⟩
        rw [listUnion_cons, hL'U, union_comm W (S \ W), sdiff_union_self_eq_union,
          union_eq_left.mpr hWS]
    rw [hfilt, card_biUnion]
    · have hsum :
          ∑ W ∈ powersetCard w S,
              #(({L' ∈ seqList (U \ W) ws | listUnion L' = S \ W}).image (W :: ·)) =
            ∑ _W ∈ powersetCard w S, fiberCard ws := by
        refine sum_congr rfl fun W hW ↦ ?_
        rw [card_image_of_injective _ (fun _ _ h ↦ (List.cons.inj h).2)]
        have hWS : W ⊆ S := (mem_powersetCard.mp hW).1
        have hWc : #W = w := (mem_powersetCard.mp hW).2
        refine card_seqList_filter_listUnion ws (U \ W) (sdiff_subset_sdiff hSU (Subset.refl W)) ?_
        rw [card_sdiff_of_subset hWS, hS, hWc, List.sum_cons, Nat.add_sub_cancel_left]
      rw [hsum, sum_const, card_powersetCard, hS, List.sum_cons, smul_eq_mul, fiberCard]
    · intro W₁ _ W₂ _ hne
      dsimp only [Function.onFun]
      rw [disjoint_left]
      rintro L hL₁ hL₂
      rcases mem_image.mp hL₁ with ⟨_, _, rfl⟩
      rcases mem_image.mp hL₂ with ⟨_, _, h⟩
      exact hne (List.cons.inj h).1.symm

theorem card_seqList_filter_eq (U : Finset X) (ws : List ℕ) (P : Finset X → Prop)
    [DecidablePred P] :
    #{L ∈ seqList U ws | P (listUnion L)} =
      fiberCard ws * #{S ∈ powersetCard ws.sum U | P S} := by
  have hpart :
      {L ∈ seqList U ws | P (listUnion L)} =
        ({S ∈ powersetCard ws.sum U | P S}).biUnion fun S ↦
          {L ∈ seqList U ws | listUnion L = S} := by
    ext L
    simp only [mem_filter, mem_biUnion, mem_powersetCard]
    constructor
    · rintro ⟨hL, hP⟩
      exact ⟨listUnion L,
        ⟨⟨listUnion_subset_of_mem_seqList hL, card_listUnion_of_mem_seqList hL⟩, hP⟩,
        hL, rfl⟩
    · rintro ⟨S, ⟨⟨_, _⟩, hPS⟩, hL, hLS⟩
      exact ⟨hL, hLS ▸ hPS⟩
  rw [hpart, card_biUnion]
  · have hsum :
        ∑ S ∈ {S ∈ powersetCard ws.sum U | P S}, #{L ∈ seqList U ws | listUnion L = S} =
          ∑ _S ∈ {S ∈ powersetCard ws.sum U | P S}, fiberCard ws := by
      refine sum_congr rfl fun S hS ↦ ?_
      have hS' := (mem_filter.mp hS).1
      exact card_seqList_filter_listUnion ws U (mem_powersetCard.mp hS').1
        (mem_powersetCard.mp hS').2
    rw [hsum, sum_const, smul_eq_mul, mul_comm]
  · intro S₁ _ S₂ _ hne
    dsimp only [Function.onFun]
    rw [disjoint_left]
    rintro L hL₁ hL₂
    exact hne ((mem_filter.mp hL₁).2.symm.trans (mem_filter.mp hL₂).2)

theorem card_seqList (U : Finset X) (ws : List ℕ) :
    #(seqList U ws) = fiberCard ws * (#U).choose ws.sum := by
  have h := card_seqList_filter_eq U ws (fun _ ↦ True)
  simpa [card_powersetCard] using h

theorem card_seqList_pos {U : Finset X} {ws : List ℕ} (hsum : ws.sum ≤ #U) :
    0 < #(seqList U ws) := by
  rw [card_seqList]
  exact mul_pos (fiberCard_pos ws) (Nat.choose_pos hsum)

end SeqList

section SubtypeTransfer

variable {X : Type*} [Fintype X] [DecidableEq X]

private def toSubtype (U : Finset X) (S : Finset X) : Finset {x : X // x ∈ U} :=
  S.subtype (· ∈ U)

private def ofSubtype (U : Finset X) (S : Finset {x : X // x ∈ U}) : Finset X :=
  S.map ⟨Subtype.val, Subtype.val_injective⟩

omit [Fintype X] [DecidableEq X] in
private lemma ofSubtype_subset (U : Finset X) (S : Finset {x : X // x ∈ U}) :
    ofSubtype U S ⊆ U := by
  intro x hx
  rcases mem_map.mp hx with ⟨⟨y, hy⟩, _, rfl⟩
  exact hy

omit [Fintype X] in
private lemma ofSubtype_toSubtype {U S : Finset X} (hSU : S ⊆ U) :
    ofSubtype U (toSubtype U S) = S := by
  ext x
  simp only [ofSubtype, toSubtype, mem_map, mem_subtype, Function.Embedding.coeFn_mk,
    Subtype.exists, exists_and_right, exists_eq_right]
  exact ⟨fun ⟨_, hx⟩ ↦ hx, fun hx ↦ ⟨hSU hx, hx⟩⟩

omit [Fintype X] in
private lemma toSubtype_ofSubtype (U : Finset X) (S : Finset {x : X // x ∈ U}) :
    toSubtype U (ofSubtype U S) = S := by
  ext ⟨x, hx⟩
  simp only [toSubtype, ofSubtype, mem_subtype, mem_map, Function.Embedding.coeFn_mk,
    Subtype.exists, exists_and_right, exists_eq_right]
  exact ⟨fun ⟨_, h⟩ ↦ h, fun h ↦ ⟨hx, h⟩⟩

omit [Fintype X] [DecidableEq X] in
private lemma card_ofSubtype (U : Finset X) (S : Finset {x : X // x ∈ U}) :
    #(ofSubtype U S) = #S :=
  card_map _

omit [Fintype X] in
/-- Lemma 2.1 restricted to a subset `U ⊆ X` when all edges of `H` lie in `U`. -/
theorem lemma_2_1_on_subset {U : Finset X} {H : Finset (Finset X)}
    {frag : Finset X → Finset X → Finset X} (hrule : IsFragmentRule H frag)
    (hHU : ∀ S ∈ H, S ⊆ U) {ℓ L p : ℝ} (hℓ : 1 ≤ ℓ) (hH : IsBounded ℓ H) (hL : 2 ^ 30 ≤ L)
    (hp : 0 ≤ p) {w : ℕ} (hw : L * p * (#U : ℝ) ≤ w) (hwU : w ≤ #U) :
    ∑ W ∈ powersetCard w U, cost p (fragCover H frag ℓ W) <
      ((#U).choose w : ℝ) * L ^ (-(0.8 : ℝ) * ℓ) := by
  let HU : Finset (Finset {x : X // x ∈ U}) := H.image (toSubtype U)
  let fragU : Finset {x : X // x ∈ U} → Finset {x : X // x ∈ U} → Finset {x : X // x ∈ U} :=
    fun S' W' ↦ toSubtype U (frag (ofSubtype U S') (ofSubtype U W'))
  have hruleU : IsFragmentRule HU fragU := by
    rw [isFragmentRule_iff]
    intro S' hS' W'
    rcases mem_image.mp hS' with ⟨S, hS, rfl⟩
    have hSU := hHU S hS
    have hmin := isFragmentRule_iff.mp hrule S hS (ofSubtype U W')
    have hT_sub : frag S (ofSubtype U W') ⊆ U := hmin.subset.trans hSU
    rw [isMinFragment_iff]
    refine ⟨?_, ?_⟩
    · rcases isFragment_iff.mp (isMinFragment_iff.mp hmin).1 with ⟨S₀, hS₀, hS₀_sub, hT_eq⟩
      rw [isFragment_iff]
      refine ⟨toSubtype U S₀, mem_image_of_mem _ hS₀, ?_, ?_⟩
      · intro ⟨x, hx⟩ hx'
        rw [mem_union]
        have hx0 : x ∈ S₀ := (mem_subtype.mp hx')
        rcases mem_union.mp (hS₀_sub hx0) with hxW | hxS
        · left
          rcases mem_map.mp hxW with ⟨⟨y, hy⟩, hyW, hyx⟩
          cases hyx
          exact hyW
        · right; exact mem_subtype.mpr hxS
      · dsimp only [fragU]
        rw [ofSubtype_toSubtype hSU, hT_eq]
        ext ⟨x, hx⟩
        simp only [toSubtype, mem_subtype, mem_sdiff, ofSubtype, mem_map,
          Function.Embedding.coeFn_mk, Subtype.exists, exists_and_right, exists_eq_right]
        exact ⟨fun ⟨hxS₀, hnx⟩ ↦ ⟨hxS₀, fun h ↦ hnx ⟨hx, h⟩⟩,
          fun ⟨hxS₀, hnx⟩ ↦ ⟨hxS₀, fun ⟨_, h⟩ ↦ hnx h⟩⟩
    · rintro T' hT'
      rcases isFragment_iff.mp hT' with ⟨S₀', hS₀', hS₀'_sub, rfl⟩
      rcases mem_image.mp hS₀' with ⟨S₀, hS₀, rfl⟩
      have hS₀U := hHU S₀ hS₀
      have hsub' : S₀ ⊆ ofSubtype U W' ∪ S := by
        intro x hx
        have hx' : (⟨x, hS₀U hx⟩ : {x : X // x ∈ U}) ∈ toSubtype U S₀ := mem_subtype.mpr hx
        rw [mem_union]
        rcases mem_union.mp (hS₀'_sub hx') with hW | hS'
        · left; exact mem_map.mpr ⟨_, hW, rfl⟩
        · right; exact (mem_subtype.mp hS')
      have hcard := (isMinFragment_iff.mp hmin).2 (S₀ \ ofSubtype U W')
        (isFragment_iff.mpr ⟨S₀, hS₀, hsub', rfl⟩)
      have hT_card : #(fragU (toSubtype U S) W') = #(frag S (ofSubtype U W')) := by
        simp only [fragU, ofSubtype_toSubtype hSU]
        rw [← card_ofSubtype U (toSubtype U (frag S (ofSubtype U W'))),
          ofSubtype_toSubtype hT_sub]
      have hsdiff_card : #(toSubtype U S₀ \ W') = #(S₀ \ ofSubtype U W') := by
        have heq : toSubtype U S₀ \ W' = toSubtype U (S₀ \ ofSubtype U W') := by
          ext ⟨x, hx⟩
          simp only [toSubtype, mem_sdiff, mem_subtype, ofSubtype, mem_map,
            Function.Embedding.coeFn_mk, Subtype.exists, exists_and_right, exists_eq_right]
          constructor
          · rintro ⟨h1, h2⟩
            exact ⟨h1, fun ⟨_, h⟩ ↦ h2 h⟩
          · rintro ⟨h1, h2⟩
            exact ⟨h1, fun h ↦ h2 ⟨hx, h⟩⟩
        rw [heq, ← card_ofSubtype U (toSubtype U (S₀ \ ofSubtype U W')),
          ofSubtype_toSubtype (sdiff_subset.trans hS₀U)]
      rw [hT_card, hsdiff_card]
      exact hcard
  have hHU_bd : IsBounded ℓ HU := by
    rw [isBounded_iff]
    intro S' hS'
    rcases mem_image.mp hS' with ⟨S, hS, rfl⟩
    have hcard : #(toSubtype U S) = #S := by
      rw [← card_ofSubtype U (toSubtype U S), ofSubtype_toSubtype (hHU S hS)]
    rw [hcard]
    exact isBounded_iff.mp hH S hS
  have hcardU : Fintype.card {x : X // x ∈ U} = #U := Fintype.card_coe U
  have h21 := lemma_2_1 hruleU hℓ hHU_bd hL hp (hcardU ▸ hw) (hcardU ▸ hwU)
  rw [hcardU] at h21
  have hpow : powersetCard w U = (powersetCard w (univ : Finset {x : X // x ∈ U})).image
      (ofSubtype U) := by
    ext W
    simp only [mem_powersetCard, mem_image]
    constructor
    · rintro ⟨hWU, hWc⟩
      refine ⟨toSubtype U W, ⟨subset_univ _, ?_⟩, ofSubtype_toSubtype hWU⟩
      rw [← card_ofSubtype U (toSubtype U W), ofSubtype_toSubtype hWU]
      exact hWc
    · rintro ⟨W', ⟨_, hW'c⟩, rfl⟩
      exact ⟨ofSubtype_subset U W', (card_ofSubtype U W').trans hW'c⟩
  rw [hpow, sum_image]
  · refine lt_of_le_of_lt (le_of_eq (sum_congr rfl fun W' _ ↦ ?_)) h21
    have hcov_eq :
        fragCover HU fragU ℓ W' = (fragCover H frag ℓ (ofSubtype U W')).image (toSubtype U) := by
      ext T'
      simp only [mem_fragCover, mem_image]
      constructor
      · rintro ⟨S', hS', hlen, rfl⟩
        rcases mem_image.mp hS' with ⟨S, hS, rfl⟩
        have hSU := hHU S hS
        have hT_sub : frag S (ofSubtype U W') ⊆ U :=
          (isFragmentRule_iff.mp hrule S hS (ofSubtype U W')).subset.trans hSU
        have hT_card : #(fragU (toSubtype U S) W') = #(frag S (ofSubtype U W')) := by
          simp only [fragU, ofSubtype_toSubtype hSU]
          rw [← card_ofSubtype U (toSubtype U (frag S (ofSubtype U W'))),
            ofSubtype_toSubtype hT_sub]
        refine ⟨frag S (ofSubtype U W'), ⟨S, hS, hT_card ▸ hlen, rfl⟩, ?_⟩
        simp [fragU, ofSubtype_toSubtype hSU]
      · rintro ⟨T, ⟨S, hS, hlen, rfl⟩, rfl⟩
        have hSU := hHU S hS
        have hT_sub : frag S (ofSubtype U W') ⊆ U :=
          (isFragmentRule_iff.mp hrule S hS (ofSubtype U W')).subset.trans hSU
        have hT_card : #(fragU (toSubtype U S) W') = #(frag S (ofSubtype U W')) := by
          simp only [fragU, ofSubtype_toSubtype hSU]
          rw [← card_ofSubtype U (toSubtype U (frag S (ofSubtype U W'))),
            ofSubtype_toSubtype hT_sub]
        exact ⟨toSubtype U S, mem_image_of_mem _ hS, hT_card.symm ▸ hlen,
          by simp [fragU, ofSubtype_toSubtype hSU]⟩
    rw [hcov_eq, cost_def, cost_def, sum_image]
    · refine sum_congr rfl fun T hT ↦ ?_
      rcases mem_fragCover.mp hT with ⟨S, hS, _, rfl⟩
      have hT_sub : frag S (ofSubtype U W') ⊆ U :=
        (isFragmentRule_iff.mp hrule S hS (ofSubtype U W')).subset.trans (hHU S hS)
      rw [← card_ofSubtype U (toSubtype U (frag S (ofSubtype U W'))), ofSubtype_toSubtype hT_sub]
    · intro T₁ hT₁ T₂ hT₂ heq
      rcases mem_fragCover.mp hT₁ with ⟨S₁, hS₁, _, rfl⟩
      rcases mem_fragCover.mp hT₂ with ⟨S₂, hS₂, _, rfl⟩
      have h1 := ofSubtype_toSubtype
        ((isFragmentRule_iff.mp hrule S₁ hS₁ (ofSubtype U W')).subset.trans (hHU S₁ hS₁))
      have h2 := ofSubtype_toSubtype
        ((isFragmentRule_iff.mp hrule S₂ hS₂ (ofSubtype U W')).subset.trans (hHU S₂ hS₂))
      rw [← h1, ← h2, heq]
  · intro W₁ _ W₂ _ heq
    rw [← toSubtype_ofSubtype U W₁, ← toSubtype_ofSubtype U W₂, heq]

end SubtypeTransfer

section SequentialExpectation

variable {X : Type*} [Fintype X] [DecidableEq X]

omit [Fintype X] in
private lemma hseq_cons_shift (rule : Finset (Finset X) → Finset X → Finset X → Finset X)
    (H : Finset (Finset X)) (ℓ : ℝ) (W₀ : Finset X) (W : ℕ → Finset X) :
    ∀ i : ℕ,
      hseq rule H ℓ (fun j ↦ match j with | 0 => W₀ | j + 1 => W j) (i + 1) =
        hseq rule (nextHyp H (rule H) ℓ W₀) (0.9 * ℓ) W i
  | 0 => by simp [hseq_succ, hseq_zero]
  | i + 1 => by
    rw [hseq_succ, hseq_cons_shift rule H ℓ W₀ W i, hseq_succ]
    congr 1
    ring

omit [Fintype X] in
private lemma useq_cons_shift (rule : Finset (Finset X) → Finset X → Finset X → Finset X)
    (H : Finset (Finset X)) (ℓ : ℝ) (W₀ : Finset X) (W : ℕ → Finset X) (i : ℕ) :
    useq rule H ℓ (fun j ↦ match j with | 0 => W₀ | j + 1 => W j) (i + 1) =
      useq rule (nextHyp H (rule H) ℓ W₀) (0.9 * ℓ) W i := by
  simp only [useq_def, hseq_cons_shift]
  congr 1
  ring

omit [Fintype X] [DecidableEq X] in
private lemma list_getD_cons (W₀ : Finset X) (L' : List (Finset X)) :
    (fun j ↦ (W₀ :: L').getD j ∅) =
      fun j ↦ match j with | 0 => W₀ | j + 1 => L'.getD j ∅ := by
  ext j
  cases j <;> rfl

omit [Fintype X] in
/-- Expected cost bound for `useq` at round `i` over `seqList U ws`. -/
theorem sum_seqList_cost_useq_lt :
    ∀ (i : ℕ) (U : Finset X) (ws : List ℕ)
      (rule : Finset (Finset X) → Finset X → Finset X → Finset X),
      (∀ K, IsFragmentRule K (rule K)) →
      ∀ (H : Finset (Finset X)), (∀ S ∈ H, S ⊆ U) →
      ∀ (ℓ L_i p : ℝ) (hi : i < ws.length),
      1 ≤ 0.9 ^ i * ℓ →
      IsBounded ℓ H →
      2 ^ 30 ≤ L_i →
      0 ≤ p →
      L_i * p * (#U : ℝ) ≤ ws[i] →
      ws.sum ≤ #U →
      ∑ L ∈ seqList U ws, cost p (useq rule H ℓ (fun j ↦ L.getD j ∅) i) <
        (#(seqList U ws) : ℝ) * L_i ^ (-(0.8 : ℝ) * (0.9 ^ i * ℓ))
  | 0, U, [], _, _, _, _, _, _, _, hi, _, _, _, _, _, _ => by simp at hi
  | 0, U, w :: ws, rule, hrule, H, hHU, ℓ, L_0, p, _, hℓ, hH, hL, hp, hw, hsum => by
    have hwU : w ≤ #U := (Nat.le_add_right w ws.sum).trans hsum
    have hdisj_bi :
        ∀ W₁ ∈ powersetCard w U, ∀ W₂ ∈ powersetCard w U, W₁ ≠ W₂ →
          Disjoint ((seqList (U \ W₁) ws).image (W₁ :: ·))
            ((seqList (U \ W₂) ws).image (W₂ :: ·)) := by
      intro W₁ _ W₂ _ hne
      rw [disjoint_left]
      rintro L h₁ h₂
      rcases mem_image.mp h₁ with ⟨_, _, rfl⟩
      rcases mem_image.mp h₂ with ⟨_, _, h⟩
      exact hne (List.cons.inj h).1.symm
    have hseq_eq : seqList U (w :: ws) =
        (powersetCard w U).biUnion fun W ↦ (seqList (U \ W) ws).image (W :: ·) := rfl
    rw [hseq_eq, sum_biUnion hdisj_bi]
    have hterm :
        ∀ W ∈ powersetCard w U,
          ∑ L ∈ (seqList (U \ W) ws).image (W :: ·),
              cost p (useq rule H ℓ (fun j ↦ L.getD j ∅) 0) =
            ((fiberCard ws * (#U - w).choose ws.sum : ℕ) : ℝ) *
              cost p (fragCover H (rule H) ℓ W) := by
      intro W hW
      rw [sum_image (fun _ _ _ _ h ↦ (List.cons.inj h).2)]
      have hcard_sdiff : #(U \ W) = #U - w := by
        rw [card_sdiff_of_subset (mem_powersetCard.mp hW).1, (mem_powersetCard.mp hW).2]
      have hconst :
          ∑ L' ∈ seqList (U \ W) ws,
              cost p (useq rule H ℓ (fun j ↦ (W :: L').getD j ∅) 0) =
            ∑ _L' ∈ seqList (U \ W) ws, cost p (fragCover H (rule H) ℓ W) := by
        refine sum_congr rfl fun L' _ ↦ ?_
        simp [useq_def, hseq_zero]
      rw [hconst, sum_const, nsmul_eq_mul, card_seqList, hcard_sdiff]
    rw [sum_congr rfl hterm, ← mul_sum]
    have hsum_le : ws.sum + w ≤ #U := by rw [List.sum_cons] at hsum; omega
    have hcsuf_pos : (0 : ℝ) < ((fiberCard ws * (#U - w).choose ws.sum : ℕ) : ℝ) := by
      exact_mod_cast mul_pos (fiberCard_pos ws)
        (Nat.choose_pos (Nat.le_sub_of_add_le hsum_le))
    have hℓ0 : 1 ≤ ℓ := by simpa using hℓ
    have h21 := lemma_2_1_on_subset (hrule H) hHU hℓ0 hH hL hp (by simpa using hw) hwU
    have hmul := mul_lt_mul_of_pos_left h21 hcsuf_pos
    have hcard_total :
        ((#(seqList U (w :: ws)) : ℝ)) =
          ((fiberCard ws * (#U - w).choose ws.sum : ℕ) : ℝ) * ((#U).choose w : ℝ) := by
      have hbi :
          #(seqList U (w :: ws)) =
            ∑ W ∈ powersetCard w U, #((seqList (U \ W) ws).image (W :: ·)) :=
        card_biUnion hdisj_bi
      have hbi2 :
          ∑ W ∈ powersetCard w U, #((seqList (U \ W) ws).image (W :: ·)) =
            ∑ _W ∈ powersetCard w U, fiberCard ws * (#U - w).choose ws.sum := by
        refine sum_congr rfl fun W hW ↦ ?_
        rw [card_image_of_injective _ (fun _ _ h ↦ (List.cons.inj h).2), card_seqList,
          card_sdiff_of_subset (mem_powersetCard.mp hW).1, (mem_powersetCard.mp hW).2]
      rw [hbi, hbi2, sum_const, card_powersetCard, smul_eq_mul, mul_comm]
      push_cast
      rfl
    rw [← hseq_eq, hcard_total, mul_assoc]
    simp only [pow_zero, one_mul]
    exact hmul
  | i + 1, U, [], _, _, _, _, _, _, _, hi, _, _, _, _, _, _ => by simp at hi
  | i + 1, U, w :: ws, rule, hrule, H, hHU, ℓ, L_i, p, hi, hℓ, hH, hL, hp, hw, hsum => by
    have hi' : i < ws.length := Nat.succ_lt_succ_iff.mp hi
    have hwU : w ≤ #U := (Nat.le_add_right w ws.sum).trans hsum
    have hpow_ne : (powersetCard w U).Nonempty := powersetCard_nonempty.mpr hwU
    have hdisj_bi :
        ∀ W₁ ∈ powersetCard w U, ∀ W₂ ∈ powersetCard w U, W₁ ≠ W₂ →
          Disjoint ((seqList (U \ W₁) ws).image (W₁ :: ·))
            ((seqList (U \ W₂) ws).image (W₂ :: ·)) := by
      intro W₁ _ W₂ _ hne
      rw [disjoint_left]
      rintro L h₁ h₂
      rcases mem_image.mp h₁ with ⟨_, _, rfl⟩
      rcases mem_image.mp h₂ with ⟨_, _, h⟩
      exact hne (List.cons.inj h).1.symm
    have hseq_eq : seqList U (w :: ws) =
        (powersetCard w U).biUnion fun W ↦ (seqList (U \ W) ws).image (W :: ·) := rfl
    rw [hseq_eq, sum_biUnion hdisj_bi]
    have hstep :
        ∀ W ∈ powersetCard w U,
          ∑ L ∈ (seqList (U \ W) ws).image (W :: ·),
              cost p (useq rule H ℓ (fun j ↦ L.getD j ∅) (i + 1)) <
            (#(seqList (U \ W) ws) : ℝ) * L_i ^ (-(0.8 : ℝ) * (0.9 ^ (i + 1) * ℓ)) := by
      intro W hW
      rw [sum_image (fun _ _ _ _ h ↦ (List.cons.inj h).2)]
      have hnext_sub : ∀ T ∈ nextHyp H (rule H) ℓ W, T ⊆ U \ W := by
        intro T hT
        rcases mem_nextHyp.mp hT with ⟨S, hS, _, rfl⟩
        have hmin := isFragmentRule_iff.mp (hrule H) S hS W
        exact subset_sdiff.mpr ⟨hmin.subset.trans (hHU S hS), hmin.disjoint.symm⟩
      have hnext_bd : IsBounded (0.9 * ℓ) (nextHyp H (rule H) ℓ W) := by
        rw [isBounded_iff]
        intro T hT
        exact (card_lt_of_mem_nextHyp hT).le
      have hℓ' : 1 ≤ 0.9 ^ i * (0.9 * ℓ) := by
        have : 0.9 ^ i * (0.9 * ℓ) = 0.9 ^ (i + 1) * ℓ := by ring
        rw [this]
        exact hℓ
      have hw' : L_i * p * (#(U \ W) : ℝ) ≤ ws[i] := by
        have hle : (#(U \ W) : ℝ) ≤ (#U : ℝ) := by exact_mod_cast card_le_card sdiff_subset
        have hLp : 0 ≤ L_i * p := mul_nonneg (by linarith) hp
        exact (mul_le_mul_of_nonneg_left hle hLp).trans (by simpa using hw)
      have hsum' : ws.sum ≤ #(U \ W) := by
        rw [card_sdiff_of_subset (mem_powersetCard.mp hW).1, (mem_powersetCard.mp hW).2]
        rw [List.sum_cons] at hsum
        omega
      have ih := sum_seqList_cost_useq_lt i (U \ W) ws rule hrule
        (nextHyp H (rule H) ℓ W) hnext_sub (0.9 * ℓ) L_i p hi' hℓ' hnext_bd hL hp hw' hsum'
      have hpow_eq : (0.9 : ℝ) ^ i * (0.9 * ℓ) = 0.9 ^ (i + 1) * ℓ := by ring
      rw [hpow_eq] at ih
      refine lt_of_eq_of_lt (sum_congr rfl fun L' _ ↦ ?_) ih
      rw [list_getD_cons, useq_cons_shift]
    calc
      ∑ W ∈ powersetCard w U,
          ∑ L ∈ (seqList (U \ W) ws).image (W :: ·),
            cost p (useq rule H ℓ (fun j ↦ L.getD j ∅) (i + 1))
        < ∑ W ∈ powersetCard w U,
            (#(seqList (U \ W) ws) : ℝ) * L_i ^ (-(0.8 : ℝ) * (0.9 ^ (i + 1) * ℓ)) :=
          sum_lt_sum_of_nonempty hpow_ne hstep
      _ = (#(seqList U (w :: ws)) : ℝ) * L_i ^ (-(0.8 : ℝ) * (0.9 ^ (i + 1) * ℓ)) := by
          rw [← sum_mul]
          congr 1
          have hbi :
              #(seqList U (w :: ws)) =
                ∑ W ∈ powersetCard w U, #((seqList (U \ W) ws).image (W :: ·)) :=
            card_biUnion hdisj_bi
          rw [hbi]
          push_cast
          refine sum_congr rfl fun W _ ↦ ?_
          rw [card_image_of_injective _ (fun _ _ h ↦ (List.cons.inj h).2)]

end SequentialExpectation

section Monotonicity

variable {X : Type*} [Fintype X] [DecidableEq X]

/-- For an up-set `up H`, the fraction of `k`-subsets in `up H` is nondecreasing in `k`. -/
theorem prob_powersetCard_up_step (H : Finset (Finset X)) {k : ℕ}
    (hk : k < Fintype.card X) :
    (#{W ∈ powersetCard k (univ : Finset X) | W ∈ up H} : ℝ) / ((Fintype.card X).choose k : ℝ) ≤
      (#{W ∈ powersetCard (k + 1) (univ : Finset X) | W ∈ up H} : ℝ) /
        ((Fintype.card X).choose (k + 1) : ℝ) := by
  let n := Fintype.card X
  let Aset := {W ∈ powersetCard k (univ : Finset X) | W ∈ up H}
  let Bset := {W ∈ powersetCard (k + 1) (univ : Finset X) | W ∈ up H}
  let pairs := (Aset ×ˢ Bset).filter fun p ↦ p.1 ⊆ p.2
  have h1 : (n - k) * #Aset ≤ #pairs := by
    have hmap : pairs = Aset.biUnion fun A ↦
        ((univ \ A).image fun x ↦ (A, insert x A)) := by
      ext ⟨A, B⟩
      simp only [pairs, mem_filter, mem_product, mem_biUnion, mem_image, mem_sdiff, mem_univ,
        true_and, Prod.mk.injEq]
      constructor
      · rintro ⟨⟨hA, hB⟩, hAB⟩
        have hAc := (mem_powersetCard.mp (mem_filter.mp hA).1).2
        have hBc := (mem_powersetCard.mp (mem_filter.mp hB).1).2
        have hne : (B \ A).Nonempty := by
          rw [← card_pos, card_sdiff_of_subset hAB, hBc, hAc]
          omega
        rcases hne with ⟨x, hx⟩
        have hxB := (mem_sdiff.mp hx).1
        have hxA := (mem_sdiff.mp hx).2
        refine ⟨A, hA, x, hxA, rfl, ?_⟩
        apply eq_of_subset_of_card_le (insert_subset hxB hAB)
        rw [card_insert_of_notMem hxA, hAc, hBc]
      · rintro ⟨A, hA, x, hxA, rfl, rfl⟩
        have hAc := (mem_powersetCard.mp (mem_filter.mp hA).1).2
        have hAup := (mem_filter.mp hA).2
        refine ⟨⟨hA, mem_filter.mpr ⟨mem_powersetCard.mpr ⟨subset_univ _, ?_⟩, ?_⟩⟩,
          subset_insert x A⟩
        · rw [card_insert_of_notMem hxA, hAc]
        · rcases mem_up.mp hAup with ⟨S, hS, hSA⟩
          exact mem_up.mpr ⟨S, hS, hSA.trans (subset_insert x A)⟩
    rw [hmap, card_biUnion]
    · have hsum :
          ∑ A ∈ Aset, #((univ \ A).image fun x ↦ (A, insert x A)) =
            ∑ _A ∈ Aset, (n - k) := by
        refine sum_congr rfl fun A hA ↦ ?_
        rw [card_image_of_injOn]
        · rw [card_sdiff_of_subset (subset_univ A), card_univ,
            (mem_powersetCard.mp (mem_filter.mp hA).1).2]
        · intro x hx y hy hxy
          have h1' : insert x A = insert y A := (Prod.mk.inj hxy).2
          have hx' : x ∈ insert y A := h1' ▸ mem_insert_self x A
          rcases mem_insert.mp hx' with rfl | hxA
          · rfl
          · exact absurd hxA (mem_sdiff.mp hx).2
      rw [hsum, sum_const, smul_eq_mul, mul_comm]
    · intro A₁ _ A₂ _ hne
      dsimp only [Function.onFun]
      rw [disjoint_left]
      rintro ⟨B₁, B₂⟩ h₁ h₂
      rcases mem_image.mp h₁ with ⟨_, _, h1'⟩
      rcases mem_image.mp h₂ with ⟨_, _, h2'⟩
      exact hne ((Prod.mk.inj h1').1.trans (Prod.mk.inj h2').1.symm)
  have h2 : #pairs ≤ (k + 1) * #Bset := by
    have hsub : pairs ⊆ Bset.biUnion fun B ↦ B.image fun x ↦ (B.erase x, B) := by
      intro ⟨A, B⟩ hAB
      rcases mem_filter.mp hAB with ⟨hmem, hsubAB⟩
      rcases mem_product.mp hmem with ⟨hA, hB⟩
      have hAc := (mem_powersetCard.mp (mem_filter.mp hA).1).2
      have hBc := (mem_powersetCard.mp (mem_filter.mp hB).1).2
      have hne : (B \ A).Nonempty := by
        rw [← card_pos, card_sdiff_of_subset hsubAB, hBc, hAc]
        omega
      rcases hne with ⟨x, hx⟩
      have hxB := (mem_sdiff.mp hx).1
      have hxA := (mem_sdiff.mp hx).2
      refine mem_biUnion.mpr ⟨B, hB, mem_image.mpr ⟨x, hxB, Prod.ext ?_ rfl⟩⟩
      symm
      apply eq_of_subset_of_card_le (subset_erase.mpr ⟨hsubAB, hxA⟩)
      rw [card_erase_of_mem hxB, hBc, hAc]
      omega
    calc
      #pairs ≤ #(Bset.biUnion fun B ↦ B.image fun x ↦ (B.erase x, B)) := card_le_card hsub
      _ ≤ ∑ B ∈ Bset, #(B.image fun x ↦ (B.erase x, B)) := card_biUnion_le
      _ ≤ ∑ _B ∈ Bset, (k + 1) := by
          refine sum_le_sum fun B hB ↦ ?_
          exact card_image_le.trans (by rw [(mem_powersetCard.mp (mem_filter.mp hB).1).2])
      _ = (k + 1) * #Bset := by rw [sum_const, smul_eq_mul, mul_comm]
  have hle_nat : (n - k) * #Aset ≤ (k + 1) * #Bset := h1.trans h2
  have hle_real : ((n - k : ℕ) : ℝ) * (#Aset : ℝ) ≤ ((k + 1 : ℕ) : ℝ) * (#Bset : ℝ) := by
    exact_mod_cast hle_nat
  have hchoose_eq : ((n.choose (k + 1) : ℕ) : ℝ) * ((k + 1 : ℕ) : ℝ) =
      ((n.choose k : ℕ) : ℝ) * ((n - k : ℕ) : ℝ) := by
    exact_mod_cast Nat.choose_succ_right_eq n k
  have hnk_pos : (0 : ℝ) < ((n - k : ℕ) : ℝ) := by
    exact_mod_cast Nat.sub_pos_of_lt hk
  have hk1_pos : (0 : ℝ) < ((k + 1 : ℕ) : ℝ) := by positivity
  have hck_pos : (0 : ℝ) < ((n.choose k : ℕ) : ℝ) := by
    exact_mod_cast Nat.choose_pos hk.le
  have hck1_pos : (0 : ℝ) < ((n.choose (k + 1) : ℕ) : ℝ) := by
    exact_mod_cast Nat.choose_pos hk
  rw [div_le_div_iff₀ hck_pos hck1_pos]
  nlinarith [mul_le_mul_of_nonneg_right hle_real (le_of_lt hck_pos), hchoose_eq]

theorem prob_powersetCard_up_mono (H : Finset (Finset X)) {m₁ m₂ : ℕ}
    (h12 : m₁ ≤ m₂) (hm₂ : m₂ ≤ Fintype.card X) :
    (#{W ∈ powersetCard m₁ (univ : Finset X) | W ∈ up H} : ℝ) /
        ((Fintype.card X).choose m₁ : ℝ) ≤
      (#{W ∈ powersetCard m₂ (univ : Finset X) | W ∈ up H} : ℝ) /
        ((Fintype.card X).choose m₂ : ℝ) := by
  induction m₂ with
  | zero =>
    obtain rfl : m₁ = 0 := Nat.le_zero.mp h12
    exact le_rfl
  | succ m₂ ih =>
    rcases eq_or_lt_of_le h12 with rfl | hlt
    · exact le_rfl
    · exact (ih (Nat.lt_succ_iff.mp hlt) (Nat.le_of_succ_le hm₂)).trans
        (prob_powersetCard_up_step H (Nat.lt_of_succ_le hm₂))

end Monotonicity

section Asymptotics

private lemma log_ten_ninths_ge : (1 / 10 : ℝ) ≤ Real.log (10 / 9) := by
  have h := Real.one_sub_inv_le_log_of_pos (by norm_num : (0 : ℝ) < 10 / 9)
  linarith

private lemma exp_one_le_four : Real.exp 1 ≤ 4 := by
  have h1 : (1 / 3 : ℝ) ≤ Real.log (3 / 2) := by
    have h := Real.one_sub_inv_le_log_of_pos (by norm_num : (0 : ℝ) < 3 / 2)
    linarith
  have h2 : (1 : ℝ) ≤ Real.log 4 := by
    calc (1 : ℝ) = 3 * (1 / 3) := by norm_num
      _ ≤ 3 * Real.log (3 / 2) := by linarith
      _ = Real.log ((3 / 2 : ℝ) ^ (3 : ℕ)) := by rw [Real.log_pow]; norm_num
      _ ≤ Real.log 4 := Real.log_le_log (by norm_num) (by norm_num)
  calc Real.exp 1 ≤ Real.exp (Real.log 4) := Real.exp_le_exp.mpr h2
    _ = 4 := Real.exp_log (by norm_num)

private lemma exp_eighteen_lt_two_pow_thirty : Real.exp 18 < (2 : ℝ) ^ 30 := by
  have h109 : (1 / 10 : ℝ) ≤ Real.log (10 / 9) := log_ten_ninths_ge
  have hlog2 : (0.6 : ℝ) < Real.log 2 := by
    calc (0.6 : ℝ) = 6 * (1 / 10) := by norm_num
      _ ≤ 6 * Real.log (10 / 9) := by linarith
      _ = Real.log ((10 / 9 : ℝ) ^ (6 : ℕ)) := by rw [Real.log_pow]; norm_num
      _ < Real.log 2 := Real.log_lt_log (by positivity) (by norm_num)
  have h18 : (18 : ℝ) < 30 * Real.log 2 := by linarith
  have hpow : (2 : ℝ) ^ 30 = Real.exp (30 * Real.log 2) := by
    rw [← Real.rpow_natCast, Real.rpow_def_of_pos (by norm_num), mul_comm]
    norm_num
  rw [hpow]
  exact Real.exp_lt_exp.mpr h18

private lemma ten_ninths_pow_ge_linear (j : ℕ) : (1 : ℝ) + (j : ℝ) / 10 ≤ (10 / 9 : ℝ) ^ j := by
  have h := one_add_mul_le_pow (by norm_num : (-2 : ℝ) ≤ 1 / 9) j
  have heq : (1 : ℝ) + 1 / 9 = 10 / 9 := by norm_num
  rw [heq] at h
  linarith

private lemma ten_ninths_pow_ge_quad {k : ℕ} (hk : 2 ≤ k) :
    (k : ℝ) ^ 2 / 324 ≤ (10 / 9 : ℝ) ^ k := by
  have hadd : (10 / 9 : ℝ) ^ k = (1 / 9 + 1 : ℝ) ^ k := by norm_num
  rw [hadd, add_pow]
  have h2 : 2 ∈ range (k + 1) := mem_range.mpr (by omega)
  have hle : (1 / 9 : ℝ) ^ 2 * (1 : ℝ) ^ (k - 2) * (k.choose 2 : ℝ) ≤
      ∑ m ∈ range (k + 1), (1 / 9 : ℝ) ^ m * (1 : ℝ) ^ (k - m) * (k.choose m : ℝ) := by
    refine single_le_sum (f := fun m ↦ (1 / 9 : ℝ) ^ m * (1 : ℝ) ^ (k - m) * (k.choose m : ℝ))
      (fun m _ ↦ by positivity) h2
  have hchoose : (k : ℝ) ^ 2 / 4 ≤ (k.choose 2 : ℝ) := by
    have hnat : k * (k - 1) = 2 * k.choose 2 := by
      rw [Nat.choose_two_right, mul_comm 2]
      exact (Nat.div_mul_cancel (Nat.even_mul_pred_self k).two_dvd).symm
    have hk1 : (k : ℝ) ≤ 2 * ((k - 1 : ℕ) : ℝ) := by
      have : k ≤ 2 * (k - 1) := by omega
      exact_mod_cast this
    have hmul : (k : ℝ) ^ 2 ≤ 4 * (k.choose 2 : ℝ) := by
      have hreal : (k : ℝ) * ((k - 1 : ℕ) : ℝ) = 2 * (k.choose 2 : ℝ) := by exact_mod_cast hnat
      nlinarith
    linarith
  simp only [one_pow, mul_one] at hle ⊢
  have h181 : (1 / 9 : ℝ) ^ 2 = 1 / 81 := by norm_num
  rw [h181] at hle
  linarith

private lemma log_le_five_rpow_fifth {x : ℝ} (hx : 1 ≤ x) :
    Real.log x ≤ 5 * x ^ (0.2 : ℝ) := by
  have hx0 : 0 < x := by linarith
  have h1 : Real.log (x ^ (0.2 : ℝ)) ≤ x ^ (0.2 : ℝ) :=
    (Real.log_le_sub_one_of_pos (Real.rpow_pos_of_pos hx0 0.2)).trans (by linarith)
  rw [Real.log_rpow hx0] at h1
  linarith

private lemma geom_sum_half_le_two (n : ℕ) :
    ∑ j ∈ range n, (1 / 2 : ℝ) ^ j ≤ 2 := by
  have h : ∀ k : ℕ, ∑ j ∈ range k, (1 / 2 : ℝ) ^ j ≤ 2 - 2 * (1 / 2 : ℝ) ^ k := by
    intro k
    induction k with
    | zero => norm_num
    | succ k ih =>
      rw [sum_range_succ]
      have hpow : (1 / 2 : ℝ) ^ (k + 1) = (1 / 2 : ℝ) ^ k * (1 / 2) := pow_succ _ k
      linarith
  have hnonneg : (0 : ℝ) ≤ (1 / 2 : ℝ) ^ n := by positivity
  exact (h n).trans (by linarith)

theorem not_isPSmall_card_mul_gt_half {X : Type*} [Fintype X] [DecidableEq X]
    {H : Finset (Finset X)} {p : ℝ} (_hne : H.Nonempty) (h0 : ∅ ∉ H) (_hp : 0 ≤ p)
    (hsmall : ¬IsPSmall p H) :
    1 / 2 < (Fintype.card X : ℝ) * p := by
  let G : Finset (Finset X) := (univ : Finset X).image singleton
  have hcov : IsCover G H := by
    rw [isCover_iff]
    intro S hS
    have hSne : S.Nonempty := nonempty_iff_ne_empty.mpr fun hSe ↦ h0 (hSe ▸ hS)
    rcases hSne with ⟨x, hx⟩
    exact ⟨{x}, mem_image_of_mem _ (mem_univ x), singleton_subset_iff.mpr hx⟩
  have hcost_lt := half_lt_cost_of_not_isPSmall hsmall hcov
  have hcost_le : cost p G ≤ (Fintype.card X : ℝ) * p := by
    rw [cost_def, sum_image (fun x _ y _ h ↦ singleton_injective h)]
    simp only [card_singleton, pow_one, sum_const, card_univ, nsmul_eq_mul, le_refl]
  linarith

private lemma list_getD_biUnion_eq {X : Type*} [DecidableEq X] :
    ∀ (L : List (Finset X)),
      (range L.length).biUnion (fun j ↦ L.getD j ∅) = listUnion L
  | [] => by simp [listUnion_nil]
  | W :: L' => by
    have hlen : (W :: L').length = L'.length + 1 := List.length_cons
    rw [hlen, listUnion_cons]
    ext x
    simp only [mem_biUnion, mem_range, mem_union]
    constructor
    · rintro ⟨j, hj, hx⟩
      cases j with
      | zero => left; simpa using hx
      | succ j =>
        right
        rw [← list_getD_biUnion_eq L']
        exact mem_biUnion.mpr ⟨j, mem_range.mpr (Nat.lt_of_succ_lt_succ hj), hx⟩
    · rintro (hx | hx)
      · exact ⟨0, Nat.zero_lt_succ _, by simpa using hx⟩
      · rw [← list_getD_biUnion_eq L'] at hx
        rcases mem_biUnion.mp hx with ⟨j, hj, hxj⟩
        exact ⟨j + 1, Nat.succ_lt_succ (mem_range.mp hj), hxj⟩

end Asymptotics

private lemma prob_good_of_round_cost {X : Type*} [Fintype X] [DecidableEq X]
    {H : Finset (Finset X)} {ℓ p ε : ℝ} {γ : ℕ} {ws : List ℕ} {Lseq : ℕ → ℝ}
    (hHbd : IsBounded ℓ H) (h09γ : (0.9 : ℝ) ^ γ * ℓ < 1) (hp : 0 ≤ p)
    (hsmall : ¬IsPSmall p H) (hws_len : ws.length = γ) (hws_le_n : ws.sum ≤ Fintype.card X)
    (hround : ∀ i ∈ range γ,
      ∑ L ∈ seqList (univ : Finset X) ws,
          cost p (useq (fun K ↦ minFrag K) H ℓ (fun j ↦ L.getD j ∅) i) <
        (#(seqList (univ : Finset X) ws) : ℝ) * (Lseq i) ^ (-(0.8 : ℝ) * (0.9 ^ i * ℓ)))
    (hsum_err : ∑ i ∈ range γ, (Lseq i) ^ (-(0.8 : ℝ) * (0.9 ^ i * ℓ)) ≤ ε / 2) :
    1 - ε ≤ (#{W ∈ powersetCard ws.sum (univ : Finset X) | W ∈ up H} : ℝ) /
      ((Fintype.card X).choose ws.sum : ℝ) := by
  have hseq_pos : (0 : ℝ) < (#(seqList (univ : Finset X) ws) : ℝ) := by
    exact_mod_cast card_seqList_pos (by simpa using hws_le_n)
  have hmarkov :
      (#{L ∈ seqList (univ : Finset X) ws | listUnion L ∉ up H} : ℝ) * (1 / 2) ≤
        ∑ L ∈ seqList (univ : Finset X) ws,
          ∑ i ∈ range γ, cost p (useq (fun K ↦ minFrag K) H ℓ (fun j ↦ L.getD j ∅) i) := by
    have h1 : (#{L ∈ seqList (univ : Finset X) ws | listUnion L ∉ up H} : ℝ) * (1 / 2) ≤
        ∑ L ∈ {L ∈ seqList (univ : Finset X) ws | listUnion L ∉ up H},
          ∑ i ∈ range γ, cost p (useq (fun K ↦ minFrag K) H ℓ (fun j ↦ L.getD j ∅) i) := by
      rw [← nsmul_eq_mul, ← sum_const]
      refine sum_le_sum fun L hL ↦ ?_
      have hLmem := (mem_filter.mp hL).1
      have hLnot := (mem_filter.mp hL).2
      have hlen : L.length = γ := (length_of_mem_seqList hLmem).trans hws_len
      have hnot : (range γ).biUnion (fun j ↦ L.getD j ∅) ∉ up H := by
        rw [← hlen, list_getD_biUnion_eq]
        exact hLnot
      have hcost := prop_2_3_cost (fun K ↦ isFragmentRule_minFrag K) hHbd h09γ hp hsmall
        (W := fun j ↦ L.getD j ∅)
      exact (hcost.resolve_left hnot).le
    refine h1.trans (sum_le_sum_of_subset_of_nonneg (filter_subset _ _) fun L _ _ ↦ ?_)
    exact sum_nonneg fun _ _ ↦ cost_nonneg hp _
  have hsum_round :
      ∑ L ∈ seqList (univ : Finset X) ws,
          ∑ i ∈ range γ, cost p (useq (fun K ↦ minFrag K) H ℓ (fun j ↦ L.getD j ∅) i) ≤
        (#(seqList (univ : Finset X) ws) : ℝ) *
          ∑ i ∈ range γ, (Lseq i) ^ (-(0.8 : ℝ) * (0.9 ^ i * ℓ)) := by
    rw [sum_comm, mul_sum]
    exact sum_le_sum fun i hi ↦ (hround i hi).le
  have hbad_seq :
      (#{L ∈ seqList (univ : Finset X) ws | listUnion L ∉ up H} : ℝ) /
          (#(seqList (univ : Finset X) ws) : ℝ) ≤ ε := by
    rw [div_le_iff₀ hseq_pos]
    have h2 : (#{L ∈ seqList (univ : Finset X) ws | listUnion L ∉ up H} : ℝ) ≤
        2 * ((#(seqList (univ : Finset X) ws) : ℝ) *
          ∑ i ∈ range γ, (Lseq i) ^ (-(0.8 : ℝ) * (0.9 ^ i * ℓ))) := by
      have hm := mul_le_mul_of_nonneg_left (hmarkov.trans hsum_round) (by norm_num : (0 : ℝ) ≤ 2)
      have hmul2 : 2 * ((#{L ∈ seqList (univ : Finset X) ws | listUnion L ∉ up H} : ℝ) * (1 / 2)) =
          (#{L ∈ seqList (univ : Finset X) ws | listUnion L ∉ up H} : ℝ) := by ring
      exact hmul2 ▸ hm
    have h3 : 2 * ((#(seqList (univ : Finset X) ws) : ℝ) *
        ∑ i ∈ range γ, (Lseq i) ^ (-(0.8 : ℝ) * (0.9 ^ i * ℓ))) ≤
        ε * (#(seqList (univ : Finset X) ws) : ℝ) := by
      calc 2 * ((#(seqList (univ : Finset X) ws) : ℝ) *
            ∑ i ∈ range γ, (Lseq i) ^ (-(0.8 : ℝ) * (0.9 ^ i * ℓ)))
          ≤ 2 * ((#(seqList (univ : Finset X) ws) : ℝ) * (ε / 2)) := by gcongr
        _ = ε * (#(seqList (univ : Finset X) ws) : ℝ) := by ring
    exact h2.trans h3
  have hbad_pow :
      (#{W ∈ powersetCard ws.sum (univ : Finset X) | W ∉ up H} : ℝ) /
          ((Fintype.card X).choose ws.sum : ℝ) ≤ ε := by
    have hfc_pos : (0 : ℝ) < (fiberCard ws : ℝ) := by exact_mod_cast fiberCard_pos ws
    have hnum : (#{L ∈ seqList (univ : Finset X) ws | listUnion L ∉ up H} : ℝ) =
        (fiberCard ws : ℝ) * (#{W ∈ powersetCard ws.sum (univ : Finset X) | W ∉ up H} : ℝ) := by
      exact_mod_cast card_seqList_filter_eq (univ : Finset X) ws (fun W ↦ W ∉ up H)
    have hden : (#(seqList (univ : Finset X) ws) : ℝ) =
        (fiberCard ws : ℝ) * ((Fintype.card X).choose ws.sum : ℝ) := by
      have := card_seqList (univ : Finset X) ws
      rw [card_univ] at this
      exact_mod_cast this
    rw [hnum, hden, mul_div_mul_left _ _ hfc_pos.ne'] at hbad_seq
    exact hbad_seq
  have hpart :
      #{W ∈ powersetCard ws.sum (univ : Finset X) | W ∈ up H} +
          #{W ∈ powersetCard ws.sum (univ : Finset X) | W ∉ up H} =
        (Fintype.card X).choose ws.sum := by
    have h := card_filter_add_card_filter_not (s := powersetCard ws.sum (univ : Finset X))
      (p := fun W ↦ W ∈ up H)
    rwa [card_powersetCard, card_univ] at h
  have hchoose_ws_pos : (0 : ℝ) < ((Fintype.card X).choose ws.sum : ℝ) := by
    exact_mod_cast Nat.choose_pos hws_le_n
  have hsum_div :
      (#{W ∈ powersetCard ws.sum (univ : Finset X) | W ∈ up H} : ℝ) /
          ((Fintype.card X).choose ws.sum : ℝ) +
        (#{W ∈ powersetCard ws.sum (univ : Finset X) | W ∉ up H} : ℝ) /
          ((Fintype.card X).choose ws.sum : ℝ) = 1 := by
    rw [← add_div]
    have hpart_r :
        (#{W ∈ powersetCard ws.sum (univ : Finset X) | W ∈ up H} : ℝ) +
          (#{W ∈ powersetCard ws.sum (univ : Finset X) | W ∉ up H} : ℝ) =
        ((Fintype.card X).choose ws.sum : ℝ) := by exact_mod_cast hpart
    rw [hpart_r, div_self hchoose_ws_pos.ne']
  linarith

/-- **Theorem 1.4** (`thm:KK`, `main.tex:342–345`). There is a universal constant `L > 0` such
that for every `ε > 0`, there exists `ℓ₀ ≥ 2` such that for any finite `X`, any nonempty
`ℓ`-bounded hypergraph `H` on `X` with `ℓ ≥ ℓ₀`, and any `p ≥ 0` with `H` not `p`-small and
`L * p * Real.log ℓ ≤ 1`, a uniformly random `⌊(L * p * Real.log ℓ) * |X|⌋`-subset of `X`
belongs to `⟨H⟩` with probability at least `1 - ε`. -/
theorem theorem_1_4 :
    ∃ L > (0 : ℝ), ∀ ε > (0 : ℝ), ∃ ℓ₀ ≥ (2 : ℝ),
      ∀ {X : Type*} [Fintype X] [DecidableEq X]
        {H : Finset (Finset X)} {ℓ p : ℝ},
        ℓ₀ ≤ ℓ → H.Nonempty → IsBounded ℓ H → 0 ≤ p → ¬IsPSmall p H →
        L * p * Real.log ℓ ≤ 1 →
        let m := Nat.floor (L * p * Real.log ℓ * Fintype.card X)
        1 - ε ≤ (#{W ∈ powersetCard m (univ : Finset X) | W ∈ up H} : ℝ) /
          ((Fintype.card X).choose m : ℝ) := by
  refine ⟨32 * (2 : ℝ) ^ 30, by positivity, fun ε hε ↦ ?_⟩
  refine ⟨max 10 (max (Real.exp ((8 / ε) ^ (5 / 2 : ℝ))) ((220 / ε) ^ (7 : ℕ))),
    le_trans (by norm_num) (le_max_left _ _), ?_⟩
  intro X _ _ H ℓ p hℓ hHne hHbd hp hsmall hLp_le m
  have hℓ10 : 10 ≤ ℓ := le_trans (le_max_left _ _) hℓ
  have hℓexp : Real.exp ((8 / ε) ^ (5 / 2 : ℝ)) ≤ ℓ :=
    le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) hℓ
  have hℓpow5 : (220 / ε) ^ (7 : ℕ) ≤ ℓ :=
    le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) hℓ
  have hℓ_pos : 0 < ℓ := by linarith
  have he1 : Real.exp 1 ≤ ℓ := le_trans exp_one_le_four (by linarith)
  have hlogℓ1 : 1 ≤ Real.log ℓ := by
    rw [← Real.log_exp 1]
    exact Real.log_le_log (Real.exp_pos 1) he1
  have hm_le_n : m ≤ Fintype.card X := by
    apply Nat.floor_le_of_le
    have : 32 * (2 : ℝ) ^ 30 * p * Real.log ℓ * Fintype.card X ≤ 1 * Fintype.card X :=
      mul_le_mul_of_nonneg_right hLp_le (Nat.cast_nonneg _)
    linarith
  have hchoose_m_pos : (0 : ℝ) < ((Fintype.card X).choose m : ℝ) := by
    exact_mod_cast Nat.choose_pos hm_le_n
  by_cases h0 : ∅ ∈ H
  · have hall : {W ∈ powersetCard m (univ : Finset X) | W ∈ up H} =
        powersetCard m (univ : Finset X) := by
      ext W
      simp only [mem_filter, mem_powersetCard, mem_up, and_iff_left_iff_imp]
      intro _
      exact ⟨∅, h0, empty_subset W⟩
    rw [hall, card_powersetCard, card_univ, div_self hchoose_m_pos.ne']
    linarith
  · have hnp : 1 / 2 < (Fintype.card X : ℝ) * p :=
      not_isPSmall_card_mul_gt_half hHne h0 hp hsmall
    let γ : ℕ := Nat.floor (Real.log ℓ / Real.log (10 / 9)) + 1
    let k₀ : ℕ := Nat.ceil (Real.sqrt (10 * Real.log ℓ))
    let Lbase : ℝ := (2 : ℝ) ^ 30
    let Lseq : ℕ → ℝ := fun i ↦ if i + k₀ < γ then Lbase else Lbase * Real.sqrt (Real.log ℓ)
    let w : ℕ → ℕ := fun i ↦ Nat.ceil (Lseq i * p * Fintype.card X)
    let ws : List ℕ := (List.range γ).map w
    have hlog109_pos : 0 < Real.log (10 / 9) :=
      Real.log_pos (by norm_num)
    have hγ_le : (γ : ℝ) ≤ 10 * Real.log ℓ + 1 := by
      have hfl : (Nat.floor (Real.log ℓ / Real.log (10 / 9)) : ℝ) ≤
          Real.log ℓ / Real.log (10 / 9) :=
        Nat.floor_le (div_nonneg (by linarith) hlog109_pos.le)
      have hdiv : Real.log ℓ / Real.log (10 / 9) ≤ 10 * Real.log ℓ := by
        rw [div_le_iff₀ hlog109_pos]
        nlinarith [log_ten_ninths_ge]
      push_cast [γ]
      linarith
    have hγ_gt : Real.log ℓ / Real.log (10 / 9) < (γ : ℝ) := by
      push_cast [γ]
      exact Nat.lt_floor_add_one _
    have h09γ : (0.9 : ℝ) ^ γ * ℓ < 1 := by
      have hmul : Real.log ℓ < (γ : ℝ) * Real.log (10 / 9) := (div_lt_iff₀ hlog109_pos).mp hγ_gt
      have hpow : ℓ < (10 / 9 : ℝ) ^ γ := by
        rw [← Real.exp_log hℓ_pos]
        calc Real.exp (Real.log ℓ) < Real.exp ((γ : ℝ) * Real.log (10 / 9)) :=
              Real.exp_lt_exp.mpr hmul
          _ = (10 / 9 : ℝ) ^ γ := by rw [← Real.rpow_natCast, Real.rpow_def_of_pos (by norm_num),
              mul_comm]
      have h09_eq : (0.9 : ℝ) = (10 / 9 : ℝ)⁻¹ := by norm_num
      rw [h09_eq, inv_pow, inv_mul_lt_one₀ (by positivity)]
      exact hpow
    have h09i : ∀ i < γ, 1 ≤ (0.9 : ℝ) ^ i * ℓ := by
      intro i hi
      have hi_le : (i : ℝ) ≤ Nat.floor (Real.log ℓ / Real.log (10 / 9)) := by
        exact_mod_cast Nat.lt_succ_iff.mp hi
      have hfl : (Nat.floor (Real.log ℓ / Real.log (10 / 9)) : ℝ) ≤
          Real.log ℓ / Real.log (10 / 9) :=
        Nat.floor_le (div_nonneg (by linarith) hlog109_pos.le)
      have hmul : (i : ℝ) * Real.log (10 / 9) ≤ Real.log ℓ := by
        rw [← le_div_iff₀ hlog109_pos]
        exact hi_le.trans hfl
      have hpow : (10 / 9 : ℝ) ^ i ≤ ℓ := by
        rw [← Real.exp_log hℓ_pos]
        calc (10 / 9 : ℝ) ^ i = Real.exp ((i : ℝ) * Real.log (10 / 9)) := by
              rw [← Real.rpow_natCast, Real.rpow_def_of_pos (by norm_num), mul_comm]
          _ ≤ Real.exp (Real.log ℓ) := Real.exp_le_exp.mpr hmul
      have h09_eq : (0.9 : ℝ) = (10 / 9 : ℝ)⁻¹ := by norm_num
      rw [h09_eq, inv_pow, one_le_inv_mul₀ (by positivity)]
      exact hpow
    have hLseq_ge : ∀ i, Lbase ≤ Lseq i := by
      intro i
      dsimp only [Lseq]
      split_ifs
      · exact le_rfl
      · have hsq : 1 ≤ Real.sqrt (Real.log ℓ) := by
          rw [← Real.sqrt_one]
          exact Real.sqrt_le_sqrt hlogℓ1
        exact le_mul_of_one_le_right (by positivity) hsq
    have hsum_Lseq : ∑ i ∈ range γ, Lseq i ≤ 16 * Lbase * Real.log ℓ := by
      have hk0_le : (k₀ : ℝ) ≤ 5 * Real.sqrt (Real.log ℓ) := by
        have hceil : (k₀ : ℝ) < Real.sqrt (10 * Real.log ℓ) + 1 :=
          Nat.ceil_lt_add_one (by positivity)
        have hsq10 : Real.sqrt (10 * Real.log ℓ) ≤ 4 * Real.sqrt (Real.log ℓ) := by
          rw [Real.sqrt_mul (by norm_num)]
          have : Real.sqrt 10 ≤ 4 := by
            rw [Real.sqrt_le_left (by norm_num)]
            norm_num
          exact mul_le_mul_of_nonneg_right this (Real.sqrt_nonneg _)
        have h1sq : 1 ≤ Real.sqrt (Real.log ℓ) := by
          rw [← Real.sqrt_one]
          exact Real.sqrt_le_sqrt hlogℓ1
        linarith
      have hle_split : ∀ i ∈ range γ,
          Lseq i ≤ Lbase + (if γ ≤ i + k₀ then Lbase * Real.sqrt (Real.log ℓ) else 0) := by
        intro i _
        dsimp only [Lseq]
        split_ifs with h1 h2 h2
        · omega
        · exact le_add_of_nonneg_right (by positivity)
        · exact le_add_of_nonneg_left (by positivity)
        · omega
      have hcount : #{i ∈ range γ | γ ≤ i + k₀} ≤ k₀ := by
        have hsub : {i ∈ range γ | γ ≤ i + k₀} ⊆ (range k₀).image (fun j ↦ γ - 1 - j) := by
          intro i hi
          rcases mem_filter.mp hi with ⟨hir, hge⟩
          have hir' := mem_range.mp hir
          refine mem_image.mpr ⟨γ - 1 - i, mem_range.mpr (by omega), by omega⟩
        exact (card_le_card hsub).trans (card_image_le.trans (by rw [card_range]))
      calc ∑ i ∈ range γ, Lseq i
          ≤ ∑ i ∈ range γ, (Lbase + if γ ≤ i + k₀ then Lbase * Real.sqrt (Real.log ℓ) else 0) :=
            sum_le_sum hle_split
        _ = (γ : ℝ) * Lbase +
              (#{i ∈ range γ | γ ≤ i + k₀} : ℝ) * (Lbase * Real.sqrt (Real.log ℓ)) := by
            rw [sum_add_distrib, sum_const, card_range, nsmul_eq_mul, sum_ite, sum_const_zero,
              add_zero, sum_const, nsmul_eq_mul]
        _ ≤ (11 * Real.log ℓ) * Lbase +
              (5 * Real.sqrt (Real.log ℓ)) * (Lbase * Real.sqrt (Real.log ℓ)) := by
            have hγ11 : (γ : ℝ) ≤ 11 * Real.log ℓ := by linarith
            have hc' : (#{i ∈ range γ | γ ≤ i + k₀} : ℝ) ≤ 5 * Real.sqrt (Real.log ℓ) :=
              le_trans (by exact_mod_cast hcount) hk0_le
            gcongr
        _ = 16 * Lbase * Real.log ℓ := by
            have hsq_sq : Real.sqrt (Real.log ℓ) * Real.sqrt (Real.log ℓ) = Real.log ℓ :=
              Real.mul_self_sqrt (by linarith)
            nlinarith [hsq_sq]
    have hws_sum_le : (ws.sum : ℝ) ≤ 32 * Lbase * p * Real.log ℓ * Fintype.card X := by
      have hws_eq : ws.sum = ∑ i ∈ range γ, w i := by
        dsimp [ws]
        clear hsum_Lseq
        induction γ with
        | zero => simp
        | succ n ih =>
          rw [List.range_succ, List.map_append, List.sum_append, sum_range_succ, ih]
          rfl
      rw [hws_eq]
      push_cast
      have hw_le : ∀ i ∈ range γ, (w i : ℝ) ≤ 2 * (Lseq i * p * Fintype.card X) := by
        intro i _
        have hbig : 1 ≤ Lseq i * p * Fintype.card X := by
          have hL1 : (2 : ℝ) ≤ Lseq i := by
            linarith [hLseq_ge i, show (2 : ℝ) ≤ Lbase by norm_num [Lbase]]
          have hmul : 2 * (1 / 2 : ℝ) ≤ Lseq i * (Fintype.card X * p) :=
            mul_le_mul hL1 hnp.le (by norm_num) (by positivity)
          linarith
        have hceil : (w i : ℝ) < Lseq i * p * Fintype.card X + 1 :=
          Nat.ceil_lt_add_one (by positivity)
        linarith
      calc ∑ i ∈ range γ, (w i : ℝ)
          ≤ ∑ i ∈ range γ, 2 * (Lseq i * p * Fintype.card X) := sum_le_sum hw_le
        _ = (∑ i ∈ range γ, Lseq i) * (2 * p * Fintype.card X) := by
            rw [sum_mul]
            refine sum_congr rfl fun i _ ↦ ?_
            ring
        _ ≤ (16 * Lbase * Real.log ℓ) * (2 * p * Fintype.card X) := by
            gcongr
        _ = 32 * Lbase * p * Real.log ℓ * Fintype.card X := by ring
    have hws_le_m : ws.sum ≤ m := Nat.le_floor hws_sum_le
    have hws_le_n : ws.sum ≤ Fintype.card X := hws_le_m.trans hm_le_n
    have hseq_pos : (0 : ℝ) < (#(seqList (univ : Finset X) ws) : ℝ) := by
      exact_mod_cast card_seqList_pos (by simpa using hws_le_n)
    have hws_len : ws.length = γ := by simp [ws]
    have hround : ∀ i ∈ range γ,
        ∑ L ∈ seqList (univ : Finset X) ws,
            cost p (useq (fun K ↦ minFrag K) H ℓ (fun j ↦ L.getD j ∅) i) <
          (#(seqList (univ : Finset X) ws) : ℝ) * (Lseq i) ^ (-(0.8 : ℝ) * (0.9 ^ i * ℓ)) := by
      intro i hi
      have hiγ : i < γ := mem_range.mp hi
      have hi_len : i < ws.length := hws_len ▸ hiγ
      have hw_get : ws[i] = w i := by simp [ws]
      have hw_ge : Lseq i * p * (#(univ : Finset X) : ℝ) ≤ (ws[i] : ℝ) := by
        rw [hw_get, card_univ]
        exact Nat.le_ceil _
      exact sum_seqList_cost_useq_lt i univ ws (fun K ↦ minFrag K) isFragmentRule_minFrag
        H (fun _ _ ↦ subset_univ _) ℓ (Lseq i) p hi_len (h09i i hiγ) hHbd (hLseq_ge i) hp
        hw_ge (by simpa using hws_le_n)
    have htail_bound :
        ∑ i ∈ {i ∈ range γ | γ ≤ i + k₀}, (Lseq i) ^ (-(0.8 : ℝ) * (0.9 ^ i * ℓ)) ≤
          ε / 4 := by
      let r : ℝ := (Lbase * Real.sqrt (Real.log ℓ))⁻¹
      have hsq1 : 1 ≤ Real.sqrt (Real.log ℓ) := by
        rw [← Real.sqrt_one]; exact Real.sqrt_le_sqrt hlogℓ1
      have hr_pos : 0 < r := by positivity
      have hr_le : r ≤ (2 : ℝ) ^ (-30 : ℝ) := by
        dsimp [r, Lbase]
        have hle : (2 : ℝ) ^ 30 ≤ (2 : ℝ) ^ 30 * Real.sqrt (Real.log ℓ) :=
          le_mul_of_one_le_right (by positivity) hsq1
        calc ((2 : ℝ) ^ 30 * Real.sqrt (Real.log ℓ))⁻¹ ≤ ((2 : ℝ) ^ 30)⁻¹ :=
              inv_anti₀ (by positivity) hle
          _ = (2 : ℝ) ^ (-30 : ℝ) := by
              rw [← Real.rpow_natCast, ← Real.rpow_neg (by norm_num)]; norm_num
      have hr_008 : r ^ (0.08 : ℝ) ≤ 1 / 2 := by
        have h1 : r ^ (0.08 : ℝ) ≤ ((2 : ℝ) ^ (-30 : ℝ)) ^ (0.08 : ℝ) :=
          Real.rpow_le_rpow hr_pos.le hr_le (by norm_num)
        have h2 : ((2 : ℝ) ^ (-30 : ℝ)) ^ (0.08 : ℝ) = (2 : ℝ) ^ (-2.4 : ℝ) := by
          rw [← Real.rpow_mul (by norm_num)]; norm_num
        have h3 : (2 : ℝ) ^ (-2.4 : ℝ) ≤ (2 : ℝ) ^ (-1 : ℝ) :=
          Real.rpow_le_rpow_of_exponent_le (by norm_num) (by norm_num)
        have h4 : (2 : ℝ) ^ (-1 : ℝ) = 1 / 2 := by norm_num
        linarith
      have hterm_le : ∀ i ∈ {i ∈ range γ | γ ≤ i + k₀},
          (Lseq i) ^ (-(0.8 : ℝ) * (0.9 ^ i * ℓ)) ≤
            r ^ (0.8 : ℝ) * (1 / 2 : ℝ) ^ (γ - 1 - i) := by
        intro i hi
        have hir := mem_range.mp (mem_filter.mp hi).1
        have hge := (mem_filter.mp hi).2
        have hL_eq : Lseq i = r⁻¹ := by
          dsimp [Lseq, r]
          split_ifs with hlt
          · omega
          · rw [inv_inv]
        have h09_g1 : 1 ≤ (0.9 : ℝ) ^ (γ - 1) * ℓ := h09i (γ - 1) (by omega)
        have h09_split :
            (0.9 : ℝ) ^ i * ℓ = (10 / 9 : ℝ) ^ (γ - 1 - i) * ((0.9 : ℝ) ^ (γ - 1) * ℓ) := by
          have hpow_eq : (0.9 : ℝ) ^ (γ - 1) = (0.9 : ℝ) ^ i * (0.9 : ℝ) ^ (γ - 1 - i) := by
            rw [← pow_add]; congr 1; omega
          rw [hpow_eq]
          have h09_inv : (10 / 9 : ℝ) * (0.9 : ℝ) = 1 := by norm_num
          calc (0.9 : ℝ) ^ i * ℓ
              = ((10 / 9 : ℝ) * (0.9 : ℝ)) ^ (γ - 1 - i) * ((0.9 : ℝ) ^ i * ℓ) := by
                  rw [h09_inv, one_pow, one_mul]
            _ = (10 / 9 : ℝ) ^ (γ - 1 - i) * ((0.9 : ℝ) ^ i * (0.9 : ℝ) ^ (γ - 1 - i) * ℓ) := by
                  rw [mul_pow]; ring
        have hexp_ge : (0.8 : ℝ) * (1 + ((γ - 1 - i : ℕ) : ℝ) / 10) ≤ 0.8 * (0.9 ^ i * ℓ) := by
          have h109 := ten_ninths_pow_ge_linear (γ - 1 - i)
          have h09_ge : (10 / 9 : ℝ) ^ (γ - 1 - i) ≤ 0.9 ^ i * ℓ := by
            rw [h09_split]
            exact le_mul_of_one_le_right (by positivity) h09_g1
          nlinarith
        rw [hL_eq, show -(0.8 : ℝ) * (0.9 ^ i * ℓ) = -(0.8 * (0.9 ^ i * ℓ)) by ring,
          Real.inv_rpow hr_pos.le, ← Real.rpow_neg hr_pos.le, neg_neg]
        have hr_le1 : r ≤ 1 := hr_le.trans (by
          have : (2 : ℝ) ^ (-30 : ℝ) ≤ (2 : ℝ) ^ (0 : ℝ) :=
            Real.rpow_le_rpow_of_exponent_le (by norm_num) (by norm_num)
          simpa using this)
        have hpow_le : r ^ (0.8 * (0.9 ^ i * ℓ)) ≤ r ^ (0.8 * (1 + ((γ - 1 - i : ℕ) : ℝ) / 10)) :=
          Real.rpow_le_rpow_of_exponent_ge hr_pos hr_le1 hexp_ge
        refine hpow_le.trans ?_
        have hexp_add : (0.8 : ℝ) * (1 + ((γ - 1 - i : ℕ) : ℝ) / 10) =
            0.8 + 0.08 * ((γ - 1 - i : ℕ) : ℝ) := by ring
        rw [hexp_add, Real.rpow_add hr_pos, Real.rpow_mul hr_pos.le, Real.rpow_natCast]
        exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) hr_008 _) (by positivity)
      have hsum_le :
          ∑ i ∈ {i ∈ range γ | γ ≤ i + k₀}, (Lseq i) ^ (-(0.8 : ℝ) * (0.9 ^ i * ℓ)) ≤
            r ^ (0.8 : ℝ) * ∑ j ∈ range γ, (1 / 2 : ℝ) ^ j := by
        calc ∑ i ∈ {i ∈ range γ | γ ≤ i + k₀}, (Lseq i) ^ (-(0.8 : ℝ) * (0.9 ^ i * ℓ))
            ≤ ∑ i ∈ {i ∈ range γ | γ ≤ i + k₀}, r ^ (0.8 : ℝ) * (1 / 2 : ℝ) ^ (γ - 1 - i) :=
              sum_le_sum hterm_le
          _ = r ^ (0.8 : ℝ) * ∑ i ∈ {i ∈ range γ | γ ≤ i + k₀}, (1 / 2 : ℝ) ^ (γ - 1 - i) := by
              rw [mul_sum]
          _ ≤ r ^ (0.8 : ℝ) * ∑ j ∈ range γ, (1 / 2 : ℝ) ^ j := by
              gcongr
              have hmap : ∑ i ∈ {i ∈ range γ | γ ≤ i + k₀}, (1 / 2 : ℝ) ^ (γ - 1 - i) =
                  ∑ j ∈ ({i ∈ range γ | γ ≤ i + k₀}).image (fun i ↦ γ - 1 - i),
                    (1 / 2 : ℝ) ^ j := by
                rw [sum_image]
                intro a ha b hb hab
                have ha' := mem_range.mp (mem_filter.mp ha).1
                have hb' := mem_range.mp (mem_filter.mp hb).1
                dsimp only at hab
                omega
              rw [hmap]
              refine sum_le_sum_of_subset_of_nonneg ?_ (fun _ _ _ ↦ by positivity)
              intro j hj
              rcases mem_image.mp hj with ⟨i, hi, rfl⟩
              have hi' := mem_range.mp (mem_filter.mp hi).1
              exact mem_range.mpr (by omega)
      have hr08 : r ^ (0.8 : ℝ) ≤ (Real.log ℓ) ^ (-0.4 : ℝ) := by
        have hle : Real.sqrt (Real.log ℓ) ≤ Lbase * Real.sqrt (Real.log ℓ) :=
          le_mul_of_one_le_left (Real.sqrt_nonneg _) (by norm_num [Lbase])
        have hinv : r ≤ (Real.sqrt (Real.log ℓ))⁻¹ :=
          inv_anti₀ (Real.sqrt_pos.mpr (by linarith)) hle
        have hpow : r ^ (0.8 : ℝ) ≤ ((Real.sqrt (Real.log ℓ))⁻¹) ^ (0.8 : ℝ) :=
          Real.rpow_le_rpow hr_pos.le hinv (by norm_num)
        refine hpow.trans_eq ?_
        rw [Real.sqrt_eq_rpow, ← Real.rpow_neg (by linarith), ← Real.rpow_mul (by linarith)]
        norm_num
      have hlog_ge : (8 / ε) ^ (5 / 2 : ℝ) ≤ Real.log ℓ := by
        rw [← Real.log_exp ((8 / ε) ^ (5 / 2 : ℝ))]
        exact Real.log_le_log (Real.exp_pos _) hℓexp
      have hr08_eps : (Real.log ℓ) ^ (-0.4 : ℝ) ≤ ε / 8 := by
        rw [Real.rpow_neg (by linarith), ← one_div,
          div_le_iff₀ (Real.rpow_pos_of_pos (by linarith) _)]
        have h1 : 8 / ε ≤ (Real.log ℓ) ^ (0.4 : ℝ) := by
          have hpow : ((8 / ε) ^ (5 / 2 : ℝ)) ^ (0.4 : ℝ) ≤ (Real.log ℓ) ^ (0.4 : ℝ) :=
            Real.rpow_le_rpow (by positivity) hlog_ge (by norm_num)
          rw [← Real.rpow_mul (by positivity), show (5 / 2 : ℝ) * 0.4 = 1 by norm_num,
            Real.rpow_one] at hpow
          exact hpow
        have hmul : (ε / 8) * (8 / ε) ≤ (ε / 8) * (Real.log ℓ) ^ (0.4 : ℝ) :=
          mul_le_mul_of_nonneg_left h1 (by positivity)
        have heq : (ε / 8) * (8 / ε) = 1 := by field_simp
        rw [heq] at hmul
        exact hmul
      calc ∑ i ∈ {i ∈ range γ | γ ≤ i + k₀}, (Lseq i) ^ (-(0.8 : ℝ) * (0.9 ^ i * ℓ))
          ≤ r ^ (0.8 : ℝ) * ∑ j ∈ range γ, (1 / 2 : ℝ) ^ j := hsum_le
        _ ≤ r ^ (0.8 : ℝ) * 2 := by gcongr; exact geom_sum_half_le_two γ
        _ ≤ (Real.log ℓ) ^ (-0.4 : ℝ) * 2 := by gcongr
        _ ≤ (ε / 8) * 2 := by gcongr
        _ = ε / 4 := by ring
    have hhead_bound :
        ∑ i ∈ {i ∈ range γ | i + k₀ < γ}, (Lseq i) ^ (-(0.8 : ℝ) * (0.9 ^ i * ℓ)) ≤
          ε / 4 := by
      have hk0_ge2 : 2 ≤ k₀ := by
        have h10 : (2 : ℝ) ≤ Real.sqrt (10 * Real.log ℓ) := by
          rw [Real.le_sqrt' (by norm_num)]
          nlinarith
        have : (2 : ℝ) ≤ (k₀ : ℝ) := h10.trans (Nat.le_ceil _)
        exact_mod_cast this
      have hk0_sq : 10 * Real.log ℓ ≤ (k₀ : ℝ) ^ 2 := by
        have h1 : Real.sqrt (10 * Real.log ℓ) ≤ (k₀ : ℝ) := Nat.le_ceil _
        have h2 := mul_self_le_mul_self (Real.sqrt_nonneg _) h1
        rw [Real.mul_self_sqrt (by linarith)] at h2
        linarith
      have hterm_le : ∀ i ∈ {i ∈ range γ | i + k₀ < γ},
          (Lseq i) ^ (-(0.8 : ℝ) * (0.9 ^ i * ℓ)) ≤ ℓ ^ (-0.36 : ℝ) := by
        intro i hi
        have hir := mem_range.mp (mem_filter.mp hi).1
        have hlt := (mem_filter.mp hi).2
        have hL_eq : Lseq i = Lbase := by
          dsimp [Lseq]
          split_ifs
          · rfl
        have h09_k0 : (10 / 9 : ℝ) ^ k₀ ≤ 0.9 ^ i * ℓ := by
          have h09_g1 : 1 ≤ (0.9 : ℝ) ^ (γ - 1) * ℓ := h09i (γ - 1) (by omega)
          have hpow_eq : (0.9 : ℝ) ^ (γ - 1) = (0.9 : ℝ) ^ i * (0.9 : ℝ) ^ (γ - 1 - i) := by
            rw [← pow_add]; congr 1; omega
          have h09_inv : (10 / 9 : ℝ) * (0.9 : ℝ) = 1 := by norm_num
          have hsplit : (0.9 : ℝ) ^ i * ℓ =
              (10 / 9 : ℝ) ^ (γ - 1 - i) * ((0.9 : ℝ) ^ (γ - 1) * ℓ) := by
            rw [hpow_eq]
            calc (0.9 : ℝ) ^ i * ℓ
                = ((10 / 9 : ℝ) * (0.9 : ℝ)) ^ (γ - 1 - i) * ((0.9 : ℝ) ^ i * ℓ) := by
                    rw [h09_inv, one_pow, one_mul]
              _ = (10 / 9 : ℝ) ^ (γ - 1 - i) * ((0.9 : ℝ) ^ i * (0.9 : ℝ) ^ (γ - 1 - i) * ℓ) := by
                    rw [mul_pow]; ring
          have hk0_le_sub : k₀ ≤ γ - 1 - i := by omega
          have hpow_mono : (10 / 9 : ℝ) ^ k₀ ≤ (10 / 9 : ℝ) ^ (γ - 1 - i) :=
            pow_le_pow_right₀ (by norm_num) hk0_le_sub
          rw [hsplit]
          exact hpow_mono.trans (le_mul_of_one_le_right (by positivity) h09_g1)
        have hexp_ge : 0.02 * Real.log ℓ ≤ 0.8 * (0.9 ^ i * ℓ) := by
          have hq := ten_ninths_pow_ge_quad hk0_ge2
          nlinarith [h09_k0, hq, hk0_sq]
        rw [hL_eq]
        have h1 : Lbase ^ (-(0.8 : ℝ) * (0.9 ^ i * ℓ)) ≤ Lbase ^ (-0.02 * Real.log ℓ) := by
          apply Real.rpow_le_rpow_of_exponent_le (by norm_num [Lbase])
          linarith [hexp_ge]
        have h2 : Lbase ^ (-0.02 * Real.log ℓ) ≤ (Real.exp 18) ^ (-0.02 * Real.log ℓ) := by
          rw [show (-0.02 : ℝ) * Real.log ℓ = -(0.02 * Real.log ℓ) by ring]
          rw [Real.rpow_neg (by norm_num [Lbase]), Real.rpow_neg (Real.exp_pos 18).le]
          apply inv_anti₀ (Real.rpow_pos_of_pos (Real.exp_pos 18) _)
          exact Real.rpow_le_rpow (Real.exp_pos 18).le exp_eighteen_lt_two_pow_thirty.le
            (by positivity)
        have h3 : (Real.exp 18) ^ (-0.02 * Real.log ℓ) = ℓ ^ (-0.36 : ℝ) := by
          rw [Real.rpow_def_of_pos (Real.exp_pos 18), Real.log_exp,
            show 18 * (-0.02 * Real.log ℓ) = -0.36 * Real.log ℓ by ring,
            Real.rpow_def_of_pos hℓ_pos, mul_comm (-0.36 : ℝ) (Real.log ℓ)]
        linarith
      have hℓ016 : 220 / ε ≤ ℓ ^ (0.16 : ℝ) := by
        have h1 : ((220 / ε) ^ (7 : ℕ)) ^ (1 / 7 : ℝ) ≤ ℓ ^ (1 / 7 : ℝ) :=
          Real.rpow_le_rpow (by positivity) hℓpow5 (by norm_num)
        rw [← Real.rpow_natCast, ← Real.rpow_mul (by positivity)] at h1
        norm_num at h1
        have h2 : ℓ ^ (1 / 7 : ℝ) ≤ ℓ ^ (0.16 : ℝ) :=
          Real.rpow_le_rpow_of_exponent_le (by linarith) (by norm_num)
        exact h1.trans h2
      have h55_le : 55 * ℓ ^ (-0.16 : ℝ) ≤ ε / 4 := by
        rw [Real.rpow_neg hℓ_pos.le, mul_inv_le_iff₀ (Real.rpow_pos_of_pos hℓ_pos 0.16)]
        calc (55 : ℝ) = (ε / 4) * (220 / ε) := by field_simp; ring
          _ ≤ (ε / 4) * ℓ ^ (0.16 : ℝ) := mul_le_mul_of_nonneg_left hℓ016 (by positivity)
      calc ∑ i ∈ {i ∈ range γ | i + k₀ < γ}, (Lseq i) ^ (-(0.8 : ℝ) * (0.9 ^ i * ℓ))
          ≤ ∑ _i ∈ {i ∈ range γ | i + k₀ < γ}, ℓ ^ (-0.36 : ℝ) := sum_le_sum hterm_le
        _ ≤ (γ : ℝ) * ℓ ^ (-0.36 : ℝ) := by
            rw [sum_const, nsmul_eq_mul]
            have hcard_flt : (#{i ∈ range γ | i + k₀ < γ} : ℝ) ≤ (γ : ℝ) := by
              have hsub : #{i ∈ range γ | i + k₀ < γ} ≤ γ :=
                (card_le_card (filter_subset _ _)).trans_eq (card_range γ)
              exact_mod_cast hsub
            exact mul_le_mul_of_nonneg_right hcard_flt (by positivity)
        _ ≤ (11 * Real.log ℓ) * ℓ ^ (-0.36 : ℝ) := by
            have hγ11 : (γ : ℝ) ≤ 11 * Real.log ℓ := by linarith
            gcongr
        _ ≤ (11 * (5 * ℓ ^ (0.2 : ℝ))) * ℓ ^ (-0.36 : ℝ) := by
            gcongr
            exact log_le_five_rpow_fifth (by linarith)
        _ = 55 * ℓ ^ (-0.16 : ℝ) := by
            rw [mul_assoc, mul_assoc, ← Real.rpow_add hℓ_pos]
            norm_num
            ring
        _ ≤ ε / 4 := h55_le
    have hsplit_sum :
        ∑ i ∈ range γ, (Lseq i) ^ (-(0.8 : ℝ) * (0.9 ^ i * ℓ)) ≤ ε / 2 := by
      have hpart :
          ∑ i ∈ range γ, (Lseq i) ^ (-(0.8 : ℝ) * (0.9 ^ i * ℓ)) =
            ∑ i ∈ {i ∈ range γ | i + k₀ < γ}, (Lseq i) ^ (-(0.8 : ℝ) * (0.9 ^ i * ℓ)) +
              ∑ i ∈ {i ∈ range γ | γ ≤ i + k₀}, (Lseq i) ^ (-(0.8 : ℝ) * (0.9 ^ i * ℓ)) := by
        rw [← sum_filter_add_sum_filter_not (range γ) (fun i ↦ i + k₀ < γ)]
        congr 2
        ext i
        simp only [mem_filter, not_lt]
      calc ∑ i ∈ range γ, (Lseq i) ^ (-(0.8 : ℝ) * (0.9 ^ i * ℓ))
          = ∑ i ∈ {i ∈ range γ | i + k₀ < γ}, (Lseq i) ^ (-(0.8 : ℝ) * (0.9 ^ i * ℓ)) +
              ∑ i ∈ {i ∈ range γ | γ ≤ i + k₀}, (Lseq i) ^ (-(0.8 : ℝ) * (0.9 ^ i * ℓ)) := hpart
        _ ≤ ε / 4 + ε / 4 := add_le_add hhead_bound htail_bound
        _ = ε / 2 := by ring
    have hgood_ws :
        1 - ε ≤ (#{W ∈ powersetCard ws.sum (univ : Finset X) | W ∈ up H} : ℝ) /
            ((Fintype.card X).choose ws.sum : ℝ) :=
      prob_good_of_round_cost hHbd h09γ hp hsmall hws_len hws_le_n hround hsplit_sum
    exact hgood_ws.trans (prob_powersetCard_up_mono H hws_le_m hm_le_n)

end Papers.arxiv_2203_17207
