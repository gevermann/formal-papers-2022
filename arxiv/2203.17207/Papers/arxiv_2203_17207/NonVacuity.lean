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

public import Papers.arxiv_2203_17207.TheoremKKC

/-!
# Non-vacuity witnesses

The joint hypotheses of the headline theorems are satisfiable:

- `lemma_2_1_hyps`: on `X = Fin (2 ^ 31)`, the singleton hypergraph `H = univ.image singleton`
  is `1`-bounded and not `p`-small for `p = (2 ^ 31)⁻¹`, and `w = 2 ^ 30` satisfies
  `L * p * |X| ≤ w ≤ |X|` for `L = 2 ^ 30`. With `minFrag`, these satisfy all hypotheses of
  `lemma_2_1` and `card_isCover_fragCover_lt`.
- `prop_2_3_hyps`: on `X = Fin 2`, the hypergraph `H = {{0}, {1}}` is `1`-bounded, `γ = 1` has
  `0.9 ^ γ * 1 < 1`, and `H` is not `(1 / 3)`-small, satisfying all hypotheses of `prop_2_3` and
  `prop_2_3_cost` with `rule = minFrag`.
- `mu_le_half_of_isPSmall_hyps`: on `X = Fin 2`, `F = {{0, 1}}` is `(1 / 2)`-small (witnessed by
  `G = {{0, 1}}` of cost `1 / 4 ≤ 1 / 2`), satisfying all hypotheses of `mu_le_half_of_isPSmall`.
- `theorem_1_1_hyps`: on `X = Fin 2`, `F = {{0, 1}}` is a nontrivial increasing property,
  satisfying all hypotheses of `theorem_1_1`.
-/

public section

open Finset

namespace Papers.arxiv_2203_17207

/-- **Non-vacuity of `lemma_2_1` and `card_isCover_fragCover_lt`.** -/
theorem lemma_2_1_hyps :
    let H : Finset (Finset (Fin (2 ^ 31))) := univ.image singleton
    let p : ℝ := ((2 : ℝ) ^ 31)⁻¹
    let L : ℝ := (2 : ℝ) ^ 30
    let w : ℕ := 2 ^ 30
    IsFragmentRule H (minFrag H) ∧ (1 : ℝ) ≤ 1 ∧ IsBounded 1 H ∧ (2 : ℝ) ^ 30 ≤ L ∧ 0 ≤ p ∧
      L * p * Fintype.card (Fin (2 ^ 31)) ≤ w ∧ w ≤ Fintype.card (Fin (2 ^ 31)) ∧
      ¬IsPSmall p H := by
  intro H p L w
  have hp0 : 0 ≤ p := by dsimp only [p]; positivity
  refine ⟨isFragmentRule_minFrag H, le_rfl, isBounded_iff.mpr ?_, le_rfl, hp0, ?_, ?_, ?_⟩
  · intro S hS
    obtain ⟨x, -, rfl⟩ := mem_image.mp hS
    simp
  · dsimp only [L, p, w]
    rw [Fintype.card_fin]
    norm_num
  · dsimp only [w]
    rw [Fintype.card_fin]
    norm_num
  · rw [isPSmall_iff]
    rintro ⟨G, hG, hc⟩
    by_cases h0 : (∅ : Finset (Fin (2 ^ 31))) ∈ G
    · have h1 : cost p {∅} ≤ cost p G := cost_mono hp0 (singleton_subset_iff.mpr h0)
      rw [cost_def, sum_singleton, card_empty, pow_zero] at h1
      have : (1 : ℝ) ≤ 1 / 2 := h1.trans hc
      norm_num at this
    · have hHG : H ⊆ G := by
        intro S hS
        obtain ⟨T, hT, hTS⟩ := isCover_iff.mp hG S hS
        obtain ⟨x, -, rfl⟩ := mem_image.mp hS
        rcases subset_singleton_iff.mp hTS with rfl | rfl
        · exact absurd hT h0
        · exact hT
      have hcost_H : cost p H = 1 := by
        rw [cost_def, sum_image (fun x _ y _ h ↦ singleton_injective h)]
        simp only [card_singleton, pow_one, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]
        dsimp only [p]
        norm_num
      have h1 : cost p H ≤ cost p G := cost_mono hp0 hHG
      have : (1 : ℝ) ≤ 1 / 2 := (hcost_H ▸ h1).trans hc
      norm_num at this

/-- **Non-vacuity of `prop_2_3` and `prop_2_3_cost`.** -/
theorem prop_2_3_hyps :
    let H : Finset (Finset (Fin 2)) := {{0}, {1}}
    (∀ K : Finset (Finset (Fin 2)), IsFragmentRule K (minFrag K)) ∧ IsBounded 1 H ∧
      (0.9 : ℝ) ^ 1 * 1 < 1 ∧ (0 : ℝ) ≤ 1 / 3 ∧ ¬IsPSmall (1 / 3) H := by
  intro H
  have hp0 : (0 : ℝ) ≤ 1 / 3 := by norm_num
  refine ⟨fun K ↦ isFragmentRule_minFrag K, isBounded_iff.mpr ?_, by norm_num, hp0, ?_⟩
  · intro S hS
    rcases mem_insert.mp hS with rfl | hS
    · simp
    · rw [mem_singleton.mp hS]
      simp
  · rw [isPSmall_iff]
    rintro ⟨G, hG, hc⟩
    by_cases h0 : (∅ : Finset (Fin 2)) ∈ G
    · have h1 : cost (1 / 3) {∅} ≤ cost (1 / 3) G := cost_mono hp0 (singleton_subset_iff.mpr h0)
      rw [cost_def, sum_singleton, card_empty, pow_zero] at h1
      linarith
    · have hmem : ∀ x : Fin 2, ({x} : Finset (Fin 2)) ∈ G := by
        intro x
        have hxH : ({x} : Finset (Fin 2)) ∈ H := by fin_cases x <;> simp [H]
        obtain ⟨T, hT, hTx⟩ := isCover_iff.mp hG {x} hxH
        rcases subset_singleton_iff.mp hTx with rfl | rfl
        · exact absurd hT h0
        · exact hT
      have hHG : H ⊆ G := by
        intro S hS
        rcases mem_insert.mp hS with rfl | hS
        · exact hmem 0
        · rw [mem_singleton.mp hS]
          exact hmem 1
      have hcost_H : cost (1 / 3) H = 2 / 3 := by
        rw [cost_def]
        have h01 : ({0} : Finset (Fin 2)) ≠ {1} := by decide
        rw [sum_pair h01]
        norm_num
      have h1 : cost (1 / 3) H ≤ cost (1 / 3) G := cost_mono hp0 hHG
      linarith

/-- **Non-vacuity of `mu_le_half_of_isPSmall`.** -/
theorem mu_le_half_of_isPSmall_hyps :
    (0 : ℝ) ≤ 1 / 2 ∧ (1 / 2 : ℝ) ≤ 1 ∧
      IsPSmall (1 / 2) ({{0, 1}} : Finset (Finset (Fin 2))) := by
  refine ⟨by norm_num, by norm_num, ?_⟩
  rw [isPSmall_iff]
  refine ⟨{{0, 1}}, ?_, ?_⟩
  · rw [isCover_iff]
    intro S hS
    rw [mem_singleton.mp hS]
    exact ⟨{0, 1}, mem_singleton_self _, subset_rfl⟩
  · rw [cost_def, sum_singleton]
    have hcard : #({0, 1} : Finset (Fin 2)) = 2 := by decide
    rw [hcard]
    norm_num

/-- **Non-vacuity of `theorem_1_1` (`thm:KKC`).** -/
theorem theorem_1_1_hyps :
    IsNontrivialIncreasing ({{0, 1}} : Finset (Finset (Fin 2))) := by
  rw [isNontrivialIncreasing_iff, isIncreasing_iff]
  refine ⟨?_, ⟨{0, 1}, mem_singleton_self _⟩, ?_⟩
  · intro A hA B hAB
    rw [mem_singleton.mp hA] at hAB
    rw [mem_singleton]
    exact eq_of_subset_of_card_le (subset_univ B)
      (by simpa [show #({0, 1} : Finset (Fin 2)) = 2 by decide] using card_le_card hAB)
  · intro h
    have h0 : (∅ : Finset (Fin 2)) ∈ ({{0, 1}} : Finset (Finset (Fin 2))) := h ▸ mem_univ _
    exact absurd (mem_singleton.mp h0) (by decide)

end Papers.arxiv_2203_17207
