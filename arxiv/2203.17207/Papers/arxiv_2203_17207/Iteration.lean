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

public import Papers.arxiv_2203_17207.KeyLemma

/-!
# The iteration and Proposition 2.3

Section 2.2 of Park–Pham, *A Proof of the Kahn–Kalai Conjecture* (`main.tex:288–330`).

Given sets `W₁, W₂, …` (here `W 0, W 1, …`), the iteration starts from `ℋ₀ = H` and sets
`ℋ_i = ℋ_{i-1}'(W_i)` and `𝒰_i = 𝒰(W_i)`, computed in `ℋ_{i-1}` with size parameter
`ℓ_{i-1} = 0.9^{i-1} ℓ` (`def.H'`). Tie-breaking in each round is given by an arbitrary rule
`rule K` for each hypergraph `K`. The statements below are deterministic: they hold for every
choice of the sets `W_i`, so in particular almost surely for the random choice of the paper.

## Main declarations

- `isBounded_hseq` (`small`): `ℋ_i` is `0.9^i ℓ`-bounded.
- `union_mem_up_of_mem_hseq` (`capture`): `(W₁ ∪ ⋯ ∪ W_i) ∪ S_i ∈ ⟨H⟩` for `S_i ∈ ℋ_i`.
- `isCover_useq_union_hseq` (`reduction`): `𝒰₁ ∪ ⋯ ∪ 𝒰_i ∪ ℋ_i` covers `H`.
- `prop_2_3`: **Proposition 2.3** (`obs.term`): if `ℓ_γ < 1`, then either `W ∈ ⟨H⟩` or
  `𝒰 = ⋃_{i ≤ γ} 𝒰_i` covers `H`.
- `prop_2_3_cost`: if moreover `H` is not `p`-small, then either `W ∈ ⟨H⟩` or
  `∑_i ∑_{U ∈ 𝒰_i} p^{|U|} > 1/2` (`cost.large`).
-/

public section

open Finset

namespace Papers.arxiv_2203_17207

variable {X : Type*} [Fintype X] [DecidableEq X]

omit [Fintype X] in
/-- The hypergraphs `ℋ_i` of the iteration: `ℋ_0 = H` and `ℋ_{i+1} = ℋ_i'(W_{i+1})`, computed
with size parameter `0.9^i ℓ` (the sets `W_1, W_2, …` are `W 0, W 1, …`). -/
noncomputable def hseq (rule : Finset (Finset X) → Finset X → Finset X → Finset X)
    (H : Finset (Finset X)) (ℓ : ℝ) (W : ℕ → Finset X) : ℕ → Finset (Finset X)
  | 0 => H
  | i + 1 => nextHyp (hseq rule H ℓ W i) (rule (hseq rule H ℓ W i)) (0.9 ^ i * ℓ) (W i)

omit [Fintype X] in
/-- The covers `𝒰_{i+1} = 𝒰(W_{i+1})`, computed in `ℋ_i` with size parameter `0.9^i ℓ`. -/
noncomputable def useq (rule : Finset (Finset X) → Finset X → Finset X → Finset X)
    (H : Finset (Finset X)) (ℓ : ℝ) (W : ℕ → Finset X) (i : ℕ) : Finset (Finset X) :=
  fragCover (hseq rule H ℓ W i) (rule (hseq rule H ℓ W i)) (0.9 ^ i * ℓ) (W i)

section Iteration

variable {rule : Finset (Finset X) → Finset X → Finset X → Finset X}
  {H : Finset (Finset X)} {ℓ : ℝ} {W : ℕ → Finset X}

omit [Fintype X] in
theorem hseq_zero : hseq rule H ℓ W 0 = H := by
  rw [hseq]

omit [Fintype X] in
theorem hseq_succ (i : ℕ) :
    hseq rule H ℓ W (i + 1) =
      nextHyp (hseq rule H ℓ W i) (rule (hseq rule H ℓ W i)) (0.9 ^ i * ℓ) (W i) := by
  rw [hseq]

omit [Fintype X] in
theorem useq_def (i : ℕ) :
    useq rule H ℓ W i =
      fragCover (hseq rule H ℓ W i) (rule (hseq rule H ℓ W i)) (0.9 ^ i * ℓ) (W i) := by
  rw [useq]

omit [Fintype X] in
/-- **`small`.** If `H` is `ℓ`-bounded, then `ℋ_i` is `0.9^i ℓ`-bounded. -/
theorem isBounded_hseq (hH : IsBounded ℓ H) (i : ℕ) :
    IsBounded (0.9 ^ i * ℓ) (hseq rule H ℓ W i) := by
  rw [isBounded_iff]
  cases i with
  | zero =>
    rw [hseq_zero, pow_zero, one_mul]
    exact isBounded_iff.mp hH
  | succ i =>
    intro T hT
    rw [hseq_succ] at hT
    have h := card_lt_of_mem_nextHyp hT
    rw [pow_succ]
    linarith

/-- **`capture`.** Every `S_i ∈ ℋ_i` satisfies `(W_1 ∪ ⋯ ∪ W_i) ∪ S_i ∈ ⟨H⟩`. -/
theorem union_mem_up_of_mem_hseq (hrule : ∀ K, IsFragmentRule K (rule K)) (i : ℕ) :
    ∀ T ∈ hseq rule H ℓ W i, (range i).biUnion W ∪ T ∈ up H := by
  induction i with
  | zero =>
    intro T hT
    rw [hseq_zero] at hT
    rw [range_zero, biUnion_empty, empty_union, mem_up]
    exact ⟨T, hT, subset_rfl⟩
  | succ i ih =>
    intro T hT
    rw [hseq_succ] at hT
    obtain ⟨S', hS', hsub⟩ := exists_edge_of_mem_nextHyp (hrule _) hT
    obtain ⟨S₀, hS₀, hS₀sub⟩ := mem_up.mp (ih S' hS')
    refine mem_up.mpr ⟨S₀, hS₀, hS₀sub.trans (union_subset ?_ ?_)⟩
    · exact (biUnion_subset_biUnion_of_subset_left W
        (range_subset_range.mpr (Nat.le_succ i))).trans subset_union_left
    · exact hsub.trans (union_subset_union
        (subset_biUnion_of_mem W (mem_range.mpr (Nat.lt_succ_self i))) subset_rfl)

/-- **`reduction`, iterated.** `𝒰_1 ∪ ⋯ ∪ 𝒰_i ∪ ℋ_i` covers `H`. -/
theorem isCover_useq_union_hseq (hrule : ∀ K, IsFragmentRule K (rule K)) (i : ℕ) :
    IsCover ((range i).biUnion (useq rule H ℓ W) ∪ hseq rule H ℓ W i) H := by
  rw [isCover_iff]
  induction i with
  | zero =>
    intro A hA
    rw [hseq_zero]
    exact ⟨A, mem_union_right _ hA, subset_rfl⟩
  | succ i ih =>
    intro A hA
    obtain ⟨S, hS, hSA⟩ := ih A hA
    have hmono : (range i).biUnion (useq rule H ℓ W) ⊆
        (range (i + 1)).biUnion (useq rule H ℓ W) :=
      biUnion_subset_biUnion_of_subset_left _ (range_subset_range.mpr (Nat.le_succ i))
    rcases mem_union.mp hS with hS | hS
    · exact ⟨S, mem_union_left _ (hmono hS), hSA⟩
    · obtain ⟨S'', hS'', hS''S⟩ := isCover_iff.mp
        (isCover_fragCover_union_nextHyp (hrule (hseq rule H ℓ W i)) (ℓ := 0.9 ^ i * ℓ)
          (W := W i)) S hS
      refine ⟨S'', ?_, hS''S.trans hSA⟩
      rcases mem_union.mp hS'' with h | h
      · refine mem_union_left _ (subset_biUnion_of_mem (useq rule H ℓ W)
          (mem_range.mpr (Nat.lt_succ_self i)) ?_)
        rw [useq_def]
        exact h
      · rw [hseq_succ]
        exact mem_union_right _ h

/-- **Proposition 2.3** (`obs.term`). Let `H` be `ℓ`-bounded and let `γ` satisfy
`ℓ_γ = 0.9^γ ℓ < 1`. Then either `W = W_1 ∪ ⋯ ∪ W_γ ∈ ⟨H⟩`, or `𝒰 = 𝒰_1 ∪ ⋯ ∪ 𝒰_γ` covers
`H`. -/
theorem prop_2_3 (hrule : ∀ K, IsFragmentRule K (rule K)) (hH : IsBounded ℓ H) {γ : ℕ}
    (hγ : 0.9 ^ γ * ℓ < 1) :
    (range γ).biUnion W ∈ up H ∨ IsCover ((range γ).biUnion (useq rule H ℓ W)) H := by
  have hempty : ∀ T ∈ hseq rule H ℓ W γ, T = ∅ := by
    intro T hT
    have h := isBounded_iff.mp (isBounded_hseq hH γ (rule := rule) (W := W)) T hT
    have : #T < 1 := by exact_mod_cast h.trans_lt hγ
    exact card_eq_zero.mp (Nat.lt_one_iff.mp this)
  by_cases h0 : ∅ ∈ hseq rule H ℓ W γ
  · left
    simpa using union_mem_up_of_mem_hseq hrule γ ∅ h0
  · right
    have hcov := isCover_iff.mp (isCover_useq_union_hseq hrule γ (H := H) (ℓ := ℓ) (W := W))
    rw [isCover_iff]
    intro A hA
    obtain ⟨S, hS, hSA⟩ := hcov A hA
    rcases mem_union.mp hS with hS | hS
    · exact ⟨S, hS, hSA⟩
    · exact absurd (hempty S hS ▸ hS) h0

/-- **`cost.large` for the iteration.** Under the hypotheses of Proposition 2.3, if `H` is not
`p`-small (with `p ≥ 0`), then either `W ∈ ⟨H⟩` or the total cost
`∑_{i ≤ γ} ∑_{U ∈ 𝒰_i} p^{|U|}` exceeds `1/2`. -/
theorem prop_2_3_cost (hrule : ∀ K, IsFragmentRule K (rule K)) (hH : IsBounded ℓ H) {γ : ℕ}
    (hγ : 0.9 ^ γ * ℓ < 1) {p : ℝ} (hp : 0 ≤ p) (hsmall : ¬IsPSmall p H) :
    (range γ).biUnion W ∈ up H ∨ 1 / 2 < ∑ i ∈ range γ, cost p (useq rule H ℓ W i) := by
  refine (prop_2_3 hrule hH hγ).imp_right fun hcov ↦ ?_
  refine (half_lt_cost_of_not_isPSmall hsmall hcov).trans_le ?_
  rw [cost_def]
  simp only [cost_def]
  exact sum_biUnion_le_of_nonneg _ _ fun S ↦ pow_nonneg hp _

end Iteration

end Papers.arxiv_2203_17207
