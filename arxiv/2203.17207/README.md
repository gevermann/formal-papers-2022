# Formalization of `arXiv:2203.17207v2`: *A Proof of the Kahn-Kalai Conjecture*

> This formalization is of v2 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Standalone Lean 4 formalization of Jinyoung Park and Huy Tuan Pham's
*A Proof of the Kahn-Kalai Conjecture* (`arXiv:2203.17207v2`). It covers the paper's definitions
and main results:

- **Covers, `p`-smallness, and thresholds (Section 1).** The up-set `⟨G⟩`, covers,
  `p`-smallness, the product measure `μ_p`, the trivial lower bound
  `μ_p(F) ≤ μ_p(⟨G⟩) ≤ ∑_{S ∈ G} p^{|S|}` (`thr.lb`), existence and uniqueness of the threshold
  `p_c(F)` via strict monotonicity and continuity of `p ↦ μ_p(F)`, the expectation-threshold
  `q(F)`, and `ℓ(F)`.
- **Minimum fragments and the key lemma (Section 2.1).** Minimum `(S, W)`-fragments, the
  hypergraphs `𝒢(W)`, `𝒰(W)`, and `ℋ'(W)`, the specification argument (Steps 1 and 2), and
  **Lemma 2.1** with explicit constants:
  `∑_{W ∈ (X choose w)} ∑_{U ∈ 𝒰(W)} p^{|U|} < C(n, w) L^{-0.8 ℓ}`.
- **The iteration and Theorem 1.4 (Section 2.2).** The properties `small`, `capture`, and
  `reduction`, **Proposition 2.3**, sequential sampling of disjoint subsets `W_1, …, W_γ`
  (`seqList`), the expectation/Markov assembly, and **Theorem 1.4** (`thm:KK`).
- **The Kahn–Kalai conjecture (Section 1).** Monotonicity of `k ↦ ℙ(X_k ∈ F)`, Chebyshev
  concentration for `|X_{p'}|`, and **Theorem 1.1** (`thm:KKC`):
  `p_c(F) ≤ K q(F) log ℓ(F)`.

## Source & Attribution

- **Title**: *A Proof of the Kahn-Kalai Conjecture*
- **Author(s)**: Jinyoung Park, Huy Tuan Pham
- **Copyright**: Copyright © 2022 Jinyoung Park, Huy Tuan Pham (retained under CC BY 4.0).
- **Source**: <https://arxiv.org/abs/2203.17207> (`arXiv:2203.17207v2`)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0)
  (<https://creativecommons.org/licenses/by/4.0/>, legal code:
  <https://creativecommons.org/licenses/by/4.0/legalcode>)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of
  CC BY 4.0; see <https://creativecommons.org/licenses/by/4.0/legalcode>).
- **Modifications / Adaptation Notice**: These Lean 4 modules and this `README.md` are an
  AI-generated mathematical formalization adapted from the source preprint. No endorsement by or
  affiliation with the original authors or copyright holders is implied.

## Scope

This formalization covers the paper's main theorems in full:
- **Theorem 1.1** (`thm:KKC`, the Kahn–Kalai conjecture: `p_c(F) ≤ K q(F) log ℓ(F)`), including
  existence and uniqueness of `p_c(F)`, monotonicity of `k ↦ ℙ(X_k ∈ F)`, and Chebyshev
  concentration for `|X_{p'}|`.
- **Theorem 1.4** (`thm:KK`), including Lemma 2.1 (`L ≥ 2^30`), Proposition 2.3, sequential
  sampling of disjoint subsets `W_1, …, W_γ`, and the expectation/Markov assembly.

Cited background results from prior work—Theorem 1.2 (the fractional version of Frankston, Kahn,
Narayanan and Park) and Conjecture 1.4 of Talagrand—are out of scope.

## Main Results

| Source Result | Lean Declaration |
| :--- | :--- |
| `⟨G⟩`, covers, `p`-small (Section 1) | `Papers.arxiv_2203_17207.up`, `Papers.arxiv_2203_17207.IsCover`, `Papers.arxiv_2203_17207.IsPSmall` |
| `μ_p`, `ℓ`-bounded | `Papers.arxiv_2203_17207.mu`, `Papers.arxiv_2203_17207.IsBounded` |
| `thr.lb`: `μ_p(⟨G⟩) ≤ ∑_{S ∈ G} p^{\|S\|}` | `Papers.arxiv_2203_17207.mu_up_le_cost` |
| `q(F) ≤ p_c(F)` | `Papers.arxiv_2203_17207.mu_le_half_of_isPSmall` |
| Minimum `(S, W)`-fragment | `Papers.arxiv_2203_17207.IsMinFragment`, `Papers.arxiv_2203_17207.IsFragmentRule` |
| `𝒢(W)`, `𝒰(W)`, `ℋ'(W)` (`H'`) | `Papers.arxiv_2203_17207.bigEdges`, `Papers.arxiv_2203_17207.fragCover`, `Papers.arxiv_2203_17207.nextHyp` |
| `cover`: `ℋ'(W)` covers `H \ 𝒢(W)` | `Papers.arxiv_2203_17207.isCover_nextHyp` |
| `T.in.S` | `Papers.arxiv_2203_17207.IsMinFragment.subset_of_edge` |
| Step 1: `C(n, w + m) ≤ C(n, w) (n / w)^m` | `Papers.arxiv_2203_17207.choose_add_mul_pow_le` |
| Steps 1–2: counting `(W, T(S, W))` (`TSW`) | `Papers.arxiv_2203_17207.card_fragPairs_le` |
| Lemma 2.1 (`lem3.1`, `lem.alt`) | `Papers.arxiv_2203_17207.lemma_2_1` |
| `cost.large` and Markov `(⋆)`, one round | `Papers.arxiv_2203_17207.half_lt_cost_of_not_isPSmall`, `Papers.arxiv_2203_17207.card_isCover_fragCover_lt` |
| `small`, `capture`, `reduction` (iterated) | `Papers.arxiv_2203_17207.isBounded_hseq`, `Papers.arxiv_2203_17207.union_mem_up_of_mem_hseq`, `Papers.arxiv_2203_17207.isCover_useq_union_hseq` |
| Proposition 2.3 (`obs.term`) | `Papers.arxiv_2203_17207.prop_2_3` |
| Proposition 2.3 with `cost.large` | `Papers.arxiv_2203_17207.prop_2_3_cost` |
| Sequential sampling `(W_1, …, W_γ)` | `Papers.arxiv_2203_17207.seqList`, `Papers.arxiv_2203_17207.sum_seqList_cost_useq_lt` |
| **Theorem 1.4** (`thm:KK`) | `Papers.arxiv_2203_17207.theorem_1_4` |
| `p_c(F)` existence & uniqueness, `q(F)`, `ℓ(F)` | `Papers.arxiv_2203_17207.threshold`, `Papers.arxiv_2203_17207.existsUnique_threshold`, `Papers.arxiv_2203_17207.expThreshold`, `Papers.arxiv_2203_17207.ell` |
| **Theorem 1.1** (`thm:KKC`, Kahn–Kalai) | `Papers.arxiv_2203_17207.theorem_1_1` |

Non-vacuity witnesses for the theorems with custom predicates are in
`Papers/arxiv_2203_17207/NonVacuity.lean`.

## Formalization Notes

No errors were found in the formalized part of the paper. The following choices make
quantifiers and conventions explicit:

1. **Tie-breaking.** The paper breaks ties between minimum fragments "arbitrarily". All results
   are proved for an arbitrary rule `frag` with `IsFragmentRule H frag`, that is, `frag S W` is a
   minimum `(S, W)`-fragment for every `S ∈ H` and every `W`. In the iteration, each round may use
   its own rule (`rule K` for the current hypergraph `K`). A canonical rule `minFrag` shows that
   such rules exist.
2. **Constants and rounding.** "`L` sufficiently large" is made explicit as `L ≥ 2^30`. The
   paper omits floors and ceilings, so `w = L p n` is generalized to any integer `w` with
   `L p n ≤ w ≤ n`. Lemma 2.1 is stated for real `ℓ ≥ 1`, which covers every round
   `ℓ_{i-1} = 0.9^{i-1} ℓ` of the iteration, since `ℓ_{γ-1} ≥ 1`.
3. **Expectations and sequential sampling.** Lemma 2.1 is stated in its equivalent summed form
   `lem.alt`, a sum over all `w`-subsets `W` of `X`. In `TheoremKK.lean`, sequential sampling of
   `W_1, …, W_γ` is modeled by `seqList`, whose union fibers uniformly over `m`-subsets of `X`
   (`card_seqList_filter_eq`), avoiding heavy measure-theoretic boilerplate.
4. **Determinism of the iteration.** The sets `W_i` are arbitrary in `prop_2_3`. Pairwise
   disjointness and uniform randomness are not needed for Proposition 2.3 or for the
   properties `small`, `capture` and `reduction`.
5. **Concentration in `Theorem 1.1`.** In the derivation of `thm:KKC` from `thm:KK`, `ℙ(|X_{p'}| ≥ m) > 2/3`
   is proved via Chebyshev's inequality (`chebyshev_binom`) using `|X| q > 1/2` and `L ≥ 2^30`.
