# Formalization of `arXiv:2211.09055v2`: *A constant lower bound for the union-closed sets conjecture*

Standalone Lean 4 formalization of Justin Gilmer's *A constant lower bound for the union-closed
sets conjecture* (`arXiv:2211.09055v2`). The formalization covers the complete chain of the
paper's main argument:

- **Theorem 1 (the information-theoretic statement).** If `A, B` are independent samples of a
  distribution over subsets of `[n]` with `Pr[i ∈ A] ≤ 0.01` for every `i`, then
  `H(A ∪ B) ≥ 1.26 H(A)`.
- **Theorem 2 (the union-closed corollary).** Every nonempty union-closed family
  `F ⊆ 2^[n]`, `F ≠ {∅}`, has an element contained in at least a `0.01` fraction of its sets.
- **Lemma 1 (the key lemma), with Lemmas 2–5.** These are the binary-entropy inequalities and the
  `C₀ / C₁` block decomposition.
- **The entropy calculus used by the proof.** This includes the chain rule
  `H(A) = ∑_i H(A_i | A_{<i})`, the conditioning inequality `H(X | Y) ≤ H(X | f(Y))` (for binary
  `X`), the reduction of `H((A ∪ B)_i | A_{<i}, B_{<i})` to Lemma 1, and the maximum-entropy bound
  that gives `H(A ∪ B) ≤ H(A)` for `A` uniform on a union-closed family.

## Source & Attribution

- **Title**: *A constant lower bound for the union-closed sets conjecture*
- **Author(s)**: Justin Gilmer
- **Copyright**: Copyright © 2022 the author(s) (retained under CC BY 4.0).
- **Source**: <https://arxiv.org/abs/2211.09055> (`arXiv:2211.09055v2`)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0)
  (<https://creativecommons.org/licenses/by/4.0/>, legal code:
  <https://creativecommons.org/licenses/by/4.0/legalcode>)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of
  CC BY 4.0; see <https://creativecommons.org/licenses/by/4.0/legalcode>).
- **Modifications / Adaptation Notice**: These Lean 4 modules and this `README.md` are an
  AI-generated mathematical formalization adapted from the source preprint. The proof of
  Lemma 2 is replaced by a rigorous estimate, as documented below under Formalization Notes. No
  endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

Sections 1–4 of the paper are formalized in full: Theorems 1 and 2, Lemmas 1–5, and the two
properties of conditional entropy from Section 2 in the form the proof uses them. The following
are **out of scope**:

- Section 5 (*A possible path towards resolving the conjecture*): the KL-divergence identity and
  Conjecture 1. Conjecture 1 is an open question in the paper, and the paper's update notes that
  it was later refuted.
- The entropy computations of Examples 1–3 and the extremality hypothesis after them, Figure 1,
  the Conclusion's open questions, and the Update note on later work.

Modelling conventions:

- **Random subsets.** A distribution of a random subset `A ⊆ [n]` is a weight function
  `μ : Finset (Fin n) → ℝ` with `μ ≥ 0` and `∑ μ = 1`. The ground set `[n]` is `Fin n`. The law
  of `A ∪ B` for independent `A, B ∼ μ` is `unionDist μ`. A random variable `f(X)` is a function
  `f` on the sample space. Its law is described by the fiber masses `fiberMass ν f c`, and
  `condMass ν f b c` is the mass of `f(X) = c ∧ b(X)`.
- **Entropy.** Entropies are measured in nats (`Real.negMulLog`, `Real.binEntropy`), whereas
  the paper uses base-2 logarithms. Changing the base rescales every entropy by `1 / log 2`, so
  all of the paper's (homogeneous) inequalities are unaffected.
- **Conditional entropy.** For a binary variable `1_{b(X)}` and a conditioning variable `f(X)`,
  the conditional entropy is `condBinEnt ν f b = ∑_c Pr[f(X) = c] · h(Pr[b(X) | f(X) = c])`. This
  is the only kind of conditional entropy that the proof uses.

## Main Results

| Source Result | Lean Declaration |
| :--- | :--- |
| Theorem 1 (`thm:t1`) | `Papers.arxiv_2211_09055.entropy_unionDist_ge` |
| Theorem 1, strict form (`H(A) > 0 ⇒ H(A ∪ B) > H(A)`, abstract) | `Papers.arxiv_2211_09055.entropy_lt_entropy_unionDist` |
| Theorem 2 (`thm:t2`) | `Papers.arxiv_2211_09055.exists_frequent_element` |
| `H(A ∪ B) ≤ H(A)` for `A` uniform on a union-closed family (§1) | `Papers.arxiv_2211_09055.entropy_unionDist_le_of_isUnionClosed` |
| Chain rule for entropy (§2, property 1) | `Papers.arxiv_2211_09055.entropy_eq_sum_condBinEnt`, `Papers.arxiv_2211_09055.fiberEnt_pair` |
| `H(X \| Y) ≤ H(X \| f(Y))` (§2, property 2), binary `X` | `Papers.arxiv_2211_09055.condBinEnt_le_comp` |
| Equation (1) (`eq:main`): `H((A∪B)_i \| (A∪B)_{<i}) ≥ 1.26 H(A_i \| A_{<i})` | `Papers.arxiv_2211_09055.condBinEnt_unionDist_ge` |
| `H(X ∪ X' \| C, C') = 𝔼_{c,c'} h(p_c + p_{c'} - p_c p_{c'})` (restatement of Lemma 1) | `Papers.arxiv_2211_09055.condBinEnt_prod` |
| Lemma 1 (`lem:l5`), succinct form | `Papers.arxiv_2211_09055.key_lemma` |
| Lemma 2 (`lem:l1`) | `Papers.arxiv_2211_09055.binEntropy_union_ge` |
| Lemma 2, numerical core `h(1.8 m) ≥ 1.4 h(m)` on `[0, 0.1]` | `Papers.arxiv_2211_09055.binEntropy_nine_fifths_mul_ge` |
| Lemma 3 (`lem:l2`) | `Papers.arxiv_2211_09055.one_sub_mul_binEntropy_le` |
| Lemmas 4 and 5 (`lem:l3`, `lem:l4`), and Markov's inequality (6) (`eq:eq3`) | `Papers.arxiv_2211_09055.key_lemma_C0`, `Papers.arxiv_2211_09055.key_lemma_C0_C1` (Markov's inequality proved inside `key_lemma`) |
| Maximum entropy on a finite support | `Papers.arxiv_2211_09055.entropy_le_log_card` |

Non-vacuity witnesses are in `Papers/arxiv_2211_09055/NonVacuity.lean`. The biased coin on `[1]`
(Example 2 with `p = 0.01`) satisfies all hypotheses of Theorem 1, including `H(A) > 0`. The
power set of `[1]` satisfies the hypotheses of Theorem 2.

## Formalization Notes

1. **Lemma 2 (`lem:l1`): the minimization claim is replaced by an explicit estimate.** The
   paper reduces Lemma 2 to the claim that `g(p) = H(0.9p) / H(0.5p)` is minimized on
   `(0, 0.2]` at `p = 0.2`. This claim is stated without proof (while Figure 1 plots the
   two-variable ratio `f(p, p') = 2H(p + p' - p p') / (H(p) + H(p'))` to support Lemma 2
   visually). Instead, we prove `h(1.8 m) ≥ 1.4 h(m)` for `m ∈ [0, 0.1]` directly
   (`binEntropy_nine_fifths_mul_ge`). The proof uses three ingredients:
   - the third-order Taylor bound `log(1 - y) ≤ -(y + y²/2 + y³/3) + y⁴/(1 - y)`;
   - `(1 - m) log(1 - m) ≥ -m`;
   - the numerical facts `(9/5)⁹ ≤ 200` and `log 2 < 0.6931471808`.

   With `m = (p + p')/2`, Lemma 2 follows from concavity, `p p' ≤ 0.05 (p + p')`, and the
   monotonicity of `h` on `[0, 1/2]`. The paper uses this monotonicity implicitly. The
   statement of Lemma 2 is unchanged. Its constant `1.4` is weaker than the values `1.45` and
   `1.496` quoted in the proof and in the caption of Figure 1, so these are consistent.

2. **Theorem 2 needs `F` to be nonempty.** The paper assumes only `F ≠ {∅}`, but its proof
   samples uniformly from `F`. For `n = 0` and `F = ∅`, the family is union-closed and
   `F ≠ {∅}`, yet there is no `i ∈ [n]`. We therefore add `F.Nonempty`, which the paper assumes
   implicitly. For `n ≥ 1` and `F = ∅` the conclusion holds trivially.

3. **Lemma 1 is stated in its succinct form.** The paper states Lemma 1 for random variables
   `C, X` and then restates it as an inequality about a probability vector `q` and numbers
   `p_c ∈ [0, 1]`. We formalize the succinct form (`key_lemma`). In the proof of Theorem 1,
   `condBinEnt_prod` identifies `H(X ∪ X' | C, C')` with the succinct expression. Here
   `C = A_{<i}` and `X = 1_{i ∈ A}`.

4. **Properties of conditional entropy.** Property 2, `H(X | Y) ≤ H(X | f(Y))`, is proved only
   for binary `X`, which is the only case used. The proof applies Jensen's inequality to the
   binary entropy on each fiber of `f`, rather than the data-processing inequality. The chain
   rule is obtained by telescoping the entropies of the prefixes `A_{<k}` (`prefixSet k`).
   Each step uses the binary chain rule `H(A_{<i}, A_i) = H(A_{<i}) + H(A_i | A_{<i})`.

No errors were found in the paper's statements or constants.

All declarations are `sorry`-free and depend only on the standard Lean axioms (`propext`,
`Classical.choice`, `Quot.sound`).
