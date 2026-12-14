# Formalization of `arXiv:2203.16713v2`: *Wordle is NP-hard*

> This formalization is of v2 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Standalone Lean 4 formalization of the combinatorial, algorithmic, and structural-reduction
content of Daniel Lokshtanov and Bernardo Subercaseaux's *Wordle is NP-hard*
(`arXiv:2203.16713v2`). It covers:

- **The game & Algorithm 1 (`alg:wordle`).** The iterative marking procedure (green, yellow, gray),
  the decision problem `Wordle` (`CanWin`, `IsWordleYes`), and the recursive solver `algWordle`
  with its correctness proof (`alg_wordle_correct`) and game-tree work bound (`lemma_2`).
- **Theorem 1 (`thm:1`), the reduction from `Almost Set Cover`.** Lemma 1 (`Set Cover` reduces to
  `Almost Set Cover`) and the backward direction of the reduction. The forward direction is false,
  and the counterexample is checked. A repaired reduction (one extra marker position) is proved
  correct in both directions, together with explicit output-size and parameter bounds for
  `redLemma1` and `redThm1`.
- **Theorem 2 (`thm:2`), the reduction from `Dominating Set` with `k = 5`.** For a `4`-regular
  graph `G`, both bounds `γ(G) ≤ W(D_G) ≤ γ(G) + 4` are proved, together with `m`-copy
  amplification (`domNum (copyGraph m G) = m * domNum G`, exact `5`-copy recovery
  `W(D_{5G}) / 5 = γ(G)`, and pure multiplicative `1 + 1/390` gap transfer `cor_inapprox_390`).
- **Lemma 3 (`lemma:3`) & Theorem 3 (`thm:3`).** Over an alphabet of size `σ ≥ 1`, the guesser
  can always win within `σ` guesses, giving the `(|D|^2 + 1)^σ` game-tree work bound for
  constant alphabet `σ`.

## Source & Attribution

- **Title**: *Wordle is NP-hard*
- **Author(s)**: Daniel Lokshtanov, Bernardo Subercaseaux
- **Copyright**: Copyright © 2022 the author(s) (retained under CC BY 4.0).
- **Source**: <https://arxiv.org/abs/2203.16713v2> (`arXiv:2203.16713v2`)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0)
  (<https://creativecommons.org/licenses/by/4.0/>, legal code:
  <https://creativecommons.org/licenses/by/4.0/legalcode>)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of
  CC BY 4.0; see <https://creativecommons.org/licenses/by/4.0/legalcode>).
- **Modifications / Adaptation Notice**: These Lean 4 modules and this `README.md` are an
  AI-generated mathematical formalization adapted from the source preprint. They include a
  counterexample and a statement repair, which are documented below under Formalization Notes.
  No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

This is a **partial** formalization of Lokshtanov–Subercaseaux (`arXiv:2203.16713v2`):
- **Included:**
  - **Game model & Algorithm 1 (`alg:wordle`):** `mark`, `CanWin`, `IsWordleYes`, `algWordle`, and `alg_wordle_correct`.
  - **Lemma 1 (`lem:1`) & Theorem 1 (`thm:1`):** `lemma_1`, `thm_1_counterexample`, `thm_1_repaired`, `setCover_iff_wordle_repaired`, and explicit output-size / parameter bounds for `redLemma1` and `redThm1` (`lemma_1_fpt_reduction`, `thm_1_fpt_reduction`).
  - **Theorem 2 (`thm:2`) & `1 + 1/390` gap transfer:** `wordleNum`, `domNum`, assembled sandwich `thm_2_sandwich` (`γ(G) ≤ W(D_G) ≤ γ(G) + 4`), dictionary size bound `dictG_card_le`, `m`-copy amplification (`copyGraph`, `domNum_copy`), 5-copy exact recovery `thm_2_exact_domNum` (`W(D_{5G}) / 5 = γ(G)`), and pure multiplicative gap transfer (`cor_inapprox`, `cor_inapprox_390`).
  - **Lemma 2 (`lemma:2`), Lemma 3 (`lemma:3`), & Theorem 3 (`thm:3`):** `gameTreeWork_le` & `lemma_2` (`(|D|^2 + 1)^c` bound for `ℓ ≤ c`), `lemma_3`, and `thm_3` (`solveWordleConstAlpha` & `(|D|^2 + 1)^σ` bound for constant alphabet `σ`).
- **Omitted:**
  - Formal Turing-machine / polynomial-time / FPT-time computability of the reduction maps and `algWordle`/`solveWordleConstAlpha`, as well as formal `NP`-hardness, `W[2]`-hardness, and `(1 + 1/390)`-inapproximability complexity-class statements (the formalization proves the underlying combinatorial equivalences, output-size/parameter bounds, game-tree work bounds, and multiplicative gap transfer).

Two conventions apply throughout:

- Words of length `k` over an alphabet `α` are functions `Fin k → α`; indices start at `0`.
- `CanWin D C ℓ` says that a guesser who may guess any word of `D`, and knows that the secret lies
  in `C`, can guarantee to guess the secret within `ℓ` guesses. After a wrong guess `g` the
  candidates are the words of `C` that would have received the same marking as the secret. The
  instance `(D, ℓ)` is positive iff `CanWin D D ℓ` (`IsWordleYes`).

## Main Results

| Source Result | Lean Declaration |
| :--- | :--- |
| Marking procedure (§1) | `Papers.arxiv_2203_16713.mark` |
| Green marks | `Papers.arxiv_2203_16713.mark_eq_green_iff` |
| Problem `Wordle` (§2) | `Papers.arxiv_2203_16713.CanWin`, `Papers.arxiv_2203_16713.IsWordleYes` |
| `Almost Set Cover`, `Set Cover` | `Papers.arxiv_2203_16713.AlmostSetCover`, `Papers.arxiv_2203_16713.SetCover` |
| Lemma 1 (`lem:1`), the reduction | `Papers.arxiv_2203_16713.lemma_1` |
| Theorem 1 (`thm:1`), the dictionary `D_F` | `Papers.arxiv_2203_16713.dictF` |
| Theorem 1, backward direction | `Papers.arxiv_2203_16713.thm_1_backward` |
| Theorem 1, forward direction: counterexample | `Papers.arxiv_2203_16713.thm_1_counterexample` |
| Theorem 1, repaired reduction | `Papers.arxiv_2203_16713.dictF'`, `Papers.arxiv_2203_16713.thm_1_repaired` |
| Composed Theorem 1 & Lemma 1 + output-size/parameter bounds | `Papers.arxiv_2203_16713.setCover_iff_wordle_repaired`, `Papers.arxiv_2203_16713.lemma_1_fpt_reduction`, `Papers.arxiv_2203_16713.thm_1_fpt_reduction` |
| Theorem 2 (`thm:2`), the dictionary `D_G` | `Papers.arxiv_2203_16713.dictG`, `Papers.arxiv_2203_16713.dictG_card_le` |
| Theorem 2, `γ(G) ≤ W(D_G) ≤ γ(G) + 4` | `Papers.arxiv_2203_16713.thm_2_lower`, `Papers.arxiv_2203_16713.thm_2_upper`, `Papers.arxiv_2203_16713.thm_2_sandwich` |
| Theorem 2, `m`-copy amplification & 5-copy exact recovery (`k = 5`) | `Papers.arxiv_2203_16713.copyGraph`, `Papers.arxiv_2203_16713.domNum_copy`, `Papers.arxiv_2203_16713.thm_2_exact_domNum` |
| Corollary, `1 + 1/390` multiplicative gap transfer | `Papers.arxiv_2203_16713.cor_inapprox`, `Papers.arxiv_2203_16713.cor_inapprox_390` |
| Algorithm 1 (`alg:wordle`) | `Papers.arxiv_2203_16713.algWordle`, `Papers.arxiv_2203_16713.alg_wordle_correct` |
| Lemma 2 (`lemma:2`) | `Papers.arxiv_2203_16713.gameTreeWork_le`, `Papers.arxiv_2203_16713.lemma_2` |
| Lemma 3 (`lemma:3`) | `Papers.arxiv_2203_16713.lemma_3` |
| Lemma 3, the case `σ = 0` | `Papers.arxiv_2203_16713.lemma_3_degenerate` |
| Theorem 3 (`thm:3`) | `Papers.arxiv_2203_16713.solveWordleConstAlpha`, `Papers.arxiv_2203_16713.thm_3` |

Supporting results:

- `canWin_of_list`: a fixed list of guesses that isolates every secret.
- `exists_touch_of_canWin`: the adversary argument that is shared by the lower bounds.
- `mark_eq_of_single`: the marking when only one letter of the secret interacts with the guess.

Non-vacuity witnesses are in `Papers/arxiv_2203_16713/NonVacuity.lean`, together with
`mark_example` (`Game.lean`) and `thm_1_backward_example` (`Reduction.lean`).

## Formalization Notes

1. **Theorem 1: the forward direction of the reduction is false.** The paper claims that
   `(F, c) ∈ Almost Set Cover` iff `(D_F, c + 1) ∈ Wordle`. A counterexample is
   `F = {{0, 1}, {0}}` with `c = 1`:
   - the single set `{0, 1}` covers the universe, so `(F, 1)` is a positive instance;
   - `D_F` consists of the four words `1 s₀`, `s₁ 1`, `11` and `1⊥`;
   - the guesser cannot guarantee a win within `2` guesses (`thm_1_counterexample`, checked by
     exhaustive search with `decide`). For example, after the guess `11` the secrets `1 s₀` and
     `1⊥` both receive the marking (green, gray).

   The proof shows that a set-word secret `w_{S'}` is the only word left feasible after a guess
   `w_S`. Its case analysis pins down position `i` only in cases 1 and 4, where the letter of
   `w_S` is green. In cases 2 and 3 it only excludes one letter, and element-words, whose
   letters `s_u` never occur in a set-word, are not excluded. In the example, position `0` falls
   in case 1 and position `1` in case 2, so `1 s₀` stays feasible.

   **Repair.** Prefix every word with one marker position: set-words start with a new letter
   `⋆`, and the element-word `w_u` starts with `s_u` (`dictF'`). A set-word guess then marks
   the marker of every element-word gray. For `c ≥ 1`, which the paper's definition of
   `Almost Set Cover` assumes, `(F, c) ∈ Almost Set Cover` iff `(D'_F, c + 1) ∈ Wordle`
   (`thm_1_repaired`). The reduction maps `redLemma1` and `redThm1` together with their
   decision equivalences, polynomial output-size bounds, and parameter bounds are formalized in
   `Complexity.lean` (`lemma_1_fpt_reduction`, `thm_1_fpt_reduction`), while formal
   polynomial-time/FPT-time computability and `NP`-/`W[2]`-hardness are out of scope.

   The backward direction of the original reduction is correct (`thm_1_backward`). Our proof
   uses an adversary argument (`exists_touch_of_canWin`): after any guess, all element-words of
   elements it does not touch receive the same all-gray-but-one marking.

2. **Marking rule.** The marking follows the paper's iterative procedure literally. For
   `i = 0, …, k - 1`, `w[i]` marks `p[i]` green if `w[i] = p[i]`. Otherwise it marks the first
   unmarked `p[j]` with `p[j] = w[i]` yellow. A letter that an earlier index marked yellow can
   later be overwritten by green. In the official game greens are assigned first, so the two
   rules can differ on repeated letters. The results here use only these facts:
   - `p[j]` is green iff `p[j] = w[j]` (`mark_eq_green_iff`);
   - a yellow letter occurs in `w` (`exists_eq_of_mark_eq_yellow`);
   - the markings in the two special situations `mark_eq_of_single` and
     `mark_eq_yellow_of_first`.

   With the greens-first rule the counterexample of note 1 still applies.

3. **Feasibility versus consistency.** The paper defines feasible words through four syntactic
   conditions on the markings received so far. We define winning strategies through consistency
   instead: a candidate remains if it would have produced exactly the observed markings. This is
   the exact information available to the guesser. With it, `CanWin` captures "can guarantee to
   discover the secret word within `ℓ` guesses" without depending on how feasibility is
   approximated. Lemma 3 is proved for the strategy "always guess a consistent candidate"
   (`canWin_of_card_image_le`).

4. **Theorem 2.** The paper builds `w_v` from `v` and its four neighbours in an unspecified
   order. Here the order is a parameter `nb` with `IsNbEnum G nb`, and every `4`-regular graph
   admits one (`exists_isNbEnum`). The two bounds are stated with explicit witnesses:
   - a win within `ℓ` guesses yields a dominating set of size `≤ ℓ`;
   - a dominating set `S` yields a win within `|S| + 4` guesses.

   Together they give `γ(G) ∈ [W(D_G) - 4, W(D_G)]`. Note that in the upper-bound proof for a
   secret `w'_u` with `u ∉ S`, the paper claims that a green mark at `u` in `w_{v*}` (`v* ~ u`)
   leaves `w'_u` as the unique candidate (winning in `d + 1` guesses); however, any other neighbour
   `y ∈ N(u) \ {v*}` whose neighbour enumeration places `u` at the same index also remains
   consistent. Bounding those candidates by `4` (`mem_candidates_of_mark_wordC`) still yields the
   claimed `|S| + 4` bound.

5. **Lemma 3 needs `σ ≥ 1`.** Over the empty alphabet with `k = 0`, the dictionary `{ε}` needs
   one guess, not `σ = 0` (`lemma_3_degenerate`).
