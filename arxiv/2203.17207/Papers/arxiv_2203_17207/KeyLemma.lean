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

public import Papers.arxiv_2203_17207.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Analysis.Convex.SpecificFunctions.Basic
import Mathlib.Data.Fintype.Powerset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Minimum fragments and the key lemma

Section 2.1 of Park–Pham, *A Proof of the Kahn–Kalai Conjecture* (`main.tex:203–278`).

Let `H` be a hypergraph on a finite set `X`. Given `S ∈ H` and `W ⊆ X`, a *minimum
`(S, W)`-fragment* is a set `T = S' \ W` of smallest size with `S' ∈ H` and `S' ⊆ W ∪ S`. Ties
are broken by an arbitrary rule `frag` (`IsFragmentRule H frag`). For a size parameter `ℓ`,

- `bigEdges H frag ℓ W = 𝒢(W) = {S ∈ H : t(S, W) ≥ 0.9 ℓ}`,
- `fragCover H frag ℓ W = 𝒰(W) = {T(S, W) : S ∈ 𝒢(W)}`, a cover of `𝒢(W)`,
- `nextHyp H frag ℓ W = ℋ'(W) = {T(S, W) : S ∈ H \ 𝒢(W)}`.

## Main declarations

- `IsMinFragment.subset_of_edge`: the crucial observation `T ⊆ Ŝ` (`T.in.S`).
- `card_fragPairs_le`: the specification steps; the number of pairs `(W, T(S, W))` with
  `|W| = w`, `|T| = m` is at most `2^ℓ · C(n, w + m)`.
- `choose_add_mul_pow_le`: `C(n, w + m) · w^m ≤ C(n, w) · n^m` (Step 1).
- `lemma_2_1`: **Lemma 2.1** (in the form `lem.alt`): for `L ≥ 2^30` and `w ≥ L p n`,
  `∑_{W ∈ (X choose w)} ∑_{U ∈ 𝒰(W)} p^{|U|} < C(n, w) L^{-0.8 ℓ}`.
- `card_isCover_fragCover_lt`: by Markov's inequality, if `H` is not `p`-small, then fewer than
  `2 C(n, w) L^{-0.8 ℓ}` sets `W` make `𝒰(W)` a cover of `H`.
-/

public section

open Finset

namespace Papers.arxiv_2203_17207

variable {X : Type*} [Fintype X] [DecidableEq X]

omit [Fintype X] in
/-- `T` is an `(S, W)`-fragment of `H`: `T = S' \ W` for some `S' ∈ H` with `S' ⊆ W ∪ S`. -/
def IsFragment (H : Finset (Finset X)) (S W T : Finset X) : Prop :=
  ∃ S' ∈ H, S' ⊆ W ∪ S ∧ T = S' \ W

omit [Fintype X] in
/-- `T` is a *minimum `(S, W)`-fragment* of `H`: a fragment of the smallest size. -/
def IsMinFragment (H : Finset (Finset X)) (S W T : Finset X) : Prop :=
  IsFragment H S W T ∧ ∀ T', IsFragment H S W T' → #T ≤ #T'

omit [Fintype X] in
/-- A tie-breaking rule: `frag S W` is a minimum `(S, W)`-fragment for every `S ∈ H`. -/
def IsFragmentRule (H : Finset (Finset X)) (frag : Finset X → Finset X → Finset X) : Prop :=
  ∀ S ∈ H, ∀ W, IsMinFragment H S W (frag S W)

omit [Fintype X] in
theorem isFragment_iff {H : Finset (Finset X)} {S W T : Finset X} :
    IsFragment H S W T ↔ ∃ S' ∈ H, S' ⊆ W ∪ S ∧ T = S' \ W := Iff.rfl

omit [Fintype X] in
theorem isMinFragment_iff {H : Finset (Finset X)} {S W T : Finset X} :
    IsMinFragment H S W T ↔ IsFragment H S W T ∧ ∀ T', IsFragment H S W T' → #T ≤ #T' :=
  Iff.rfl

omit [Fintype X] in
theorem isFragmentRule_iff {H : Finset (Finset X)} {frag : Finset X → Finset X → Finset X} :
    IsFragmentRule H frag ↔ ∀ S ∈ H, ∀ W, IsMinFragment H S W (frag S W) := Iff.rfl

omit [Fintype X] in
/-- Minimum fragments exist: `S` itself witnesses that some `S' ⊆ W ∪ S` lies in `H`. -/
theorem exists_isMinFragment {H : Finset (Finset X)} {S : Finset X} (hS : S ∈ H)
    (W : Finset X) : ∃ T, IsMinFragment H S W T := by
  set C := ({S' ∈ H | S' ⊆ W ∪ S}).image (· \ W)
  have hC : C.Nonempty :=
    ⟨S \ W, mem_image.mpr ⟨S, mem_filter.mpr ⟨hS, subset_union_right⟩, rfl⟩⟩
  obtain ⟨T, hT, hmin⟩ := C.exists_min_image card hC
  refine ⟨T, ?_, fun T' hT' ↦ hmin T' ?_⟩
  · obtain ⟨S', hS', rfl⟩ := mem_image.mp hT
    rw [mem_filter] at hS'
    exact ⟨S', hS'.1, hS'.2, rfl⟩
  · obtain ⟨S', hS'H, hsub, rfl⟩ := hT'
    exact mem_image.mpr ⟨S', mem_filter.mpr ⟨hS'H, hsub⟩, rfl⟩

omit [Fintype X] in
/-- A canonical (choice-based) tie-breaking rule. -/
noncomputable def minFrag (H : Finset (Finset X)) (S W : Finset X) : Finset X :=
  if h : S ∈ H then (exists_isMinFragment h W).choose else ∅

omit [Fintype X] in
theorem isFragmentRule_minFrag (H : Finset (Finset X)) : IsFragmentRule H (minFrag H) := by
  intro S hS W
  simp only [minFrag, hS, ↓reduceDIte]
  exact (exists_isMinFragment hS W).choose_spec

section MinFragment

omit [Fintype X]

variable {H : Finset (Finset X)} {S W T : Finset X}

/-- A minimum `(S, W)`-fragment is a subset of `S`. -/
theorem IsMinFragment.subset (h : IsMinFragment H S W T) : T ⊆ S := by
  obtain ⟨⟨S', -, hS', rfl⟩, -⟩ := h
  intro x hx
  rw [mem_sdiff] at hx
  rcases mem_union.mp (hS' hx.1) with h | h
  · exact absurd h hx.2
  · exact h

theorem IsMinFragment.disjoint (h : IsMinFragment H S W T) : Disjoint W T := by
  obtain ⟨⟨S', -, -, rfl⟩, -⟩ := h
  exact disjoint_sdiff

/-- `W ∪ T` contains an edge of `H`. -/
theorem IsMinFragment.exists_edge (h : IsMinFragment H S W T) : ∃ S' ∈ H, S' ⊆ W ∪ T := by
  obtain ⟨⟨S', hS'H, -, rfl⟩, -⟩ := h
  exact ⟨S', hS'H, by rw [union_sdiff_self_eq_union]; exact subset_union_right⟩

/-- **`T.in.S`.** If `T` is a minimum `(S, W)`-fragment and `Ŝ ∈ H` lies in `W ∪ T`, then
`T ⊆ Ŝ`. -/
theorem IsMinFragment.subset_of_edge (h : IsMinFragment H S W T) {S₀ : Finset X}
    (hS₀ : S₀ ∈ H) (hsub : S₀ ⊆ W ∪ T) : T ⊆ S₀ := by
  have hfr : IsFragment H S W (S₀ \ W) :=
    ⟨S₀, hS₀, hsub.trans (union_subset_union subset_rfl h.subset), rfl⟩
  have hsd : S₀ \ W ⊆ T := by
    intro x hx
    rw [mem_sdiff] at hx
    rcases mem_union.mp (hsub hx.1) with h' | h'
    · exact absurd h' hx.2
    · exact h'
  rw [← eq_of_subset_of_card_le hsd (h.2 _ hfr)]
  exact sdiff_subset

end MinFragment

omit [Fintype X] in
/-- `𝒢(W) = {S ∈ H : t(S, W) ≥ 0.9 ℓ}`. -/
noncomputable def bigEdges (H : Finset (Finset X)) (frag : Finset X → Finset X → Finset X)
    (ℓ : ℝ) (W : Finset X) : Finset (Finset X) :=
  {S ∈ H | 0.9 * ℓ ≤ (#(frag S W) : ℝ)}

omit [Fintype X] in
/-- `𝒰(W) = {T(S, W) : S ∈ 𝒢(W)}`. -/
noncomputable def fragCover (H : Finset (Finset X)) (frag : Finset X → Finset X → Finset X)
    (ℓ : ℝ) (W : Finset X) : Finset (Finset X) :=
  (bigEdges H frag ℓ W).image (frag · W)

omit [Fintype X] in
/-- `ℋ'(W) = {T(S, W) : S ∈ H \ 𝒢(W)}` (`H'`). -/
noncomputable def nextHyp (H : Finset (Finset X)) (frag : Finset X → Finset X → Finset X)
    (ℓ : ℝ) (W : Finset X) : Finset (Finset X) :=
  (H \ bigEdges H frag ℓ W).image (frag · W)

section Cover

omit [Fintype X]

variable {H : Finset (Finset X)} {frag : Finset X → Finset X → Finset X} {ℓ : ℝ}
  {W : Finset X}

omit [DecidableEq X] in
theorem mem_bigEdges {S : Finset X} :
    S ∈ bigEdges H frag ℓ W ↔ S ∈ H ∧ 0.9 * ℓ ≤ (#(frag S W) : ℝ) := by
  rw [bigEdges, mem_filter]

theorem mem_fragCover {T : Finset X} :
    T ∈ fragCover H frag ℓ W ↔ ∃ S ∈ H, 0.9 * ℓ ≤ (#(frag S W) : ℝ) ∧ frag S W = T := by
  simp only [fragCover, mem_image, mem_bigEdges, and_assoc]

theorem mem_nextHyp {T : Finset X} :
    T ∈ nextHyp H frag ℓ W ↔ ∃ S ∈ H, (#(frag S W) : ℝ) < 0.9 * ℓ ∧ frag S W = T := by
  simp only [nextHyp, mem_image, mem_sdiff, mem_bigEdges, not_and, not_le, and_assoc]
  constructor
  · rintro ⟨S, hS, h, rfl⟩
    exact ⟨S, hS, h hS, rfl⟩
  · rintro ⟨S, hS, h, rfl⟩
    exact ⟨S, hS, fun _ ↦ h, rfl⟩

/-- `𝒰(W)` covers `𝒢(W)`. -/
theorem isCover_fragCover [Fintype X] (hrule : IsFragmentRule H frag) :
    IsCover (fragCover H frag ℓ W) (bigEdges H frag ℓ W) := by
  rw [isCover_iff]
  intro S hS
  obtain ⟨hSH, hbig⟩ := mem_bigEdges.mp hS
  exact ⟨frag S W, mem_fragCover.mpr ⟨S, hSH, hbig, rfl⟩, (hrule S hSH W).subset⟩

/-- **`reduction`/`cover`.** `ℋ'(W)` covers `H \ 𝒢(W)`. -/
theorem isCover_nextHyp [Fintype X] (hrule : IsFragmentRule H frag) :
    IsCover (nextHyp H frag ℓ W) (H \ bigEdges H frag ℓ W) := by
  rw [isCover_iff]
  intro S hS
  have hSH := (mem_sdiff.mp hS).1
  exact ⟨frag S W, mem_image.mpr ⟨S, hS, rfl⟩, (hrule S hSH W).subset⟩

/-- Every edge of `H` is covered by `𝒰(W) ∪ ℋ'(W)`. -/
theorem isCover_fragCover_union_nextHyp [Fintype X] (hrule : IsFragmentRule H frag) :
    IsCover (fragCover H frag ℓ W ∪ nextHyp H frag ℓ W) H := by
  rw [isCover_iff]
  intro S hS
  by_cases hbig : 0.9 * ℓ ≤ (#(frag S W) : ℝ)
  · exact ⟨frag S W, mem_union_left _ (mem_fragCover.mpr ⟨S, hS, hbig, rfl⟩),
      (hrule S hS W).subset⟩
  · exact ⟨frag S W, mem_union_right _ (mem_nextHyp.mpr ⟨S, hS, not_le.mp hbig, rfl⟩),
      (hrule S hS W).subset⟩

/-- **`small`.** The edges of `ℋ'(W)` have size less than `0.9 ℓ`. -/
theorem card_lt_of_mem_nextHyp {T : Finset X} (hT : T ∈ nextHyp H frag ℓ W) :
    (#T : ℝ) < 0.9 * ℓ := by
  obtain ⟨S, -, h, rfl⟩ := mem_nextHyp.mp hT
  exact h

/-- **`capture`, one step.** Every edge `T` of `ℋ'(W)` has `W ∪ T ⊇ S'` for some `S' ∈ H`. -/
theorem exists_edge_of_mem_nextHyp (hrule : IsFragmentRule H frag) {T : Finset X}
    (hT : T ∈ nextHyp H frag ℓ W) : ∃ S' ∈ H, S' ⊆ W ∪ T := by
  obtain ⟨S, hS, -, rfl⟩ := mem_nextHyp.mp hT
  exact (hrule S hS W).exists_edge

end Cover

/-- **Step 1.** `C(n, w + m) · w^m ≤ C(n, w) · n^m`, i.e.
`C(n, w + m) ≤ C(n, w) (n / w)^m`. -/
theorem choose_add_mul_pow_le (n w m : ℕ) : n.choose (w + m) * w ^ m ≤ n.choose w * n ^ m := by
  induction m with
  | zero => simp
  | succ m ih =>
    have h := Nat.choose_succ_right_eq n (w + m)
    calc n.choose (w + (m + 1)) * w ^ (m + 1) = n.choose (w + m + 1) * w * w ^ m := by
          rw [← add_assoc, pow_succ]; ring
      _ ≤ n.choose (w + m + 1) * (w + m + 1) * w ^ m := by gcongr; omega
      _ = n.choose (w + m) * (n - (w + m)) * w ^ m := by rw [h]
      _ ≤ n.choose (w + m) * n * w ^ m := by gcongr; omega
      _ = n.choose (w + m) * w ^ m * n := by ring
      _ ≤ n.choose w * n ^ m * n := by gcongr
      _ = n.choose w * n ^ (m + 1) := by ring

omit [Fintype X] in
/-- An edge `Ŝ ⊆ Z` of `H` chosen as a function of `Z` alone (`∅` if there is none). -/
noncomputable def hatS (H : Finset (Finset X)) (Z : Finset X) : Finset X :=
  if h : ∃ S ∈ H, S ⊆ Z then h.choose else ∅

omit [Fintype X] in
theorem hatS_spec {H : Finset (Finset X)} {Z : Finset X} (h : ∃ S ∈ H, S ⊆ Z) :
    hatS H Z ∈ H ∧ hatS H Z ⊆ Z := by
  simp only [hatS, h, ↓reduceDIte]
  exact h.choose_spec

omit [Fintype X] in
theorem card_hatS_le (H : Finset (Finset X)) (Z : Finset X) : #(hatS H Z) ≤ H.sup card := by
  by_cases h : ∃ S ∈ H, S ⊆ Z
  · exact le_sup (f := card) (hatS_spec h).1
  · simp only [hatS, h, ↓reduceDIte, card_empty]
    exact Nat.zero_le _

/-- The pairs `(W, T(S, W))` with `|W| = w`, `S ∈ H` and `|T(S, W)| = m` (`TSW`). -/
noncomputable def fragPairs (H : Finset (Finset X)) (frag : Finset X → Finset X → Finset X)
    (w m : ℕ) : Finset (Finset X × Finset X) :=
  (powersetCard w univ).biUnion fun W ↦ ({T ∈ H.image (frag · W) | #T = m}).image (W, ·)

theorem mem_fragPairs {H : Finset (Finset X)} {frag : Finset X → Finset X → Finset X}
    {w m : ℕ} {x : Finset X × Finset X} :
    x ∈ fragPairs H frag w m ↔ #x.1 = w ∧ #x.2 = m ∧ ∃ S ∈ H, frag S x.1 = x.2 := by
  obtain ⟨W, T⟩ := x
  simp only [fragPairs, mem_biUnion, mem_powersetCard, subset_univ, true_and, mem_image,
    mem_filter, Prod.mk.injEq]
  constructor
  · rintro ⟨W', hW', T', ⟨⟨S, hS, rfl⟩, hm⟩, rfl, rfl⟩
    exact ⟨hW', hm, S, hS, rfl⟩
  · rintro ⟨hW, hm, S, hS, rfl⟩
    exact ⟨W, hW, frag S W, ⟨⟨S, hS, rfl⟩, hm⟩, rfl, rfl⟩

/-- **Specification steps (Steps 1 and 2).** The pairs `(W, T(S, W))` with `|W| = w` and
`|T(S, W)| = m` number at most `2^{max |S|} · C(n, w + m)`: the map `(W, T) ↦ (W ∪ T, T)` is
injective and `T ⊆ Ŝ(W ∪ T)`. -/
theorem card_fragPairs_le {H : Finset (Finset X)} {frag : Finset X → Finset X → Finset X}
    (hrule : IsFragmentRule H frag) (w m : ℕ) :
    #(fragPairs H frag w m) ≤ 2 ^ (H.sup card) * (Fintype.card X).choose (w + m) := by
  set tgt := (powersetCard (w + m) (univ : Finset X)).biUnion
    fun Z ↦ (hatS H Z).powerset.image (Z, ·)
  have h1 : #(fragPairs H frag w m) ≤ #tgt := by
    refine card_le_card_of_injOn (fun x ↦ (x.1 ∪ x.2, x.2)) ?_ ?_
    · rintro ⟨W, T⟩ hx
      rw [mem_coe] at hx
      obtain ⟨hW, hm, S, hS, hT⟩ := mem_fragPairs.mp hx
      simp only at hW hm hT
      subst hT
      have hmin := hrule S hS W
      have hspec := hatS_spec hmin.exists_edge
      rw [mem_coe, mem_biUnion]
      refine ⟨W ∪ frag S W, ?_, mem_image.mpr ⟨frag S W, ?_, rfl⟩⟩
      · rw [mem_powersetCard]
        exact ⟨subset_univ _, by rw [card_union_of_disjoint hmin.disjoint, hW, hm]⟩
      · exact mem_powerset.mpr (hmin.subset_of_edge hspec.1 hspec.2)
    · rintro ⟨W, T⟩ hx ⟨W', T'⟩ hx' h
      rw [mem_coe] at hx hx'
      obtain ⟨-, -, S, hS, hT⟩ := mem_fragPairs.mp hx
      obtain ⟨-, -, S', hS', hT'⟩ := mem_fragPairs.mp hx'
      simp only [Prod.mk.injEq] at h hT hT' ⊢
      obtain ⟨hu, rfl⟩ := h
      have hd := hT ▸ (hrule S hS W).disjoint
      have hd' := hT' ▸ (hrule S' hS' W').disjoint
      refine ⟨?_, rfl⟩
      rw [← union_sdiff_cancel_right hd, hu, union_sdiff_cancel_right hd']
  have h2 : #tgt ≤ 2 ^ (H.sup card) * (Fintype.card X).choose (w + m) := by
    refine card_biUnion_le.trans ?_
    calc ∑ Z ∈ powersetCard (w + m) (univ : Finset X), #((hatS H Z).powerset.image (Z, ·))
        ≤ ∑ _Z ∈ powersetCard (w + m) (univ : Finset X), 2 ^ (H.sup card) :=
          sum_le_sum fun Z _ ↦ card_image_le.trans (by
            rw [card_powerset]
            exact Nat.pow_le_pow_right two_pos (card_hatS_le H Z))
      _ = 2 ^ (H.sup card) * (Fintype.card X).choose (w + m) := by
          rw [sum_const, card_powersetCard, card_univ, smul_eq_mul, mul_comm]
  exact h1.trans h2

/-- **The specification bound.** Grouping the fragments by their size `m`,
`∑_W ∑_{U ∈ 𝒰(W)} p^{|U|} ≤ ∑_{0.9 ℓ ≤ m ≤ max |S|} p^m · 2^{max |S|} · C(n, w + m)`. -/
theorem sum_cost_fragCover_le {H : Finset (Finset X)} {frag : Finset X → Finset X → Finset X}
    (hrule : IsFragmentRule H frag) (ℓ : ℝ) {p : ℝ} (hp : 0 ≤ p) (w : ℕ) :
    ∑ W ∈ powersetCard w (univ : Finset X), cost p (fragCover H frag ℓ W) ≤
      ∑ m ∈ (range (H.sup card + 1)).filter (fun m : ℕ ↦ 0.9 * ℓ ≤ (m : ℝ)),
        p ^ m * (2 ^ (H.sup card) * ((Fintype.card X).choose (w + m) : ℝ)) := by
  set R := (range (H.sup card + 1)).filter fun m : ℕ ↦ 0.9 * ℓ ≤ (m : ℝ)
  set b : Finset X → ℕ → ℕ := fun W m ↦ #({T ∈ H.image (frag · W) | #T = m})
  have hA : ∀ W, cost p (fragCover H frag ℓ W) ≤ ∑ m ∈ R, p ^ m * b W m := by
    intro W
    have hmaps : ∀ T ∈ fragCover H frag ℓ W, #T ∈ R := by
      intro T hT
      obtain ⟨S, hS, hbig, rfl⟩ := mem_fragCover.mp hT
      refine mem_filter.mpr ⟨mem_range.mpr (Nat.lt_succ_of_le ?_), hbig⟩
      exact (card_le_card (hrule S hS W).subset).trans (le_sup (f := card) hS)
    rw [cost_def, ← sum_fiberwise_of_maps_to hmaps]
    refine sum_le_sum fun m _ ↦ ?_
    rw [sum_congr rfl fun T hT ↦ by rw [(mem_filter.mp hT).2], sum_const, nsmul_eq_mul,
      mul_comm]
    gcongr
    refine card_le_card (filter_subset_filter _ (image_subset_image ?_))
    exact filter_subset _ _
  have hB : ∀ m, ∑ W ∈ powersetCard w (univ : Finset X), b W m = #(fragPairs H frag w m) := by
    intro m
    rw [fragPairs, card_biUnion]
    · refine sum_congr rfl fun W _ ↦ ?_
      rw [card_image_of_injective _ (Prod.mk_right_injective W)]
    · intro W _ W' _ hne
      simp only [Function.onFun]
      rw [disjoint_left]
      intro x hx hx'
      obtain ⟨T, -, rfl⟩ := mem_image.mp hx
      obtain ⟨T', -, h⟩ := mem_image.mp hx'
      exact hne (Prod.mk.inj h).1.symm
  calc ∑ W ∈ powersetCard w (univ : Finset X), cost p (fragCover H frag ℓ W)
      ≤ ∑ W ∈ powersetCard w (univ : Finset X), ∑ m ∈ R, p ^ m * b W m := sum_le_sum fun W _ ↦ hA W
    _ = ∑ m ∈ R, p ^ m * #(fragPairs H frag w m) := by
        rw [sum_comm]
        refine sum_congr rfl fun m _ ↦ ?_
        rw [← mul_sum, ← hB m, Nat.cast_sum]
    _ ≤ ∑ m ∈ R, p ^ m * (2 ^ (H.sup card) * ((Fintype.card X).choose (w + m) : ℝ)) := by
        refine sum_le_sum fun m _ ↦ ?_
        gcongr
        exact_mod_cast card_fragPairs_le hrule w m

/-- **Step 1, real form.** If `L p n ≤ w` and `m ≥ 1`, then `p^m C(n, w + m) ≤ C(n, w) L^{-m}`. -/
theorem pow_mul_choose_le {n w m : ℕ} {L p : ℝ} (hL : 0 < L) (hp : 0 ≤ p)
    (hw : L * p * n ≤ w) (hm : 0 < m) :
    p ^ m * (n.choose (w + m) : ℝ) ≤ n.choose w * L⁻¹ ^ m := by
  have hR : 0 ≤ (n.choose w : ℝ) * L⁻¹ ^ m := by positivity
  rcases Nat.eq_zero_or_pos w with rfl | hw0
  · have hpn : p * n = 0 := by
      have : L * (p * n) ≤ 0 := by simpa [mul_assoc] using hw
      have h0 : 0 ≤ p * n := by positivity
      nlinarith
    rcases mul_eq_zero.mp hpn with hp0 | hn0
    · rw [hp0, zero_pow hm.ne', zero_mul]; exact hR
    · have hn : n = 0 := by exact_mod_cast hn0
      subst hn
      rw [zero_add, Nat.choose_eq_zero_of_lt hm, Nat.cast_zero, mul_zero]; exact hR
  · have hwpos : (0 : ℝ) < (w : ℝ) ^ m := by positivity
    have hpn : p * n ≤ L⁻¹ * w := by
      have he : p * n = L⁻¹ * (L * p * n) := by field_simp
      rw [he]
      exact mul_le_mul_of_nonneg_left hw (inv_nonneg.mpr hL.le)
    have hcast : (n.choose (w + m) : ℝ) * (w : ℝ) ^ m ≤ n.choose w * (n : ℝ) ^ m := by
      exact_mod_cast choose_add_mul_pow_le n w m
    refine le_of_mul_le_mul_right ?_ hwpos
    calc p ^ m * (n.choose (w + m) : ℝ) * (w : ℝ) ^ m
        = p ^ m * ((n.choose (w + m) : ℝ) * (w : ℝ) ^ m) := by ring
      _ ≤ p ^ m * (n.choose w * (n : ℝ) ^ m) := by gcongr
      _ = n.choose w * (p * n) ^ m := by ring
      _ ≤ n.choose w * (L⁻¹ * w) ^ m := by gcongr
      _ = n.choose w * L⁻¹ ^ m * (w : ℝ) ^ m := by ring

/-- **Lemma 2.1** (`lem3.1`, in the equivalent form `lem.alt`). Let `ℓ ≥ 1`, let `H` be an
`ℓ`-bounded hypergraph on `X` with `|X| = n`, let `L ≥ 2^30`, `p ≥ 0`, and let `w ≤ n` with
`w ≥ L p n`. Then for every tie-breaking rule,
`∑_{W ∈ (X choose w)} ∑_{U ∈ 𝒰(W)} p^{|U|} < C(n, w) · L^{-0.8 ℓ}`. -/
theorem lemma_2_1 {H : Finset (Finset X)} {frag : Finset X → Finset X → Finset X}
    (hrule : IsFragmentRule H frag) {ℓ L p : ℝ} (hℓ : 1 ≤ ℓ) (hH : IsBounded ℓ H)
    (hL : 2 ^ 30 ≤ L) (hp : 0 ≤ p) {w : ℕ} (hw : L * p * Fintype.card X ≤ w)
    (hwn : w ≤ Fintype.card X) :
    ∑ W ∈ powersetCard w (univ : Finset X), cost p (fragCover H frag ℓ W) <
      (Fintype.card X).choose w * L ^ (-(0.8 : ℝ) * ℓ) := by
  set n := Fintype.card X
  set k := H.sup card
  set C : ℝ := (n.choose w : ℝ)
  set R := (range (k + 1)).filter fun m : ℕ ↦ 0.9 * ℓ ≤ (m : ℝ)
  have hL0 : 0 < L := lt_of_lt_of_le (by norm_num) hL
  have hL1 : 1 ≤ L := le_trans (by norm_num) hL
  have hC : 0 < C := Nat.cast_pos.mpr (Nat.choose_pos hwn)
  have hkℓ : (k : ℝ) ≤ ℓ := by
    have hk : k ≤ ⌊ℓ⌋₊ := Finset.sup_le fun S hS ↦ Nat.le_floor (isBounded_iff.mp hH S hS)
    exact (Nat.cast_le.mpr hk).trans (Nat.floor_le (by linarith))
  have h2k : (2 : ℝ) ^ k ≤ (2 : ℝ) ^ ℓ := by
    rw [← Real.rpow_natCast]
    exact Real.rpow_le_rpow_of_exponent_le (by norm_num) hkℓ
  have hterm : ∀ m ∈ R,
      p ^ m * (2 ^ k * (n.choose (w + m) : ℝ)) ≤ C * ((2 : ℝ) ^ ℓ * L ^ (-(0.9 : ℝ) * ℓ)) := by
    intro m hm
    have hm9 : 0.9 * ℓ ≤ (m : ℝ) := (mem_filter.mp hm).2
    have hm0 : 0 < m := by
      have : (0 : ℝ) < m := by linarith
      exact_mod_cast this
    have h1 := pow_mul_choose_le (n := n) hL0 hp hw hm0
    have h2 : L⁻¹ ^ m ≤ L ^ (-(0.9 : ℝ) * ℓ) := by
      rw [inv_pow, ← Real.rpow_natCast, ← Real.rpow_neg hL0.le]
      exact Real.rpow_le_rpow_of_exponent_le hL1 (by linarith)
    calc p ^ m * (2 ^ k * (n.choose (w + m) : ℝ)) = 2 ^ k * (p ^ m * n.choose (w + m)) := by
          ring
      _ ≤ 2 ^ ℓ * (C * L⁻¹ ^ m) := by gcongr
      _ ≤ 2 ^ ℓ * (C * L ^ (-(0.9 : ℝ) * ℓ)) := by gcongr
      _ = C * ((2 : ℝ) ^ ℓ * L ^ (-(0.9 : ℝ) * ℓ)) := by ring
  have hcardR : (#R : ℝ) ≤ 2 ^ ℓ := by
    have h1 : (#R : ℝ) ≤ k + 1 := by
      exact_mod_cast (card_filter_le _ _).trans (card_range _).le
    have h2 : 1 + ℓ * 1 ≤ (1 + 1 : ℝ) ^ ℓ := one_add_mul_self_le_rpow_one_add (by norm_num) hℓ
    norm_num at h2
    linarith
  have h8 : (8 : ℝ) ≤ L ^ (0.1 : ℝ) := by
    have : (2 : ℝ) ^ (30 : ℝ) = 2 ^ 30 := by norm_num
    calc (8 : ℝ) = ((2 : ℝ) ^ (30 : ℝ)) ^ (0.1 : ℝ) := by
          rw [← Real.rpow_mul (by norm_num)]; norm_num
      _ ≤ L ^ (0.1 : ℝ) := by
          rw [this]
          exact Real.rpow_le_rpow (by positivity) hL (by norm_num)
  have hfinal : (2 : ℝ) ^ ℓ * 2 ^ ℓ * L ^ (-(0.9 : ℝ) * ℓ) < L ^ (-(0.8 : ℝ) * ℓ) := by
    have hsplit : L ^ (-(0.8 : ℝ) * ℓ) = (L ^ (0.1 : ℝ)) ^ ℓ * L ^ (-(0.9 : ℝ) * ℓ) := by
      rw [← Real.rpow_mul hL0.le, ← Real.rpow_add hL0]
      ring_nf
    rw [hsplit, ← Real.mul_rpow (by norm_num) (by norm_num)]
    refine mul_lt_mul_of_pos_right ?_ (Real.rpow_pos_of_pos hL0 _)
    calc ((2 : ℝ) * 2) ^ ℓ < 8 ^ ℓ := Real.rpow_lt_rpow (by norm_num) (by norm_num) (by linarith)
      _ ≤ (L ^ (0.1 : ℝ)) ^ ℓ := Real.rpow_le_rpow (by norm_num) h8 (by linarith)
  calc ∑ W ∈ powersetCard w (univ : Finset X), cost p (fragCover H frag ℓ W)
      ≤ ∑ m ∈ R, p ^ m * (2 ^ k * (n.choose (w + m) : ℝ)) := sum_cost_fragCover_le hrule ℓ hp w
    _ ≤ ∑ _m ∈ R, C * ((2 : ℝ) ^ ℓ * L ^ (-(0.9 : ℝ) * ℓ)) := sum_le_sum hterm
    _ = (#R : ℝ) * (C * ((2 : ℝ) ^ ℓ * L ^ (-(0.9 : ℝ) * ℓ))) := by
        rw [sum_const, nsmul_eq_mul]
    _ ≤ 2 ^ ℓ * (C * ((2 : ℝ) ^ ℓ * L ^ (-(0.9 : ℝ) * ℓ))) := by
        gcongr
    _ = C * ((2 : ℝ) ^ ℓ * 2 ^ ℓ * L ^ (-(0.9 : ℝ) * ℓ)) := by ring
    _ < C * L ^ (-(0.8 : ℝ) * ℓ) := mul_lt_mul_of_pos_left hfinal hC

/-- **`cost.large`.** If `H` is not `p`-small, then every cover of `H` costs more than `1/2`. -/
theorem half_lt_cost_of_not_isPSmall {p : ℝ} {H U : Finset (Finset X)} (hH : ¬IsPSmall p H)
    (hU : IsCover U H) : 1 / 2 < cost p U := by
  by_contra h
  exact hH (isPSmall_iff.mpr ⟨U, hU, not_lt.mp h⟩)

/-- **Markov's inequality `(⋆)` for one round.** Under the hypotheses of Lemma 2.1, if `H` is
not `p`-small, then fewer than `2 C(n, w) L^{-0.8 ℓ}` of the `w`-sets `W` make `𝒰(W)` a cover
of `H`. -/
theorem card_isCover_fragCover_lt {H : Finset (Finset X)}
    {frag : Finset X → Finset X → Finset X} (hrule : IsFragmentRule H frag) {ℓ L p : ℝ}
    (hℓ : 1 ≤ ℓ) (hH : IsBounded ℓ H) (hL : 2 ^ 30 ≤ L) (hp : 0 ≤ p) {w : ℕ}
    (hw : L * p * Fintype.card X ≤ w) (hwn : w ≤ Fintype.card X) (hsmall : ¬IsPSmall p H) :
    (#{W ∈ powersetCard w (univ : Finset X) | IsCover (fragCover H frag ℓ W) H} : ℝ) <
      2 * ((Fintype.card X).choose w * L ^ (-(0.8 : ℝ) * ℓ)) := by
  set E := {W ∈ powersetCard w (univ : Finset X) | IsCover (fragCover H frag ℓ W) H}
  have h1 : (#E : ℝ) * (1 / 2) ≤ ∑ W ∈ E, cost p (fragCover H frag ℓ W) := by
    rw [← nsmul_eq_mul, ← sum_const]
    exact sum_le_sum fun W hW ↦
      (half_lt_cost_of_not_isPSmall hsmall (mem_filter.mp hW).2).le
  have h2 : ∑ W ∈ E, cost p (fragCover H frag ℓ W) ≤
      ∑ W ∈ powersetCard w (univ : Finset X), cost p (fragCover H frag ℓ W) :=
    sum_le_sum_of_subset_of_nonneg (filter_subset _ _) fun W _ _ ↦ cost_nonneg hp _
  have h3 := lemma_2_1 hrule hℓ hH hL hp hw hwn
  linarith

end Papers.arxiv_2203_17207
