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

public import Papers.arxiv_2203_16713.DominatingSet
public import Papers.arxiv_2203_16713.Reduction

import Mathlib.Algebra.Order.Archimedean.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Reductions, Size/Parameter Bounds, and Amplification (Theorems 1–2 & Corollary)

Formalizes the reduction maps, size/parameter bounds, and graph-copy amplification of
Lokshtanov–Subercaseaux, *Wordle is NP-hard* (`arXiv:2203.16713v2`):
- `PolyBounded`, `lemma_1_fpt_reduction`, `thm_1_fpt_reduction`: decision equivalence,
  polynomial output-size bounds, and parameter bounds (`c ↦ c` and `c ↦ c + 1`) for the
  explicit computable maps `redLemma1` and `redThm1` (Lemma 1 and Theorem 1).
- `copyGraph`, `domNum_copy`, `fiveCopyGraph`, `thm_2_exact_domNum`: `m`-copy disjoint union
  amplification giving `domNum (copyGraph m G) = m * domNum G`, and for `m = 5`,
  `wordleNum (dictG (fiveCopyNb nb)) / 5 = domNum G` with `#(dictG (fiveCopyNb nb)) ≤ 10 * |V|`.
- `cor_inapprox`, `cor_inapprox_390`: pure multiplicative `(1 + β)`-approximation transfer
  (including `β = 1 / 390`) from `wordleNum (dictG (copyNb m nb))` to `domNum G` via
  `thm_2_sandwich` for sufficiently large `m`.
-/

namespace Papers.arxiv_2203_16713

public section

open Finset

/-! ### Polynomial output-size bounds -/

/-- A bounding function `f : ℕ → ℕ` is polynomially bounded if `f n ≤ C * (n + 1)^d`. -/
def PolyBounded (f : ℕ → ℕ) : Prop :=
  ∃ C d : ℕ, ∀ n : ℕ, f n ≤ C * (n + 1) ^ d

theorem polyBounded_linear (a b : ℕ) : PolyBounded (fun n ↦ a * n + b) :=
  ⟨a + b, 1, fun n ↦ by
    simp only [pow_one]
    nlinarith⟩

/-! ### Lemma 1 and Theorem 1 reductions (`lem:1`, `thm:1`) -/

/-- Input instance of `SetCover` / `AlmostSetCover` over `Fin n` with parameter `c ≥ 1`. -/
structure SetCoverInst where
  /-- Universe size `n`. -/
  n : ℕ
  /-- Family of subsets of `Fin n`. -/
  F : Finset (Finset (Fin n))
  /-- Budget parameter `c`. -/
  c : ℕ
  /-- Non-degeneracy `1 ≤ c`. -/
  hc : 1 ≤ c

/-- Input instance of `Wordle`. -/
structure WordleInst where
  /-- Word length `k`. -/
  k : ℕ
  /-- Alphabet type `α`. -/
  α : Type
  /-- Decidable equality on `α`. -/
  [decEq : DecidableEq α]
  /-- Dictionary `D` of words of length `k`. -/
  D : Finset (Fin k → α)
  /-- Allowed number of guesses `ℓ`. -/
  ℓ : ℕ

/-- Decision language for `SetCover`. -/
def SetCoverLang (x : SetCoverInst) : Prop := SetCover x.F x.c
/-- Decision language for `AlmostSetCover`. -/
def AlmostSetCoverLang (x : SetCoverInst) : Prop := AlmostSetCover x.F x.c
/-- Decision language for `Wordle`. -/
def WordleLang (x : WordleInst) : Prop := @IsWordleYes x.α x.decEq x.k x.D x.ℓ

/-- Instance size measure for `SetCoverInst`. -/
def setCoverSize (x : SetCoverInst) : ℕ := x.n + #x.F
/-- Instance size measure for `WordleInst`. -/
def wordleSize (x : WordleInst) : ℕ := x.k + #x.D

/-- Computable map for Lemma 1 (`lem:1`): `(n, F, c) ↦ (2n, doubleFamilyFin F, c)`. -/
def redLemma1 (x : SetCoverInst) : SetCoverInst :=
  ⟨2 * x.n, doubleFamilyFin x.F, x.c, x.hc⟩

/-- **Lemma 1 (`lem:1`) reduction properties:** `redLemma1` preserves decision membership,
has linear output-size blowup (`≤ 2`), and preserves the budget parameter `c`. -/
theorem lemma_1_fpt_reduction :
    (∀ x, SetCoverLang x ↔ AlmostSetCoverLang (redLemma1 x)) ∧
      (∃ p : ℕ → ℕ, PolyBounded p ∧ ∀ x, setCoverSize (redLemma1 x) ≤ p (setCoverSize x)) ∧
      (∀ x, (redLemma1 x).c ≤ x.c) := by
  refine ⟨fun x ↦ ?_, ⟨fun n ↦ 2 * n, polyBounded_linear 2 0, fun x ↦ ?_⟩, fun _ ↦ le_rfl⟩
  · dsimp only [SetCoverLang, AlmostSetCoverLang, redLemma1]
    rw [lemma_1 x.F x.c, ← almostSetCover_map_equiv (doubleFinEquiv x.n) (doubleFamily x.F) x.c,
      ← doubleFamilyFin_eq]
  · dsimp only [setCoverSize, redLemma1]
    have hcard := doubleFamilyFin_card_le x.F
    omega

/-- Computable map for Theorem 1 (`thm:1`): `(n, F, c) ↦ (dictF' (doubleFamilyFin F), c + 1)`. -/
def redThm1 (x : SetCoverInst) : WordleInst :=
  ⟨2 * x.n + 1, Sym (2 * x.n), dictF' (doubleFamilyFin x.F), x.c + 1⟩

/-- **Theorem 1 (`thm:1`) reduction properties:** `redThm1` preserves decision membership,
has linear output-size blowup (`≤ 4 * size + 1`), and maps parameter `c` to `c + 1`. -/
theorem thm_1_fpt_reduction :
    (∀ x, SetCoverLang x ↔ WordleLang (redThm1 x)) ∧
      (∃ p : ℕ → ℕ, PolyBounded p ∧ ∀ x, wordleSize (redThm1 x) ≤ p (setCoverSize x)) ∧
      (∀ x, (redThm1 x).ℓ ≤ x.c + 1) := by
  refine ⟨fun x ↦ ?_, ⟨fun m ↦ 4 * m + 1, polyBounded_linear 4 1, fun x ↦ ?_⟩,
    fun _ ↦ le_rfl⟩
  · exact setCover_iff_wordle_repaired x.F x.hc
  · dsimp only [wordleSize, setCoverSize, redThm1]
    have hcard := dictF'_doubleFamilyFin_card_le x.F
    omega

/-! ### Theorem 2 (`thm:2`): `m`-copy amplification and multiplicative gap transfer -/

/-- Disjoint union of `m` copies of `G` on `Fin m × V`. -/
def copyGraph (m : ℕ) {V : Type*} (G : SimpleGraph V) : SimpleGraph (Fin m × V) where
  Adj x y := x.fst = y.fst ∧ G.Adj x.snd y.snd
  symm := ⟨fun _ _ h ↦ ⟨h.left.symm, G.symm.symm _ _ h.right⟩⟩
  loopless := ⟨fun x h ↦ G.loopless.irrefl x.snd h.right⟩

/-- Neighbor enumeration for `copyGraph m G` inherited from `nb`. -/
def copyNb (m : ℕ) {V : Type*} (nb : V → Fin 4 → V) : (Fin m × V) → Fin 4 → Fin m × V :=
  fun x j ↦ (x.fst, nb x.snd j)

theorem isNbEnum_copy (m : ℕ) {V : Type*} {G : SimpleGraph V} {nb : V → Fin 4 → V}
    (hnb : IsNbEnum G nb) : IsNbEnum (copyGraph m G) (copyNb m nb) := by
  rw [isNbEnum_iff]
  intro ⟨i, v⟩
  refine ⟨fun a b hab ↦ ?_, fun ⟨j, u⟩ ↦ ?_⟩
  · exact (hnb.inj v) (congrArg Prod.snd hab)
  · simp only [copyGraph, copyNb]
    constructor
    · rintro ⟨rfl, huv⟩
      obtain ⟨a, ha⟩ := (hnb.adj_iff v u).mp huv
      exact ⟨a, by ext <;> simp [ha]⟩
    · rintro ⟨a, ha⟩
      have hi : i = j := congrArg Prod.fst ha
      have hu : nb v a = u := congrArg Prod.snd ha
      exact ⟨hi, (hnb.adj_iff v u).mpr ⟨a, hu⟩⟩

/-- Domination number of `copyGraph m G` is exactly `m * domNum G`. -/
theorem domNum_copy (m : ℕ) {V : Type*} [Finite V] (G : SimpleGraph V) :
    domNum (copyGraph m G) = m * domNum G := by
  classical
  have := Fintype.ofFinite V
  apply le_antisymm
  · obtain ⟨S, hS, hcard⟩ := exists_isDominatingSet_domNum G
    let Sm : Finset (Fin m × V) := Finset.univ ×ˢ S
    have hSm : (copyGraph m G).IsDominatingSet (Sm : Set (Fin m × V)) := by
      rw [SimpleGraph.isDominatingSet_iff]
      intro ⟨i, v⟩
      rcases SimpleGraph.isDominatingSet_iff.mp hS v with hv | ⟨u, huS, huv⟩
      · exact Or.inl (mem_coe.mpr (mem_product.mpr ⟨mem_univ i, mem_coe.mp hv⟩))
      · exact Or.inr ⟨(i, u), mem_coe.mpr (mem_product.mpr ⟨mem_univ i, mem_coe.mp huS⟩),
          rfl, huv⟩
    have hle := domNum_le_of_isDominatingSet hSm
    have hSm_card : #Sm = m * #S := by simp [Sm, card_product]
    rw [hcard] at hSm_card
    omega
  · obtain ⟨T, hT, hTcard⟩ := exists_isDominatingSet_domNum (copyGraph m G)
    have hslice : ∀ i : Fin m,
        domNum G ≤ #(T.filter (fun x ↦ x.fst = i)) := fun i ↦ by
      let Ti : Finset V := (T.filter (fun x ↦ x.fst = i)).image Prod.snd
      have hTi : G.IsDominatingSet (Ti : Set V) := by
        rw [SimpleGraph.isDominatingSet_iff]
        intro v
        rcases SimpleGraph.isDominatingSet_iff.mp hT (i, v) with hv | ⟨⟨j, u⟩, huT, hj, huv⟩
        · exact Or.inl (mem_coe.mpr (mem_image.mpr
            ⟨(i, v), mem_filter.mpr ⟨mem_coe.mp hv, rfl⟩, rfl⟩))
        · dsimp only at hj
          subst hj
          exact Or.inr ⟨u, mem_coe.mpr (mem_image.mpr
            ⟨(i, u), mem_filter.mpr ⟨mem_coe.mp huT, rfl⟩, rfl⟩), huv⟩
      exact (domNum_le_of_isDominatingSet hTi).trans card_image_le
    have hsum : ∑ i : Fin m, #(T.filter (fun x ↦ x.fst = i)) = #T := by
      rw [← card_biUnion]
      · congr 1
        ext ⟨i, v⟩
        simp
      · intro i _ j _ hij
        dsimp only [Function.onFun]
        rw [Finset.disjoint_left]
        intro x hx1 hx2
        have h1 : x.fst = i := (mem_filter.mp hx1).right
        have h2 : x.fst = j := (mem_filter.mp hx2).right
        exact hij (h1.symm.trans h2)
    have hm : m * domNum G ≤ ∑ i : Fin m, #(T.filter (fun x ↦ x.fst = i)) := by
      calc
        m * domNum G = ∑ _ : Fin m, domNum G := by simp
        _ ≤ ∑ i : Fin m, #(T.filter (fun x ↦ x.fst = i)) :=
          Finset.sum_le_sum fun i _ ↦ hslice i
    omega

/-- Disjoint union of 5 copies of `G` on `Fin 5 × V`. -/
abbrev fiveCopyGraph {V : Type*} (G : SimpleGraph V) : SimpleGraph (Fin 5 × V) :=
  copyGraph 5 G

/-- Neighbor enumeration for `fiveCopyGraph G` inherited from `nb`. -/
abbrev fiveCopyNb {V : Type*} (nb : V → Fin 4 → V) : (Fin 5 × V) → Fin 4 → Fin 5 × V :=
  copyNb 5 nb

/-- **Theorem 2 (`thm:2`) exact search-to-decision recovery:** for any `4`-regular graph `G`,
`W(D_{5G}) / 5 = γ(G)`, and `#(D_{5G}) ≤ 10 * |V|` (words of fixed length `k = 5`). -/
theorem thm_2_exact_domNum {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} {nb : V → Fin 4 → V} (hnb : IsNbEnum G nb) :
    wordleNum (dictG (fiveCopyNb nb)) / 5 = domNum G ∧
      #(dictG (fiveCopyNb nb)) ≤ 10 * Fintype.card V := by
  obtain ⟨hlo, hhi⟩ := thm_2_sandwich (isNbEnum_copy 5 hnb)
  rw [domNum_copy] at hlo hhi
  change 5 * domNum G ≤ wordleNum (dictG (fiveCopyNb nb)) at hlo
  change wordleNum (dictG (fiveCopyNb nb)) ≤ 5 * domNum G + 4 at hhi
  refine ⟨by omega, ?_⟩
  have hcard := dictG_card_le (fiveCopyNb nb)
  rw [Fintype.card_prod, Fintype.card_fin] at hcard
  omega

private theorem one_le_domNum {V : Type*} [Finite V] [Nonempty V] (G : SimpleGraph V) :
    1 ≤ domNum G := by
  have := Fintype.ofFinite V
  obtain ⟨S, hS, hcard⟩ := exists_isDominatingSet_domNum G
  obtain ⟨v₀⟩ := ‹Nonempty V›
  have hne : S.Nonempty := by
    rcases SimpleGraph.isDominatingSet_iff.mp hS v₀ with hv | ⟨u, hu, _⟩
    · exact ⟨v₀, mem_coe.mp hv⟩
    · exact ⟨u, mem_coe.mp hu⟩
  have hpos := Finset.Nonempty.card_pos hne
  omega

/-- **Multiplicative approximation transfer (`m`-copy amplification):** for any nonempty
`4`-regular graph `G`, `0 ≤ α < β`, and `m ≥ 1` with `4 * (1 + α) ≤ m * (β - α)`, any
`(1 + α)`-approximation `ℓ` to `W(D_{mG})` gives `γ(G) ≤ ℓ / m ≤ (1 + β) * γ(G)`. -/
theorem cor_inapprox {V : Type*} [Fintype V] [DecidableEq V] [Nonempty V]
    {G : SimpleGraph V} {nb : V → Fin 4 → V} (hnb : IsNbEnum G nb)
    {m ℓ : ℕ} (hm_pos : 1 ≤ m) {α β : ℚ} (hα : 0 ≤ α)
    (hm_gap : 4 * (1 + α) ≤ (m : ℚ) * (β - α))
    (hlo : wordleNum (dictG (copyNb m nb)) ≤ ℓ)
    (hhi : (ℓ : ℚ) ≤ (1 + α) * (wordleNum (dictG (copyNb m nb)) : ℚ)) :
    (domNum G : ℚ) ≤ (ℓ : ℚ) / m ∧ (ℓ : ℚ) / m ≤ (1 + β) * (domNum G : ℚ) := by
  obtain ⟨hs_lo, hs_hi⟩ := thm_2_sandwich (isNbEnum_copy m hnb)
  rw [domNum_copy] at hs_lo hs_hi
  have hm_gt : (0 : ℚ) < m := by exact_mod_cast (by omega : 0 < m)
  have hdom_ge : (1 : ℚ) ≤ domNum G := by exact_mod_cast one_le_domNum G
  have h_lo_q : (m : ℚ) * (domNum G : ℚ) ≤ ℓ := by exact_mod_cast hs_lo.trans hlo
  refine ⟨(le_div_iff₀ hm_gt).mpr (by linarith), (div_le_iff₀ hm_gt).mpr ?_⟩
  have h_hi_q : (wordleNum (dictG (copyNb m nb)) : ℚ) ≤ (m : ℚ) * (domNum G : ℚ) + 4 := by
    exact_mod_cast hs_hi
  have h1a : (0 : ℚ) ≤ 1 + α := by linarith
  have h_err : 4 * (1 + α) ≤ (m : ℚ) * (β - α) * (domNum G : ℚ) := by
    nlinarith
  have h_bound : (ℓ : ℚ) ≤ (1 + α) * ((m : ℚ) * (domNum G : ℚ) + 4) :=
    hhi.trans (mul_le_mul_of_nonneg_left h_hi_q h1a)
  linarith

/-- **Corollary (`1 + 1/390`-inapproximability gap transfer):** for any `0 ≤ α < 1 / 390`, there
exists `m ≥ 1` such that for every nonempty `4`-regular graph `G`, any `(1 + α)`-approximation
`ℓ` to `W(D_{mG})` satisfies `γ(G) ≤ ℓ / m ≤ (1 + 1 / 390) * γ(G)` and
`#(D_{mG}) ≤ 2 * m * |V|`. -/
theorem cor_inapprox_390 {α : ℚ} (hα : 0 ≤ α) (hβ : α < 1 / 390) :
    ∃ m : ℕ, 1 ≤ m ∧ ∀ {V : Type*} [Fintype V] [DecidableEq V] [Nonempty V]
      {G : SimpleGraph V} {nb : V → Fin 4 → V}, IsNbEnum G nb →
      #(dictG (copyNb m nb)) ≤ 2 * m * Fintype.card V ∧
      ∀ {ℓ : ℕ}, wordleNum (dictG (copyNb m nb)) ≤ ℓ →
        (ℓ : ℚ) ≤ (1 + α) * (wordleNum (dictG (copyNb m nb)) : ℚ) →
        (domNum G : ℚ) ≤ (ℓ : ℚ) / m ∧
          (ℓ : ℚ) / m ≤ (1 + 1 / 390) * (domNum G : ℚ) := by
  have hdiff : (0 : ℚ) < 1 / 390 - α := sub_pos.mpr hβ
  obtain ⟨m₀, hm₀⟩ := Archimedean.arch (4 * (1 + α)) hdiff
  rw [nsmul_eq_mul] at hm₀
  refine ⟨max m₀ 1, le_max_right m₀ 1, ?_⟩
  intro V _ _ _ G nb hnb
  refine ⟨?_, fun hlo hhi ↦ ?_⟩
  · have hcard := dictG_card_le (copyNb (max m₀ 1) nb)
    rw [Fintype.card_prod, Fintype.card_fin] at hcard
    simpa [mul_assoc] using hcard
  · have hm_ge : (m₀ : ℚ) ≤ (max m₀ 1 : ℕ) := by exact_mod_cast le_max_left m₀ 1
    have hgap : 4 * (1 + α) ≤ ((max m₀ 1 : ℕ) : ℚ) * (1 / 390 - α) := by
      nlinarith
    exact cor_inapprox hnb (le_max_right m₀ 1) hα hgap hlo hhi

end

end Papers.arxiv_2203_16713
