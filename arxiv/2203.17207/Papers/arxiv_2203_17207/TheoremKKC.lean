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

public import Papers.arxiv_2203_17207.TheoremKK
import Mathlib.Order.Bounds.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Topology.Order.IntermediateValue

/-!
# Theorem 1.1 (`thm:KKC`): The Kahn–Kalai Conjecture

Section 1 of Park–Pham, *A Proof of the Kahn–Kalai Conjecture* (`main.tex:260–278, 351–362`).

We define nontrivial increasing properties `IsNontrivialIncreasing F`, minimal elements
`minElts F`, `ell F = max (sup_{S ∈ minElts F} |S|) 2`, the threshold `threshold F` (`p_c(F)`),
and the expectation-threshold `expThreshold F` (`q(F)`), prove existence and uniqueness of `p_c(F)`
via strict monotonicity and continuity of `p ↦ μ_p(F)`, and derive Theorem 1.1 (`thm:KKC`) from
Theorem 1.4 (`theorem_1_4`) via monotonicity of `k ↦ ℙ(X_k ∈ F)` and Chebyshev concentration for
`|X_{p'}|`.
-/

public section

open Finset

namespace Papers.arxiv_2203_17207

section Increasing

variable {X : Type*} [DecidableEq X]

/-- A family `F ⊆ 2^X` is *increasing* if `A ∈ F` and `A ⊆ B` imply `B ∈ F`. -/
def IsIncreasing (F : Finset (Finset X)) : Prop :=
  ∀ ⦃A⦄, A ∈ F → ∀ ⦃B⦄, A ⊆ B → B ∈ F

/-- A nontrivial increasing property `F ⊆ 2^X`: increasing, nonempty, and not all of `2^X`. -/
def IsNontrivialIncreasing [Fintype X] (F : Finset (Finset X)) : Prop :=
  IsIncreasing F ∧ F.Nonempty ∧ F ≠ univ

omit [DecidableEq X] in
theorem isIncreasing_iff {F : Finset (Finset X)} :
    IsIncreasing F ↔ ∀ ⦃A⦄, A ∈ F → ∀ ⦃B⦄, A ⊆ B → B ∈ F := Iff.rfl

omit [DecidableEq X] in
theorem isNontrivialIncreasing_iff [Fintype X] {F : Finset (Finset X)} :
    IsNontrivialIncreasing F ↔ IsIncreasing F ∧ F.Nonempty ∧ F ≠ univ := Iff.rfl

/-- The minimal elements of `F`. -/
def minElts (F : Finset (Finset X)) : Finset (Finset X) :=
  {S ∈ F | ∀ T ∈ F, T ⊆ S → T = S}

theorem mem_minElts {F : Finset (Finset X)} {S : Finset X} :
    S ∈ minElts F ↔ S ∈ F ∧ ∀ T ∈ F, T ⊆ S → T = S := by
  rw [minElts, mem_filter]

theorem minElts_subset {F : Finset (Finset X)} : minElts F ⊆ F :=
  filter_subset _ _

omit [DecidableEq X] in
theorem empty_notMem_of_isNontrivialIncreasing [Fintype X] {F : Finset (Finset X)}
    (hF : IsNontrivialIncreasing F) : ∅ ∉ F := by
  intro h0
  apply hF.2.2
  ext B
  simp only [mem_univ, iff_true]
  exact hF.1 h0 (empty_subset B)

omit [DecidableEq X] in
theorem univ_mem_of_isNontrivialIncreasing [Fintype X] {F : Finset (Finset X)}
    (hF : IsNontrivialIncreasing F) : univ ∈ F := by
  rcases hF.2.1 with ⟨A, hA⟩
  exact hF.1 hA (subset_univ A)

omit [DecidableEq X] in
theorem card_pos_of_isNontrivialIncreasing [Fintype X] {F : Finset (Finset X)}
    (hF : IsNontrivialIncreasing F) : 0 < Fintype.card X := by
  by_contra h0
  have hle : Fintype.card X = 0 := by omega
  have : IsEmpty X := Fintype.card_eq_zero_iff.mp hle
  have h0mem := empty_notMem_of_isNontrivialIncreasing hF
  rcases hF.2.1 with ⟨A, hA⟩
  have hAe : A = ∅ := eq_empty_of_isEmpty A
  exact h0mem (hAe ▸ hA)

theorem up_eq_self_of_isIncreasing [Fintype X] {F : Finset (Finset X)}
    (hF : IsIncreasing F) : up F = F := by
  ext B
  simp only [mem_up]
  exact ⟨fun ⟨A, hA, hAB⟩ ↦ hF hA hAB, fun hB ↦ ⟨B, hB, Subset.rfl⟩⟩

theorem up_minElts [Fintype X] {F : Finset (Finset X)} (hF : IsIncreasing F) :
    up (minElts F) = F := by
  ext B
  simp only [mem_up, mem_minElts]
  constructor
  · rintro ⟨S, ⟨hSF, _⟩, hSB⟩
    exact hF hSF hSB
  · intro hB
    let sub := {S ∈ F | S ⊆ B}
    have hsub_ne : sub.Nonempty := ⟨B, mem_filter.mpr ⟨hB, Subset.rfl⟩⟩
    rcases sub.exists_min_image card hsub_ne with ⟨S, hS, hmin⟩
    have hSF := (mem_filter.mp hS).1
    have hSB := (mem_filter.mp hS).2
    refine ⟨S, ⟨hSF, fun T hTF hTS ↦ ?_⟩, hSB⟩
    have hTsub : T ∈ sub := mem_filter.mpr ⟨hTF, hTS.trans hSB⟩
    exact eq_of_subset_of_card_le hTS (hmin T hTsub)

theorem minElts_nonempty {F : Finset (Finset X)} (hF : F.Nonempty) :
    (minElts F).Nonempty := by
  rcases F.exists_min_image card hF with ⟨S, hS, hmin⟩
  refine ⟨S, mem_minElts.mpr ⟨hS, fun T hTF hTS ↦ ?_⟩⟩
  exact eq_of_subset_of_card_le hTS (hmin T hTF)

/-- `ℓ(F) = max(ℓ₀(F), 2)`, where `ℓ₀(F)` is the maximum size of a minimal element of `F`. -/
def ell (F : Finset (Finset X)) : ℕ :=
  max ((minElts F).sup card) 2

theorem two_le_ell (F : Finset (Finset X)) : 2 ≤ ell F :=
  le_max_right _ _

theorem isBounded_minElts (F : Finset (Finset X)) :
    IsBounded (ell F : ℝ) (minElts F) := by
  rw [isBounded_iff]
  intro S hS
  have h1 : #S ≤ (minElts F).sup card := le_sup hS
  exact_mod_cast h1.trans (le_max_left _ _)

end Increasing

section Threshold

variable {X : Type*} [Fintype X] [DecidableEq X]

omit [DecidableEq X] in
theorem continuous_mu (F : Finset (Finset X)) : Continuous (fun p : ℝ ↦ mu p F) := by
  simp only [mu_def]
  fun_prop

omit [DecidableEq X] in
theorem mu_zero_of_empty_notMem {F : Finset (Finset X)} (h0 : ∅ ∉ F) : mu 0 F = 0 := by
  rw [mu_def]
  refine sum_eq_zero fun A hA ↦ ?_
  have hne : #A ≠ 0 := fun h ↦ h0 (card_eq_zero.mp h ▸ hA)
  simp [zero_pow hne]

omit [DecidableEq X] in
theorem mu_one_of_univ_mem {F : Finset (Finset X)} (huniv : univ ∈ F) : mu 1 F = 1 := by
  rw [mu_def, sum_eq_single (univ : Finset X)]
  · simp
  · intro A _ hAne
    have hlt : #A < Fintype.card X := by
      rw [← card_univ]
      exact card_lt_card (Finset.ssubset_iff_subset_ne.mpr ⟨subset_univ A, hAne⟩)
    have hsub : Fintype.card X - #A ≠ 0 := by omega
    simp [zero_pow hsub]
  · intro h
    exact absurd huniv h

private def insertAt (x : X) (A : Finset {y : X // y ≠ x}) : Finset X :=
  A.map ⟨Subtype.val, Subtype.val_injective⟩

private def dropAt (x : X) (B : Finset X) : Finset {y : X // y ≠ x} :=
  B.subtype (· ≠ x)

omit [Fintype X] in
private lemma insertAt_dropAt_of_notMem {x : X} {B : Finset X} (hx : x ∉ B) :
    insertAt x (dropAt x B) = B := by
  ext y
  simp only [insertAt, dropAt, mem_map, mem_subtype, Function.Embedding.coeFn_mk, Subtype.exists,
    exists_and_right, exists_eq_right]
  exact ⟨fun ⟨_, hy⟩ ↦ hy, fun hy ↦ ⟨fun h ↦ hx (h ▸ hy), hy⟩⟩

omit [Fintype X] in
private lemma insert_insertAt_dropAt_of_mem {x : X} {B : Finset X} (hx : x ∈ B) :
    insert x (insertAt x (dropAt x B)) = B := by
  ext y
  simp only [mem_insert, insertAt, dropAt, mem_map, mem_subtype, Function.Embedding.coeFn_mk,
    Subtype.exists, exists_and_right, exists_eq_right]
  constructor
  · rintro (rfl | ⟨_, hy⟩)
    · exact hx
    · exact hy
  · intro hy
    by_cases hyx : y = x
    · left; exact hyx
    · right; exact ⟨hyx, hy⟩

omit [Fintype X] in
private lemma dropAt_insertAt {x : X} (A : Finset {y : X // y ≠ x}) :
    dropAt x (insertAt x A) = A := by
  ext ⟨y, hy⟩
  simp only [dropAt, insertAt, mem_subtype, mem_map, Function.Embedding.coeFn_mk, Subtype.exists,
    exists_and_right, exists_eq_right]
  exact ⟨fun ⟨_, h⟩ ↦ h, fun h ↦ ⟨hy, h⟩⟩

omit [Fintype X] in
private lemma dropAt_insert {x : X} (A : Finset {y : X // y ≠ x}) :
    dropAt x (insert x (insertAt x A)) = A := by
  ext ⟨y, hy⟩
  simp only [dropAt, mem_subtype, mem_insert, insertAt, mem_map, Function.Embedding.coeFn_mk,
    Subtype.exists, exists_and_right, exists_eq_right]
  exact ⟨fun h ↦ h.elim (fun h' ↦ absurd h' hy) (fun ⟨_, h'⟩ ↦ h'), fun h ↦ Or.inr ⟨hy, h⟩⟩

omit [Fintype X] [DecidableEq X] in
private lemma card_insertAt {x : X} (A : Finset {y : X // y ≠ x}) :
    #(insertAt x A) = #A :=
  card_map _

omit [Fintype X] [DecidableEq X] in
private lemma notMem_insertAt {x : X} (A : Finset {y : X // y ≠ x}) :
    x ∉ insertAt x A := by
  intro hx
  rcases mem_map.mp hx with ⟨⟨y, hy⟩, _, h⟩
  exact hy h

omit [DecidableEq X] in
private lemma card_ne_add_one [DecidableEq X] (x : X) :
    Fintype.card {y : X // y ≠ x} + 1 = Fintype.card X := by
  have h1 : Fintype.card {y : X // y ≠ x} = Fintype.card X - Fintype.card {y : X // y = x} :=
    Fintype.card_subtype_compl (fun y ↦ y = x)
  have h2 : Fintype.card {y : X // y = x} = 1 := Fintype.card_unique
  have hpos : 0 < Fintype.card X := Fintype.card_pos_iff.mpr ⟨x⟩
  omega

private lemma mu_split (x : X) (p : ℝ) (F : Finset (Finset X)) :
    let F₀ : Finset (Finset {y : X // y ≠ x}) := (univ : Finset _).filter (fun A ↦ insertAt x A ∈ F)
    let F₁ : Finset (Finset {y : X // y ≠ x}) :=
      (univ : Finset _).filter (fun A ↦ insert x (insertAt x A) ∈ F)
    mu p F = (1 - p) * mu p F₀ + p * mu p F₁ := by
  intro F₀ F₁
  have hcard : Fintype.card X = Fintype.card {y : X // y ≠ x} + 1 := (card_ne_add_one x).symm
  rw [mu_def, ← sum_filter_add_sum_filter_not F (fun B ↦ x ∈ B)]
  have h1 : ∑ B ∈ F with x ∈ B, p ^ #B * (1 - p) ^ (Fintype.card X - #B) = p * mu p F₁ := by
    have himg : {B ∈ F | x ∈ B} = F₁.image (fun A ↦ insert x (insertAt x A)) := by
      ext B
      simp only [mem_filter, mem_image, mem_univ, true_and, F₁]
      constructor
      · rintro ⟨hBF, hxB⟩
        exact ⟨dropAt x B, by rw [insert_insertAt_dropAt_of_mem hxB]; exact hBF,
          insert_insertAt_dropAt_of_mem hxB⟩
      · rintro ⟨A, hA, rfl⟩
        exact ⟨hA, mem_insert_self x _⟩
    rw [himg, sum_image, mu_def, mul_sum]
    · refine sum_congr rfl fun A _ ↦ ?_
      rw [card_insert_of_notMem (notMem_insertAt A), card_insertAt, hcard,
        Nat.add_sub_add_right, pow_succ']
      ring
    · intro A₁ _ A₂ _ heq
      have := congrArg (dropAt x) heq
      rwa [dropAt_insert, dropAt_insert] at this
  have h0 : ∑ B ∈ F with x ∉ B, p ^ #B * (1 - p) ^ (Fintype.card X - #B) = (1 - p) * mu p F₀ := by
    have himg : {B ∈ F | x ∉ B} = F₀.image (insertAt x) := by
      ext B
      simp only [mem_filter, mem_image, mem_univ, true_and, F₀]
      constructor
      · rintro ⟨hBF, hxB⟩
        exact ⟨dropAt x B, by rw [insertAt_dropAt_of_notMem hxB]; exact hBF,
          insertAt_dropAt_of_notMem hxB⟩
      · rintro ⟨A, hA, rfl⟩
        exact ⟨hA, notMem_insertAt A⟩
    rw [himg, sum_image, mu_def, mul_sum]
    · refine sum_congr rfl fun A _ ↦ ?_
      rw [card_insertAt, hcard]
      have hle : #A ≤ Fintype.card {y : X // y ≠ x} := card_le_univ A
      have hsub : Fintype.card {y : X // y ≠ x} + 1 - #A =
          (Fintype.card {y : X // y ≠ x} - #A) + 1 := by omega
      rw [hsub, pow_succ']
      ring
    · intro A₁ _ A₂ _ heq
      have := congrArg (dropAt x) heq
      rwa [dropAt_insertAt, dropAt_insertAt] at this
  rw [h0, h1, add_comm]

omit [DecidableEq X] in
private lemma mu_univ (p : ℝ) : mu p (univ : Finset (Finset X)) = 1 := by
  classical
  have hprod := Finset.prod_add (fun _ : X ↦ p) (fun _ : X ↦ 1 - p) (univ : Finset X)
  have h1 : ∏ _x ∈ (univ : Finset X), (p + (1 - p)) = 1 := by simp
  rw [h1, powerset_univ] at hprod
  rw [mu_def]
  trans ∑ A : Finset X, (∏ _i ∈ A, p) * ∏ _i ∈ univ \ A, (1 - p)
  · refine sum_congr rfl fun A _ ↦ ?_
    rw [prod_const, prod_const, card_sdiff_of_subset (subset_univ A), card_univ]
  · exact hprod.symm

omit [DecidableEq X] in
private lemma mu_mono_of_subset {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1)
    {F G : Finset (Finset X)} (hFG : F ⊆ G) : mu p F ≤ mu p G :=
  mu_mono hp0 hp1 hFG

private lemma mu_monotone_in_p_aux :
    ∀ (n : ℕ) {X : Type*} [Fintype X],
      Fintype.card X = n → ∀ {F : Finset (Finset X)}, IsIncreasing F →
      MonotoneOn (fun p ↦ mu p F) (Set.Icc 0 1)
  | 0, X, _, hn, F, _, p, hp, q, hq, hpq => by
    classical
    have : IsEmpty X := Fintype.card_eq_zero_iff.mp hn
    by_cases h0 : ∅ ∈ F
    · have huniv : F = univ := by
        ext A; rw [eq_empty_of_isEmpty A]; simp only [mem_univ, iff_true]; exact h0
      subst huniv
      dsimp only
      rw [mu_univ, mu_univ]
    · have hemp : F = ∅ := by
        ext A; rw [eq_empty_of_isEmpty A]; simp only [notMem_empty, iff_false]; exact h0
      subst hemp
      simp [mu_def]
  | n + 1, X, _, hn, F, hF, p, hp, q, hq, hpq => by
    classical
    have hpos : 0 < Fintype.card X := by omega
    rcases Fintype.card_pos_iff.mp hpos with ⟨x⟩
    let X' := {y : X // y ≠ x}
    have hn' : Fintype.card X' = n := by
      have h1 := card_ne_add_one x
      have h2 : Fintype.card X' = Fintype.card {y : X // y ≠ x} :=
        Fintype.card_congr (Equiv.refl _)
      omega
    let F₀ : Finset (Finset X') := (univ : Finset _).filter (fun A ↦ insertAt x A ∈ F)
    let F₁ : Finset (Finset X') := (univ : Finset _).filter (fun A ↦ insert x (insertAt x A) ∈ F)
    have hF₀ : IsIncreasing F₀ := by
      intro A hA B hAB
      rw [mem_filter] at hA ⊢
      refine ⟨mem_univ _, hF hA.2 ?_⟩
      intro y hy
      rcases mem_map.mp hy with ⟨z, hz, rfl⟩
      exact mem_map.mpr ⟨z, hAB hz, rfl⟩
    have hF₁ : IsIncreasing F₁ := by
      intro A hA B hAB
      rw [mem_filter] at hA ⊢
      refine ⟨mem_univ _, hF hA.2 ?_⟩
      intro y hy
      rcases mem_insert.mp hy with hyx | hy'
      · rw [hyx]; exact mem_insert_self _ _
      · rcases mem_map.mp hy' with ⟨z, hz, rfl⟩
        exact mem_insert_of_mem (mem_map.mpr ⟨z, hAB hz, rfl⟩)
    have hsub : F₀ ⊆ F₁ := by
      intro A hA
      rw [mem_filter] at hA ⊢
      exact ⟨mem_univ _, hF hA.2 (subset_insert x _)⟩
    have ih₀ := mu_monotone_in_p_aux n hn' hF₀ hp hq hpq
    have ih₁ := mu_monotone_in_p_aux n hn' hF₁ hp hq hpq
    dsimp only
    rw [mu_split x p F, mu_split x q F]
    have hle_p : mu p F₀ ≤ mu p F₁ := mu_mono_of_subset hp.1 hp.2 hsub
    have h1q : 0 ≤ 1 - q := sub_nonneg.mpr hq.2
    have hqp : 0 ≤ q - p := sub_nonneg.mpr hpq
    nlinarith [mul_le_mul_of_nonneg_left ih₀ h1q, mul_le_mul_of_nonneg_left ih₁ hq.1,
      mul_le_mul_of_nonneg_left hle_p hqp]

private lemma mu_strictMonoOn_aux :
    ∀ (n : ℕ) {X : Type*} [Fintype X],
      Fintype.card X = n → ∀ {F : Finset (Finset X)}, IsNontrivialIncreasing F →
      StrictMonoOn (fun p ↦ mu p F) (Set.Icc 0 1)
  | 0, X, _, hn, F, hF, _, _, _, _, _ => by
    have := card_pos_of_isNontrivialIncreasing hF
    omega
  | n + 1, X, _, hn, F, hF, p, hp, q, hq, hpq => by
    classical
    have hpos : 0 < Fintype.card X := by omega
    rcases Fintype.card_pos_iff.mp hpos with ⟨x⟩
    let X' := {y : X // y ≠ x}
    have hn' : Fintype.card X' = n := by
      have h1 := card_ne_add_one x
      have h2 : Fintype.card X' = Fintype.card {y : X // y ≠ x} :=
        Fintype.card_congr (Equiv.refl _)
      omega
    let F₀ : Finset (Finset X') := (univ : Finset _).filter (fun A ↦ insertAt x A ∈ F)
    let F₁ : Finset (Finset X') := (univ : Finset _).filter (fun A ↦ insert x (insertAt x A) ∈ F)
    have hF₀ : IsIncreasing F₀ := by
      intro A hA B hAB
      rw [mem_filter] at hA ⊢
      refine ⟨mem_univ _, hF.1 hA.2 ?_⟩
      intro y hy
      rcases mem_map.mp hy with ⟨z, hz, rfl⟩
      exact mem_map.mpr ⟨z, hAB hz, rfl⟩
    have hF₁ : IsIncreasing F₁ := by
      intro A hA B hAB
      rw [mem_filter] at hA ⊢
      refine ⟨mem_univ _, hF.1 hA.2 ?_⟩
      intro y hy
      rcases mem_insert.mp hy with hyx | hy'
      · rw [hyx]; exact mem_insert_self _ _
      · rcases mem_map.mp hy' with ⟨z, hz, rfl⟩
        exact mem_insert_of_mem (mem_map.mpr ⟨z, hAB hz, rfl⟩)
    have hsub : F₀ ⊆ F₁ := by
      intro A hA
      rw [mem_filter] at hA ⊢
      exact ⟨mem_univ _, hF.1 hA.2 (subset_insert x _)⟩
    have hm₀ : mu p F₀ ≤ mu q F₀ := mu_monotone_in_p_aux n hn' hF₀ hp hq hpq.le
    have hm₁ : mu p F₁ ≤ mu q F₁ := mu_monotone_in_p_aux n hn' hF₁ hp hq hpq.le
    have hle_p : mu p F₀ ≤ mu p F₁ := mu_mono_of_subset hp.1 hp.2 hsub
    have h1q : 0 ≤ 1 - q := sub_nonneg.mpr hq.2
    have hqp : 0 < q - p := sub_pos.mpr hpq
    have hq_pos : 0 < q := lt_of_le_of_lt hp.1 hpq
    dsimp only
    rw [mu_split x p F, mu_split x q F]
    have hF₁_ne : F₁.Nonempty := by
      refine ⟨univ, mem_filter.mpr ⟨mem_univ _, ?_⟩⟩
      have huniv : insert x (insertAt x (univ : Finset X')) = univ := by
        ext y
        simp only [mem_insert, insertAt, mem_map, mem_univ, Function.Embedding.coeFn_mk,
          Subtype.exists, true_and, iff_true]
        rcases eq_or_ne y x with rfl | hyx
        · left; rfl
        · right; exact ⟨y, hyx, rfl⟩
      rw [huniv]
      exact univ_mem_of_isNontrivialIncreasing hF
    have hF₀_ne_univ : F₀ ≠ univ := by
      intro heq
      apply empty_notMem_of_isNontrivialIncreasing hF
      have hmem : (∅ : Finset X') ∈ F₀ := heq ▸ mem_univ _
      rw [mem_filter] at hmem
      simpa [insertAt] using hmem.2
    by_cases hF₁_univ : F₁ = univ
    · by_cases hF₀_empty : F₀ = ∅
      · have h0 : mu p F₀ = 0 := by simp [hF₀_empty, mu_def]
        have h0q : mu q F₀ = 0 := by simp [hF₀_empty, mu_def]
        have h1 : mu p F₁ = 1 := by rw [hF₁_univ, mu_univ]
        have h1q' : mu q F₁ = 1 := by rw [hF₁_univ, mu_univ]
        rw [h0, h0q, h1, h1q']
        linarith
      · have hF₀_nt : IsNontrivialIncreasing F₀ :=
          ⟨hF₀, nonempty_iff_ne_empty.mpr hF₀_empty, hF₀_ne_univ⟩
        have hlt₀ : mu p F₀ < mu q F₀ := mu_strictMonoOn_aux n hn' hF₀_nt hp hq hpq
        by_cases hq1 : q = 1
        · subst hq1
          have h1q' : mu 1 F₁ = 1 := by rw [hF₁_univ, mu_univ]
          have h1p : mu p F₁ = 1 := by rw [hF₁_univ, mu_univ]
          have hlt_mu : mu p F₀ < 1 := by
            have h1_eq : mu 1 F₀ ≤ 1 := by
              have hsub_u : F₀ ⊆ univ := subset_univ _
              calc mu 1 F₀ ≤ mu 1 univ := mu_mono_of_subset zero_le_one le_rfl hsub_u
                _ = 1 := mu_univ 1
            linarith
          rw [h1q', h1p]
          nlinarith
        · have h1q_pos : 0 < 1 - q := sub_pos.mpr (lt_of_le_of_ne hq.2 hq1)
          nlinarith [mul_lt_mul_of_pos_left hlt₀ h1q_pos, mul_le_mul_of_nonneg_left hm₁ hq.1,
            mul_le_mul_of_nonneg_left hle_p hqp.le]
    · have hF₁_nt : IsNontrivialIncreasing F₁ := ⟨hF₁, hF₁_ne, hF₁_univ⟩
      have hlt₁ : mu p F₁ < mu q F₁ := mu_strictMonoOn_aux n hn' hF₁_nt hp hq hpq
      nlinarith [mul_le_mul_of_nonneg_left hm₀ h1q, mul_lt_mul_of_pos_left hlt₁ hq_pos,
        mul_le_mul_of_nonneg_left hle_p hqp.le]

omit [DecidableEq X] in
theorem mu_strictMonoOn {F : Finset (Finset X)} (hF : IsNontrivialIncreasing F) :
    StrictMonoOn (fun p ↦ mu p F) (Set.Icc 0 1) :=
  mu_strictMonoOn_aux (Fintype.card X) rfl hF

omit [DecidableEq X] in
theorem existsUnique_threshold {F : Finset (Finset X)} (hF : IsNontrivialIncreasing F) :
    ∃! p ∈ Set.Icc (0 : ℝ) 1, mu p F = 1 / 2 := by
  have h0 : mu 0 F = 0 := mu_zero_of_empty_notMem (empty_notMem_of_isNontrivialIncreasing hF)
  have h1 : mu 1 F = 1 := mu_one_of_univ_mem (univ_mem_of_isNontrivialIncreasing hF)
  have hivt : (1 / 2 : ℝ) ∈ Set.Icc (mu 0 F) (mu 1 F) := by rw [h0, h1]; norm_num
  rcases intermediate_value_Icc zero_le_one (continuous_mu F).continuousOn hivt with
    ⟨p, hp, hmp⟩
  refine ⟨p, ⟨hp, hmp⟩, fun q ⟨hq, hmq⟩ ↦ ?_⟩
  rcases lt_trichotomy p q with hlt | rfl | hgt
  · exact absurd (hmp.trans hmq.symm) (ne_of_lt (mu_strictMonoOn hF hp hq hlt))
  · rfl
  · exact absurd (hmq.trans hmp.symm) (ne_of_lt (mu_strictMonoOn hF hq hp hgt))

/-- The threshold `p_c(F)` of a nontrivial increasing property `F`. -/
noncomputable def threshold (F : Finset (Finset X)) : ℝ :=
  open scoped Classical in
  if h : IsNontrivialIncreasing F then (existsUnique_threshold h).exists.choose else 0

omit [DecidableEq X] in
theorem threshold_mem_Icc {F : Finset (Finset X)} (hF : IsNontrivialIncreasing F) :
    threshold F ∈ Set.Icc (0 : ℝ) 1 := by
  rw [threshold]
  split_ifs
  exact (existsUnique_threshold hF).exists.choose_spec.1

omit [DecidableEq X] in
theorem mu_threshold_eq_half {F : Finset (Finset X)} (hF : IsNontrivialIncreasing F) :
    mu (threshold F) F = 1 / 2 := by
  rw [threshold]
  split_ifs
  exact (existsUnique_threshold hF).exists.choose_spec.2

omit [DecidableEq X] in
theorem threshold_lt_of_half_lt_mu {F : Finset (Finset X)} (hF : IsNontrivialIncreasing F)
    {p : ℝ} (hp : p ∈ Set.Icc (0 : ℝ) 1) (hmu : 1 / 2 < mu p F) :
    threshold F < p := by
  by_contra hle
  push Not at hle
  rcases eq_or_lt_of_le hle with rfl | hlt
  · linarith [mu_threshold_eq_half hF]
  · have := mu_strictMonoOn hF hp (threshold_mem_Icc hF) hlt
    linarith [mu_threshold_eq_half hF]

/-- The expectation-threshold `q(F) = sup {p ≥ 0 : F is p-small}`. -/
noncomputable def expThreshold (F : Finset (Finset X)) : ℝ :=
  sSup {p : ℝ | 0 ≤ p ∧ IsPSmall p F}

theorem expThreshold_nonneg {F : Finset (Finset X)} (hF : IsNontrivialIncreasing F) :
    0 ≤ expThreshold F := by
  have h0_small : IsPSmall 0 F := by
    rw [isPSmall_iff]
    refine ⟨F, isCover_iff.mpr fun A hA ↦ ⟨A, hA, Subset.rfl⟩, ?_⟩
    rw [cost_def]
    have h0mem := empty_notMem_of_isNontrivialIncreasing hF
    have hsum0 : ∑ S ∈ F, (0 : ℝ) ^ #S = 0 := by
      refine sum_eq_zero fun S hS ↦ ?_
      have hne : #S ≠ 0 := fun h ↦ h0mem (card_eq_zero.mp h ▸ hS)
      simp [zero_pow hne]
    linarith
  have hne : ({p : ℝ | 0 ≤ p ∧ IsPSmall p F}).Nonempty := ⟨0, le_rfl, h0_small⟩
  have hbdd : BddAbove {p : ℝ | 0 ≤ p ∧ IsPSmall p F} := by
    refine ⟨1, fun p ⟨hp0, hp_small⟩ ↦ ?_⟩
    rcases isPSmall_iff.mp hp_small with ⟨G, hcov, hcost⟩
    by_contra hp1
    push Not at hp1
    rcases hF.2.1 with ⟨A, hA⟩
    rcases isCover_iff.mp hcov A hA with ⟨S, hS, _⟩
    have h1_le : (1 : ℝ) ≤ p ^ #S := one_le_pow₀ hp1.le
    have hle : p ^ #S ≤ cost p G := by
      rw [cost_def]
      exact single_le_sum (fun T _ ↦ pow_nonneg hp0 _) hS
    linarith
  exact le_csSup hbdd ⟨le_rfl, h0_small⟩

theorem not_isPSmall_of_expThreshold_lt {F : Finset (Finset X)}
    (hF : IsNontrivialIncreasing F) {q : ℝ} (hq : expThreshold F < q) :
    ¬IsPSmall q F := by
  intro hsmall
  have hbdd : BddAbove {p : ℝ | 0 ≤ p ∧ IsPSmall p F} := by
    refine ⟨1, fun p ⟨hp0, hp_small⟩ ↦ ?_⟩
    rcases isPSmall_iff.mp hp_small with ⟨G, hcov, hcost⟩
    by_contra hp1
    push Not at hp1
    rcases hF.2.1 with ⟨A, hA⟩
    rcases isCover_iff.mp hcov A hA with ⟨S, hS, _⟩
    have h1_le : (1 : ℝ) ≤ p ^ #S := one_le_pow₀ hp1.le
    have hle : p ^ #S ≤ cost p G := by
      rw [cost_def]
      exact single_le_sum (fun T _ ↦ pow_nonneg hp0 _) hS
    linarith
  have hq0 : 0 ≤ q := le_trans (expThreshold_nonneg hF) hq.le
  have hle : q ≤ expThreshold F := le_csSup hbdd ⟨hq0, hsmall⟩
  linarith

end Threshold

section Concentration

private lemma binom_sum_eq_one (n : ℕ) (p : ℝ) :
    ∑ k ∈ range (n + 1), (n.choose k : ℝ) * p ^ k * (1 - p) ^ (n - k) = 1 := by
  have h := (add_pow p (1 - p) n).symm
  rw [add_sub_cancel, one_pow] at h
  calc ∑ k ∈ range (n + 1), (n.choose k : ℝ) * p ^ k * (1 - p) ^ (n - k)
      = ∑ k ∈ range (n + 1), p ^ k * (1 - p) ^ (n - k) * (n.choose k : ℝ) := by
          refine sum_congr rfl fun k _ ↦ ?_; ring
    _ = 1 := h

private lemma binom_mean_eq (n : ℕ) (p : ℝ) :
    ∑ k ∈ range (n + 1), (k : ℝ) * ((n.choose k : ℝ) * p ^ k * (1 - p) ^ (n - k)) =
      (n : ℝ) * p := by
  cases n with
  | zero => simp
  | succ n =>
    rw [sum_range_succ']
    simp only [Nat.cast_zero, zero_mul, add_zero]
    have hterm :
        ∀ k ∈ range (n + 1),
          ((k + 1 : ℕ) : ℝ) * (((n + 1).choose (k + 1) : ℕ) : ℝ) * p ^ (k + 1) *
              (1 - p) ^ (n + 1 - (k + 1)) =
            ((n + 1 : ℕ) : ℝ) * p * ((n.choose k : ℝ) * p ^ k * (1 - p) ^ (n - k)) := by
      intro k _
      have hchoose : (k + 1) * (n + 1).choose (k + 1) = (n + 1) * n.choose k :=
        (mul_comm (k + 1) _).trans (Nat.add_one_mul_choose_eq n k).symm
      have hchoose_r : ((k + 1 : ℕ) : ℝ) * (((n + 1).choose (k + 1) : ℕ) : ℝ) =
          ((n + 1 : ℕ) : ℝ) * (n.choose k : ℝ) := by exact_mod_cast hchoose
      rw [Nat.succ_sub_succ_eq_sub, pow_succ']
      calc ((k + 1 : ℕ) : ℝ) *
            (((n + 1).choose (k + 1) : ℕ) : ℝ) * (p * p ^ k) * (1 - p) ^ (n - k)
          = (((k + 1 : ℕ) : ℝ) * (((n + 1).choose (k + 1) : ℕ) : ℝ)) * p * p ^ k *
              (1 - p) ^ (n - k) := by ring
        _ = ((n + 1 : ℕ) : ℝ) * (n.choose k : ℝ) * p * p ^ k * (1 - p) ^ (n - k) := by
              rw [hchoose_r]
        _ = ((n + 1 : ℕ) : ℝ) * p * ((n.choose k : ℝ) * p ^ k * (1 - p) ^ (n - k)) := by ring
    have hsum_eq :
        ∑ k ∈ range (n + 1),
            ((k + 1 : ℕ) : ℝ) *
              (((n + 1).choose (k + 1) : ℕ) : ℝ) * p ^ (k + 1) * (1 - p) ^ (n + 1 - (k + 1)) =
          ∑ k ∈ range (n + 1),
            ((n + 1 : ℕ) : ℝ) * p * ((n.choose k : ℝ) * p ^ k * (1 - p) ^ (n - k)) := by
      refine sum_congr rfl fun k hk ↦ ?_
      exact hterm k hk
    have hgoal_eq :
        ∑ k ∈ range (n + 1),
            ((k + 1 : ℕ) : ℝ) *
              (((n + 1).choose (k + 1) : ℕ) : ℝ) * p ^ (k + 1) * (1 - p) ^ (n + 1 - (k + 1)) =
          ∑ k ∈ range (n + 1),
            ((k + 1 : ℕ) : ℝ) *
              ((((n + 1).choose (k + 1) : ℕ) : ℝ) * p ^ (k + 1) * (1 - p) ^ (n + 1 - (k + 1))) := by
      refine sum_congr rfl fun k _ ↦ ?_
      ring
    rw [← hgoal_eq, hsum_eq, ← mul_sum, binom_sum_eq_one n p, mul_one]

private lemma binom_second_fact_eq (n : ℕ) (p : ℝ) :
    ∑ k ∈ range (n + 1), (k : ℝ) * ((k : ℝ) - 1) *
        ((n.choose k : ℝ) * p ^ k * (1 - p) ^ (n - k)) =
      (n : ℝ) * ((n : ℝ) - 1) * p ^ 2 := by
  rcases n with _ | _ | n
  · simp
  · simp [sum_range_succ]
  · rw [sum_range_succ', sum_range_succ']
    simp only [Nat.cast_zero, zero_mul, Nat.cast_add, Nat.cast_one, add_sub_cancel_right,
      mul_zero, add_zero]
    have hterm :
        ∀ k ∈ range (n + 1),
          ((k + 1 + 1 : ℕ) : ℝ) * (((k + 1 + 1 : ℕ) : ℝ) - 1) *
              (((n + 2).choose (k + 2) : ℕ) : ℝ) * p ^ (k + 2) * (1 - p) ^ (n + 2 - (k + 2)) =
            ((n + 2 : ℕ) : ℝ) * (((n + 2 : ℕ) : ℝ) - 1) * p ^ 2 *
              ((n.choose k : ℝ) * p ^ k * (1 - p) ^ (n - k)) := by
      intro k _
      have h1 : (k + 2) * (n + 2).choose (k + 2) = (n + 2) * (n + 1).choose (k + 1) :=
        (mul_comm (k + 2) _).trans (Nat.add_one_mul_choose_eq (n + 1) (k + 1)).symm
      have h2 : (k + 1) * (n + 1).choose (k + 1) = (n + 1) * n.choose k :=
        (mul_comm (k + 1) _).trans (Nat.add_one_mul_choose_eq n k).symm
      have h1r : ((k + 2 : ℕ) : ℝ) * (((n + 2).choose (k + 2) : ℕ) : ℝ) =
          ((n + 2 : ℕ) : ℝ) * (((n + 1).choose (k + 1) : ℕ) : ℝ) := by exact_mod_cast h1
      have h2r : ((k + 1 : ℕ) : ℝ) * (((n + 1).choose (k + 1) : ℕ) : ℝ) =
          ((n + 1 : ℕ) : ℝ) * (n.choose k : ℝ) := by exact_mod_cast h2
      have hsub : n + 2 - (k + 2) = n - k := by omega
      rw [hsub]
      have hpow : p ^ (k + 2) = p ^ 2 * p ^ k := by ring
      rw [hpow]
      have hk1 : ((k + 1 + 1 : ℕ) : ℝ) - 1 = ((k + 1 : ℕ) : ℝ) := by push_cast; ring
      have hk2 : ((k + 1 + 1 : ℕ) : ℝ) = ((k + 2 : ℕ) : ℝ) := by push_cast; ring
      have hn1 : ((n + 2 : ℕ) : ℝ) - 1 = ((n + 1 : ℕ) : ℝ) := by push_cast; ring
      rw [hk1, hk2, hn1]
      calc ((k + 2 : ℕ) : ℝ) * ((k + 1 : ℕ) : ℝ) * (((n + 2).choose (k + 2) : ℕ) : ℝ) *
            (p ^ 2 * p ^ k) * (1 - p) ^ (n - k)
          = (((k + 2 : ℕ) : ℝ) * (((n + 2).choose (k + 2) : ℕ) : ℝ)) *
              ((k + 1 : ℕ) : ℝ) * (p ^ 2 * p ^ k) * (1 - p) ^ (n - k) := by ring
        _ = ((n + 2 : ℕ) : ℝ) * (((k + 1 : ℕ) : ℝ) * (((n + 1).choose (k + 1) : ℕ) : ℝ)) *
              (p ^ 2 * p ^ k) * (1 - p) ^ (n - k) := by rw [h1r]; ring
        _ = ((n + 2 : ℕ) : ℝ) * (((n + 1 : ℕ) : ℝ) * (n.choose k : ℝ)) *
              (p ^ 2 * p ^ k) * (1 - p) ^ (n - k) := by rw [h2r]
        _ = ((n + 2 : ℕ) : ℝ) * ((n + 1 : ℕ) : ℝ) * p ^ 2 *
              ((n.choose k : ℝ) * p ^ k * (1 - p) ^ (n - k)) := by ring
    have hsum_eq :
        ∑ k ∈ range (n + 1),
            ((k + 1 + 1 : ℕ) : ℝ) * (((k + 1 + 1 : ℕ) : ℝ) - 1) *
              (((n + 2).choose (k + 2) : ℕ) : ℝ) * p ^ (k + 2) * (1 - p) ^ (n + 2 - (k + 2)) =
          ∑ k ∈ range (n + 1),
            ((n + 2 : ℕ) : ℝ) * (((n + 2 : ℕ) : ℝ) - 1) * p ^ 2 *
              ((n.choose k : ℝ) * p ^ k * (1 - p) ^ (n - k)) :=
      sum_congr rfl fun k hk ↦ hterm k hk
    have hgoal_eq :
        ∑ k ∈ range (n + 1),
            ((k + 1 + 1 : ℕ) : ℝ) * (((k + 1 + 1 : ℕ) : ℝ) - 1) *
              (((n + 2).choose (k + 2) : ℕ) : ℝ) * p ^ (k + 2) * (1 - p) ^ (n + 2 - (k + 2)) =
          ∑ k ∈ range (n + 1),
            ((k : ℝ) + 1 + 1) * ((k : ℝ) + 1) *
              ((((n + 1 + 1).choose (k + 1 + 1) : ℕ) : ℝ) * p ^ (k + 1 + 1) *
                (1 - p) ^ (n + 1 + 1 - (k + 1 + 1))) := by
      refine sum_congr rfl fun k _ ↦ ?_
      push_cast
      ring
    rw [← hgoal_eq, hsum_eq, ← mul_sum, binom_sum_eq_one n p, mul_one]
    push_cast
    ring

private lemma binom_var_eq (n : ℕ) (p : ℝ) :
    ∑ k ∈ range (n + 1), ((k : ℝ) - n * p) ^ 2 *
        ((n.choose k : ℝ) * p ^ k * (1 - p) ^ (n - k)) =
      (n : ℝ) * p * (1 - p) := by
  have hsplit :
      ∀ k ∈ range (n + 1),
        ((k : ℝ) - n * p) ^ 2 * ((n.choose k : ℝ) * p ^ k * (1 - p) ^ (n - k)) =
          (k : ℝ) * ((k : ℝ) - 1) * ((n.choose k : ℝ) * p ^ k * (1 - p) ^ (n - k)) +
            (1 - 2 * n * p) * ((k : ℝ) * ((n.choose k : ℝ) * p ^ k * (1 - p) ^ (n - k))) +
            (n * p) ^ 2 * ((n.choose k : ℝ) * p ^ k * (1 - p) ^ (n - k)) := by
    intro k _
    ring
  rw [sum_congr rfl hsplit, sum_add_distrib, sum_add_distrib, ← mul_sum, ← mul_sum,
    binom_second_fact_eq, binom_mean_eq, binom_sum_eq_one]
  ring

theorem chebyshev_binom {n m : ℕ} {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1)
    (hmp : 2 * (m : ℝ) ≤ (n : ℝ) * p) (hm : 10 ≤ m) :
    2 / 3 < ∑ k ∈ range (n + 1) with m ≤ k,
      (n.choose k : ℝ) * p ^ k * (1 - p) ^ (n - k) := by
  let w : ℕ → ℝ := fun k ↦ (n.choose k : ℝ) * p ^ k * (1 - p) ^ (n - k)
  have hw_nn : ∀ k, 0 ≤ w k := fun k ↦ by
    dsimp [w]
    exact mul_nonneg (mul_nonneg (Nat.cast_nonneg _) (pow_nonneg hp0 _))
      (pow_nonneg (sub_nonneg.mpr hp1) _)
  have hnp_pos : 0 < (n : ℝ) * p := by
    have : (10 : ℝ) ≤ m := by exact_mod_cast hm
    linarith
  have hbad :
      ∑ k ∈ range (n + 1) with k < m, w k ≤ 1 / 5 := by
    have h1 : ∀ k ∈ {k ∈ range (n + 1) | k < m},
        ((n : ℝ) * p / 2) ^ 2 * w k ≤ ((k : ℝ) - n * p) ^ 2 * w k := by
      intro k hk
      have hkm : (k : ℝ) < m := by exact_mod_cast (mem_filter.mp hk).2
      have hdiff : (n : ℝ) * p / 2 ≤ (n : ℝ) * p - k := by linarith
      have hsq : ((n : ℝ) * p / 2) ^ 2 ≤ ((k : ℝ) - n * p) ^ 2 := by
        nlinarith [hdiff, hnp_pos]
      exact mul_le_mul_of_nonneg_right hsq (hw_nn k)
    have hsum1 : ((n : ℝ) * p / 2) ^ 2 * ∑ k ∈ range (n + 1) with k < m, w k ≤
        ∑ k ∈ range (n + 1), ((k : ℝ) - n * p) ^ 2 * w k := by
      rw [mul_sum]
      exact (sum_le_sum h1).trans
        (sum_le_sum_of_subset_of_nonneg (filter_subset _ _) fun k _ _ ↦
          mul_nonneg (sq_nonneg _) (hw_nn k))
    have hvar : ∑ k ∈ range (n + 1), ((k : ℝ) - n * p) ^ 2 * w k ≤ (n : ℝ) * p := by
      rw [binom_var_eq]
      exact mul_le_of_le_one_right hnp_pos.le (by linarith)
    have hle : ∑ k ∈ range (n + 1) with k < m, w k ≤ 4 / ((n : ℝ) * p) := by
      rw [le_div_iff₀ hnp_pos]
      nlinarith [hsum1, hvar]
    have hnp20 : (20 : ℝ) ≤ (n : ℝ) * p := by
      have : (10 : ℝ) ≤ m := by exact_mod_cast hm
      linarith
    have h4 : 4 / ((n : ℝ) * p) ≤ 1 / 5 := by
      rw [div_le_iff₀ hnp_pos]
      linarith
    exact hle.trans h4
  have hpart :
      ∑ k ∈ range (n + 1) with m ≤ k, w k + ∑ k ∈ range (n + 1) with k < m, w k = 1 := by
    have hnot : {k ∈ range (n + 1) | ¬(m ≤ k)} = {k ∈ range (n + 1) | k < m} := by
      ext k; simp [not_le]
    rw [← hnot, sum_filter_add_sum_filter_not, binom_sum_eq_one]
  linarith

theorem mu_ge_prob_mul {X : Type*} [Fintype X] [DecidableEq X]
    {F : Finset (Finset X)} (hF : IsIncreasing F) {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1)
    {m : ℕ} (_hm : m ≤ Fintype.card X) :
    (#{W ∈ powersetCard m (univ : Finset X) | W ∈ F} : ℝ) /
        ((Fintype.card X).choose m : ℝ) *
      (∑ k ∈ range (Fintype.card X + 1) with m ≤ k,
        ((Fintype.card X).choose k : ℝ) * p ^ k * (1 - p) ^ (Fintype.card X - k)) ≤
      mu p F := by
  let n := Fintype.card X
  have hmu_eq : mu p F = ∑ k ∈ range (n + 1),
      (#{W ∈ powersetCard k (univ : Finset X) | W ∈ F} : ℝ) *
        p ^ k * (1 - p) ^ (n - k) := by
    rw [mu_def]
    have hpart : F = (range (n + 1)).biUnion fun k ↦
        {W ∈ powersetCard k (univ : Finset X) | W ∈ F} := by
      ext W
      simp only [mem_biUnion, mem_range, mem_filter, mem_powersetCard]
      exact ⟨fun hW ↦ ⟨#W, Nat.lt_succ_of_le (card_le_univ W), ⟨subset_univ _, rfl⟩, hW⟩,
        fun ⟨_, _, _, hW⟩ ↦ hW⟩
    conv_lhs => rw [hpart]
    rw [sum_biUnion]
    · refine sum_congr rfl fun k _ ↦ ?_
      have hconst :
          ∑ A ∈ powersetCard k (univ : Finset X) with A ∈ F,
              p ^ #A * (1 - p) ^ (n - #A) =
            ∑ _A ∈ powersetCard k (univ : Finset X) with _A ∈ F,
              p ^ k * (1 - p) ^ (n - k) := by
        refine sum_congr rfl fun A hA ↦ ?_
        rw [(mem_powersetCard.mp (mem_filter.mp hA).1).2]
      rw [hconst, sum_const, nsmul_eq_mul, mul_assoc]
    · intro k₁ _ k₂ _ hne
      dsimp only [Function.onFun]
      rw [disjoint_left]
      intro W h₁ h₂
      have hc₁ := (mem_powersetCard.mp (mem_filter.mp h₁).1).2
      have hc₂ := (mem_powersetCard.mp (mem_filter.mp h₂).1).2
      exact hne (hc₁.symm.trans hc₂)
  rw [hmu_eq, mul_sum]
  have hge :
      ∑ k ∈ range (n + 1) with m ≤ k,
          (#{W ∈ powersetCard m (univ : Finset X) | W ∈ F} : ℝ) / (n.choose m : ℝ) *
            ((n.choose k : ℝ) * p ^ k * (1 - p) ^ (n - k)) ≤
        ∑ k ∈ range (n + 1) with m ≤ k,
          (#{W ∈ powersetCard k (univ : Finset X) | W ∈ F} : ℝ) *
            p ^ k * (1 - p) ^ (n - k) := by
    refine sum_le_sum fun k hk ↦ ?_
    have hmk : m ≤ k := (mem_filter.mp hk).2
    have hkn : k ≤ n := Nat.lt_succ_iff.mp (mem_range.mp (mem_filter.mp hk).1)
    have hmono := prob_powersetCard_up_mono F hmk hkn
    rw [up_eq_self_of_isIncreasing hF] at hmono
    have hck_pos : (0 : ℝ) < (n.choose k : ℝ) := by exact_mod_cast Nat.choose_pos hkn
    have hle_num : (#{W ∈ powersetCard m (univ : Finset X) | W ∈ F} : ℝ) / (n.choose m : ℝ) *
        (n.choose k : ℝ) ≤ (#{W ∈ powersetCard k (univ : Finset X) | W ∈ F} : ℝ) := by
      rwa [← le_div_iff₀ hck_pos]
    have hpow_nn : 0 ≤ p ^ k * (1 - p) ^ (n - k) :=
      mul_nonneg (pow_nonneg hp0 _) (pow_nonneg (sub_nonneg.mpr hp1) _)
    calc (#{W ∈ powersetCard m (univ : Finset X) | W ∈ F} : ℝ) / (n.choose m : ℝ) *
          ((n.choose k : ℝ) * p ^ k * (1 - p) ^ (n - k))
        = (#{W ∈ powersetCard m (univ : Finset X) | W ∈ F} : ℝ) / (n.choose m : ℝ) *
            (n.choose k : ℝ) * (p ^ k * (1 - p) ^ (n - k)) := by ring
      _ ≤ (#{W ∈ powersetCard k (univ : Finset X) | W ∈ F} : ℝ) *
            (p ^ k * (1 - p) ^ (n - k)) := mul_le_mul_of_nonneg_right hle_num hpow_nn
      _ = (#{W ∈ powersetCard k (univ : Finset X) | W ∈ F} : ℝ) *
            p ^ k * (1 - p) ^ (n - k) := by ring
  refine hge.trans (sum_le_sum_of_subset_of_nonneg (filter_subset _ _) fun k _ _ ↦ ?_)
  exact mul_nonneg (mul_nonneg (Nat.cast_nonneg _) (pow_nonneg hp0 _))
    (pow_nonneg (sub_nonneg.mpr hp1) _)

end Concentration

/-- **Theorem 1.1** (`thm:KKC`, the Kahn–Kalai conjecture, `main.tex:275–278`).
There is a universal constant `K > 0` such that for every finite set `X` and every nontrivial
increasing property `F ⊆ 2^X`, `p_c(F) ≤ K q(F) log ℓ(F)`. -/
theorem theorem_1_1 :
    ∃ K > (0 : ℝ), ∀ {X : Type*} [Fintype X] [DecidableEq X]
      {F : Finset (Finset X)}, IsNontrivialIncreasing F →
      threshold F ≤ K * expThreshold F * Real.log (ell F) := by
  rcases theorem_1_4 with ⟨L, hL, hKK⟩
  rcases hKK (1 / 4 : ℝ) (by norm_num) with ⟨ℓ₀, hℓ₀, hKK'⟩
  let C : ℝ := max 1 (max (ℓ₀ / 2) (Real.exp (22 / L)))
  have hC1 : 1 ≤ C := le_max_left _ _
  have hCℓ : ℓ₀ / 2 ≤ C := le_trans (le_max_left _ _) (le_max_right _ _)
  have hCexp : Real.exp (22 / L) ≤ C := le_trans (le_max_right _ _) (le_max_right _ _)
  let α : ℝ := 1 + Real.log C / Real.log 2
  have hα_pos : 0 < α := by
    have : 0 ≤ Real.log C := Real.log_nonneg hC1
    have : 0 < Real.log 2 := Real.log_pos (by norm_num)
    positivity
  refine ⟨2 * L * α + 1, by positivity, fun {X} _ _ F hF ↦ ?_⟩
  have hlog_ell : 0 < Real.log (ell F) := by
    have h2 : (2 : ℝ) ≤ (ell F : ℝ) := by exact_mod_cast two_le_ell F
    exact Real.log_pos (by linarith)
  suffices hforall : ∀ q > expThreshold F, threshold F ≤ (2 * L * α) * q * Real.log (ell F) by
    by_contra hlt
    push Not at hlt
    have hdiff : 0 < threshold F - (2 * L * α + 1) * expThreshold F * Real.log (ell F) := by
      linarith
    let δ := (threshold F - (2 * L * α) * expThreshold F * Real.log (ell F)) /
      (2 * L * α * Real.log (ell F) + 1)
    have hq_gt : expThreshold F < expThreshold F + δ := by
      have : 0 ≤ expThreshold F := expThreshold_nonneg hF
      have hnum : 0 < threshold F - (2 * L * α) * expThreshold F * Real.log (ell F) := by
        nlinarith [expThreshold_nonneg hF, hlog_ell]
      have hden : 0 < 2 * L * α * Real.log (ell F) + 1 := by positivity
      linarith [div_pos hnum hden]
    have hle := hforall (expThreshold F + δ) hq_gt
    have hden_pos : 0 < 2 * L * α * Real.log (ell F) + 1 := by positivity
    have h1 : (2 * L * α) * (expThreshold F + δ) * Real.log (ell F) < threshold F := by
      have hmul : (2 * L * α * Real.log (ell F)) * δ <
          threshold F - (2 * L * α) * expThreshold F * Real.log (ell F) := by
        dsimp [δ]
        rw [mul_div_assoc', div_lt_iff₀ hden_pos]
        have hnum : 0 < threshold F - (2 * L * α) * expThreshold F * Real.log (ell F) := by
          nlinarith [expThreshold_nonneg hF, hlog_ell]
        nlinarith
      linarith
    linarith
  intro q hq_gt
  have hq_pos : 0 < q := lt_of_le_of_lt (expThreshold_nonneg hF) hq_gt
  have hnot : ¬IsPSmall q F := not_isPSmall_of_expThreshold_lt hF hq_gt
  let H := minElts F
  have hHne : H.Nonempty := minElts_nonempty hF.2.1
  have hupH : up H = F := up_minElts hF.1
  have hH_not : ¬IsPSmall q H := by
    intro hsmall
    rcases isPSmall_iff.mp hsmall with ⟨G, hcov, hcost⟩
    apply hnot
    rw [isPSmall_iff]
    refine ⟨G, ?_, hcost⟩
    rw [isCover_iff]
    intro A hA
    rw [← hupH, mem_up] at hA
    rcases hA with ⟨S, hS, hSA⟩
    rcases isCover_iff.mp hcov S hS with ⟨T, hT, hTS⟩
    exact ⟨T, hT, hTS.trans hSA⟩
  let ℓ : ℝ := C * (ell F : ℝ)
  have h2ell : (2 : ℝ) ≤ (ell F : ℝ) := by exact_mod_cast two_le_ell F
  have hℓ_ge : ℓ₀ ≤ ℓ := by
    dsimp [ℓ]
    nlinarith [hCℓ, h2ell]
  have hHbd : IsBounded ℓ H := by
    rw [isBounded_iff]
    intro S hS
    have h1 := isBounded_iff.mp (isBounded_minElts F) S hS
    have h2 : (ell F : ℝ) ≤ C * (ell F : ℝ) := le_mul_of_one_le_left (by positivity) hC1
    exact h1.trans h2
  have hlog_le : Real.log ℓ ≤ α * Real.log (ell F) := by
    dsimp [ℓ, α]
    rw [Real.log_mul (by linarith) (by linarith)]
    have hlog2 : Real.log 2 ≤ Real.log (ell F) := Real.log_le_log (by norm_num) h2ell
    have hlog2_pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
    have hdiv : Real.log C / Real.log 2 * Real.log 2 ≤ Real.log C / Real.log 2 * Real.log (ell F) :=
      mul_le_mul_of_nonneg_left hlog2 (div_nonneg (Real.log_nonneg hC1) hlog2_pos.le)
    rw [div_mul_cancel₀ _ hlog2_pos.ne'] at hdiv
    linarith
  let p' : ℝ := 2 * L * q * Real.log ℓ
  have hp'_le : p' ≤ (2 * L * α) * q * Real.log (ell F) := by
    dsimp [p']
    have : 0 ≤ 2 * L * q := by positivity
    nlinarith [mul_le_mul_of_nonneg_left hlog_le this]
  by_cases hp'1 : 1 < p'
  · exact (threshold_mem_Icc hF).2.trans (le_trans hp'1.le hp'_le)
  · push Not at hp'1
    have hLp_le : L * q * Real.log ℓ ≤ 1 := by dsimp [p'] at hp'1; linarith
    have hlog_nn : 0 ≤ Real.log ℓ := Real.log_nonneg (by linarith [hC1, h2ell])
    have hp'0 : 0 ≤ p' := by dsimp [p']; positivity
    let m : ℕ := Nat.floor (L * q * Real.log ℓ * Fintype.card X)
    have hprob := hKK' hℓ_ge hHne hHbd hq_pos.le hH_not hLp_le
    dsimp only at hprob
    rw [hupH] at hprob
    have h0H : ∅ ∉ H := fun h ↦ empty_notMem_of_isNontrivialIncreasing hF (minElts_subset h)
    have hnq : 1 / 2 < (Fintype.card X : ℝ) * q :=
      not_isPSmall_card_mul_gt_half hHne h0H hq_pos.le hH_not
    have hlog_big : 22 / L ≤ Real.log ℓ := by
      have h1 : Real.exp (22 / L) ≤ ℓ :=
        le_trans hCexp (le_mul_of_one_le_right (by positivity) (by linarith))
      rw [← Real.log_exp (22 / L)]
      exact Real.log_le_log (Real.exp_pos _) h1
    have hm_ge10 : 10 ≤ m := by
      have h11 : (11 : ℝ) ≤ L * q * Real.log ℓ * Fintype.card X := by
        have h1 : 22 ≤ L * Real.log ℓ := by
          have : L * (22 / L) = 22 := by field_simp
          nlinarith [mul_le_mul_of_nonneg_left hlog_big hL.le]
        have h2 : 22 * (1 / 2 : ℝ) ≤ (L * Real.log ℓ) * (Fintype.card X * q) :=
          mul_le_mul h1 hnq.le (by norm_num) (by positivity)
        linarith
      have h11_nat : 11 ≤ m := Nat.le_floor h11
      omega
    have hm_le_n : m ≤ Fintype.card X := by
      apply Nat.floor_le_of_le
      have : L * q * Real.log ℓ * Fintype.card X ≤ 1 * Fintype.card X :=
        mul_le_mul_of_nonneg_right hLp_le (Nat.cast_nonneg _)
      linarith
    have h2m : 2 * (m : ℝ) ≤ (Fintype.card X : ℝ) * p' := by
      have hfl : (m : ℝ) ≤ L * q * Real.log ℓ * Fintype.card X := Nat.floor_le (by positivity)
      dsimp [p']
      linarith
    have hcheb := chebyshev_binom hp'0 hp'1 h2m hm_ge10
    have hmu_ge := mu_ge_prob_mul hF.1 hp'0 hp'1 hm_le_n
    have hmu_gt_half : 1 / 2 < mu p' F := by
      have hprob_pos : 0 < (#{W ∈ powersetCard m (univ : Finset X) | W ∈ F} : ℝ) /
          ((Fintype.card X).choose m : ℝ) := by linarith
      have h1 : (3 / 4 : ℝ) * (2 / 3 : ℝ) <
          (#{W ∈ powersetCard m (univ : Finset X) | W ∈ F} : ℝ) /
              ((Fintype.card X).choose m : ℝ) *
            (∑ k ∈ range (Fintype.card X + 1) with m ≤ k,
              ((Fintype.card X).choose k : ℝ) * p' ^ k * (1 - p') ^ (Fintype.card X - k)) := by
        apply mul_lt_mul' (by linarith) hcheb (by positivity) hprob_pos
      linarith
    exact (threshold_lt_of_half_lt_mu hF ⟨hp'0, hp'1⟩ hmu_gt_half).le.trans hp'_le

end Papers.arxiv_2203_17207
