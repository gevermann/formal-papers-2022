module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Justin Gilmer, "A constant lower bound for
   the union-closed sets conjecture", arXiv:2211.09055 (v2), https://arxiv.org/abs/2211.09055.
   Original paper copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2211_09055.Entropy
public import PaperLib.Combinatorics.SetFamily.UnionClosed
import Papers.arxiv_2211_09055.KeyLemma

/-!
# Theorems 1 and 2

A distribution of a random subset `A ⊆ [n]` is a weight function
`μ : Finset (Fin n) → ℝ` with `μ ≥ 0` and `∑ μ = 1`. For independent `A, B ∼ μ`, the law of
`A ∪ B` is `unionDist μ`.

* `entropy_eq_sum_condBinEnt`: the chain rule `H(A) = ∑_i H(A_i | A_{<i})`, where the prefix
  `A_{<i}` is `prefixSet i A`.
* `condBinEnt_unionDist_ge`: the per-coordinate inequality (3) of the paper,
  `H((A ∪ B)_i | (A ∪ B)_{<i}) ≥ 1.26 H(A_i | A_{<i})`.
* `entropy_unionDist_ge` (**Theorem 1**): if `Pr[i ∈ A] ≤ 0.01` for every `i`, then
  `H(A ∪ B) ≥ 1.26 H(A)`.
* `entropy_unionDist_le_of_isUnionClosed`: for `A` uniform on a union-closed family,
  `H(A ∪ B) ≤ H(A)`.
* `exists_frequent_element` (**Theorem 2**): every nonempty union-closed family
  `F ⊆ 2^[n]`, `F ≠ {∅}`, has an element contained in at least `|F| / 100` of its members.
-/

public section

open Finset Real

namespace Papers.arxiv_2211_09055

variable {n : ℕ}

/-- The prefix `A_{<k} = A ∩ {0, …, k - 1}` of a subset `A ⊆ [n]`. -/
def prefixSet (k : ℕ) (S : Finset (Fin n)) : Finset (Fin n) :=
  S.filter fun j : Fin n ↦ (j : ℕ) < k

theorem prefixSet_def (k : ℕ) (S : Finset (Fin n)) :
    prefixSet k S = S.filter fun j : Fin n ↦ (j : ℕ) < k := by
  rw [prefixSet]

/-- The law of `A ∪ B` for independent `A, B` with law `μ`. -/
noncomputable def unionDist (μ : Finset (Fin n) → ℝ) (T : Finset (Fin n)) : ℝ :=
  ∑ p : Finset (Fin n) × Finset (Fin n) with p.1 ∪ p.2 = T, μ p.1 * μ p.2

theorem unionDist_def (μ : Finset (Fin n) → ℝ) (T : Finset (Fin n)) :
    unionDist μ T = ∑ p : Finset (Fin n) × Finset (Fin n) with p.1 ∪ p.2 = T, μ p.1 * μ p.2 := by
  rw [unionDist]

/-- The uniform distribution on a finite family `F`. -/
noncomputable def uniformOn (F : Finset (Finset (Fin n))) (S : Finset (Fin n)) : ℝ :=
  if S ∈ F then (#F : ℝ)⁻¹ else 0

theorem uniformOn_def (F : Finset (Finset (Fin n))) (S : Finset (Fin n)) :
    uniformOn F S = if S ∈ F then (#F : ℝ)⁻¹ else 0 := by
  rw [uniformOn]

/-! ### Prefixes and the chain rule -/

theorem prefixSet_zero (S : Finset (Fin n)) : prefixSet 0 S = ∅ := by
  simp [prefixSet]

theorem prefixSet_self (S : Finset (Fin n)) : prefixSet n S = S := by
  rw [prefixSet]
  exact filter_true_of_mem fun j _ ↦ j.isLt

theorem prefixSet_union (k : ℕ) (S T : Finset (Fin n)) :
    prefixSet k (S ∪ T) = prefixSet k S ∪ prefixSet k T := by
  simp only [prefixSet, filter_union]

/-- Revealing one more coordinate: `A_{<i+1}` carries the same information as
`(A_{<i}, 1_{i ∈ A})`. -/
theorem prefixSet_succ_eq_iff (i : Fin n) (S T : Finset (Fin n)) :
    prefixSet ((i : ℕ) + 1) S = prefixSet ((i : ℕ) + 1) T ↔
      (prefixSet i S, decide (i ∈ S)) = (prefixSet i T, decide (i ∈ T)) := by
  simp only [Prod.mk.injEq, decide_eq_decide, prefixSet, Finset.ext_iff, mem_filter]
  constructor
  · intro h
    refine ⟨fun j ↦ ?_, ?_⟩
    · by_cases hj : (j : ℕ) < i
      · have := h j
        simp only [hj, show (j : ℕ) < i + 1 by omega, and_true] at this ⊢
        exact this
      · simp [hj]
    · simpa using h i
  · rintro ⟨h, hi⟩ j
    by_cases hj : (j : ℕ) < i
    · have := h j
      simp only [hj, show (j : ℕ) < i + 1 by omega, and_true] at this ⊢
      exact this
    · by_cases hji : j = i
      · subst hji
        simpa using hi
      · have : ¬(j : ℕ) < i + 1 := by have := Fin.val_ne_of_ne hji; omega
        simp [this]

/-- **Chain rule for entropy.** `H(A) = ∑_i H(A_i | A_{<i})`. -/
theorem entropy_eq_sum_condBinEnt (ν : Finset (Fin n) → ℝ) (hν : ∀ S, 0 ≤ ν S)
    (h1 : ∑ S, ν S = 1) :
    entropy ν = ∑ i : Fin n, condBinEnt ν (prefixSet i) (fun S ↦ i ∈ S) := by
  have hstep : ∀ i : Fin n, fiberEnt ν (prefixSet ((i : ℕ) + 1)) =
      fiberEnt ν (prefixSet i) + condBinEnt ν (prefixSet i) (fun S ↦ i ∈ S) := by
    intro i
    rw [← fiberEnt_pair hν]
    exact fiberEnt_congr ν (prefixSet_succ_eq_iff i)
  have h0 : fiberEnt ν (prefixSet 0) = 0 := by
    rw [fiberEnt_of_const ν fun S T ↦ by simp [prefixSet_zero], h1, negMulLog_one]
  have hn : fiberEnt ν (prefixSet n) = entropy ν :=
    fiberEnt_of_injective ν fun S T h ↦ by simpa [prefixSet_self] using h
  calc entropy ν = fiberEnt ν (prefixSet n) - fiberEnt ν (prefixSet 0) := by
        rw [h0, hn, sub_zero]
    _ = ∑ k ∈ range n, (fiberEnt ν (prefixSet (k + 1)) - fiberEnt ν (prefixSet k)) :=
        (sum_range_sub (fun k ↦ fiberEnt ν (prefixSet k)) n).symm
    _ = ∑ i : Fin n, (fiberEnt ν (prefixSet ((i : ℕ) + 1)) - fiberEnt ν (prefixSet i)) :=
        (Fin.sum_univ_eq_sum_range
          (fun k ↦ fiberEnt ν (prefixSet (k + 1)) - fiberEnt ν (prefixSet k)) n).symm
    _ = _ := sum_congr rfl fun i _ ↦ by rw [hstep]; ring

/-! ### Independent pairs -/

section Pairs

variable {α β : Type*} [Fintype α] [Fintype β] [DecidableEq β]

omit [Fintype β] [DecidableEq β] in
theorem sum_filter_prod_mul (μ : α → ℝ) (P Q : α → Prop) [DecidablePred P] [DecidablePred Q] :
    ∑ p : α × α with P p.1 ∧ Q p.2, μ p.1 * μ p.2 = (∑ x with P x, μ x) * ∑ y with Q y, μ y := by
  rw [← univ_product_univ, filter_product, sum_product, sum_mul_sum]

/-- For independent `X, X'` with the same law, the conditional entropy of `1_{b(X)} ∨ 1_{b(X')}`
given `(f(X), f(X'))` is `∑_{c, c'} q_c q_{c'} h(p_c + p_{c'} - p_c p_{c'})`, where
`q_c = Pr[f(X) = c]` and `p_c = Pr[b(X) | f(X) = c]`. -/
theorem condBinEnt_prod (μ : α → ℝ) (f : α → β) (B : α → Prop) [DecidablePred B]
    (b : α × α → Prop) [DecidablePred b] (hb : ∀ p, b p ↔ B p.1 ∨ B p.2) :
    condBinEnt (fun p : α × α ↦ μ p.1 * μ p.2) (fun p ↦ (f p.1, f p.2)) b =
      ∑ c, ∑ c', fiberMass μ f c * fiberMass μ f c' *
        binEntropy (condMass μ f B c / fiberMass μ f c + condMass μ f B c' / fiberMass μ f c' -
          condMass μ f B c / fiberMass μ f c * (condMass μ f B c' / fiberMass μ f c')) := by
  have hM : ∀ c c', fiberMass (fun p : α × α ↦ μ p.1 * μ p.2) (fun p ↦ (f p.1, f p.2)) (c, c') =
      fiberMass μ f c * fiberMass μ f c' := by
    intro c c'
    rw [fiberMass_def, fiberMass_def, fiberMass_def, ← sum_filter_prod_mul]
    exact sum_congr (by ext p; simp) fun _ _ ↦ rfl
  have hC : ∀ c c', condMass (fun p : α × α ↦ μ p.1 * μ p.2) (fun p ↦ (f p.1, f p.2)) b (c, c') =
      fiberMass μ f c * fiberMass μ f c' - (fiberMass μ f c - condMass μ f B c) *
        (fiberMass μ f c' - condMass μ f B c') := by
    intro c c'
    have h1 := sum_filter_not_eq (fun p : α × α ↦ μ p.1 * μ p.2) (fun p ↦ (f p.1, f p.2)) b
      (c, c')
    have h2 : ∑ p : α × α with (f p.1, f p.2) = (c, c') ∧ ¬b p, μ p.1 * μ p.2 =
        (fiberMass μ f c - condMass μ f B c) * (fiberMass μ f c' - condMass μ f B c') := by
      rw [← sum_filter_not_eq μ f B c, ← sum_filter_not_eq μ f B c', ← sum_filter_prod_mul]
      refine sum_congr ?_ fun _ _ ↦ rfl
      ext p
      simp only [mem_filter, mem_univ, true_and, Prod.mk.injEq, hb]
      tauto
    rw [hM] at h1
    linarith
  rw [condBinEnt_def, Fintype.sum_prod_type]
  refine sum_congr rfl fun c _ ↦ sum_congr rfl fun c' _ ↦ ?_
  rw [hM, hC]
  rcases eq_or_ne (fiberMass μ f c) 0 with h | h
  · simp [h]
  rcases eq_or_ne (fiberMass μ f c') 0 with h' | h'
  · simp [h']
  congr 2
  field_simp
  ring

end Pairs

theorem unionDist_eq_fiberMass (μ : Finset (Fin n) → ℝ) :
    unionDist μ = fiberMass (fun p : Finset (Fin n) × Finset (Fin n) ↦ μ p.1 * μ p.2)
      (fun p ↦ p.1 ∪ p.2) := by
  funext T
  rw [unionDist, fiberMass_def]

theorem unionDist_nonneg {μ : Finset (Fin n) → ℝ} (hμ : ∀ S, 0 ≤ μ S) (T : Finset (Fin n)) :
    0 ≤ unionDist μ T :=
  sum_nonneg fun p _ ↦ mul_nonneg (hμ p.1) (hμ p.2)

theorem sum_unionDist {μ : Finset (Fin n) → ℝ} (hμ1 : ∑ S, μ S = 1) :
    ∑ T, unionDist μ T = 1 := by
  rw [unionDist_eq_fiberMass, sum_fiberMass, Fintype.sum_prod_type]
  simp only
  rw [← sum_mul_sum, hμ1, one_mul]

/-! ### Theorem 1 -/

/-- **Inequality (3) of the paper.** If `Pr[i ∈ A] ≤ 0.01`, then
`H((A ∪ B)_i | (A ∪ B)_{<i}) ≥ 1.26 H(A_i | A_{<i})`. -/
theorem condBinEnt_unionDist_ge (μ : Finset (Fin n) → ℝ) (hμ : ∀ S, 0 ≤ μ S)
    (hμ1 : ∑ S, μ S = 1) (i : Fin n) (hfreq : ∑ S with i ∈ S, μ S ≤ 1 / 100) :
    126 / 100 * condBinEnt μ (prefixSet i) (fun S ↦ i ∈ S) ≤
      condBinEnt (unionDist μ) (prefixSet i) (fun S ↦ i ∈ S) := by
  set f : Finset (Fin n) → Finset (Fin n) := prefixSet i
  set m := fiberMass μ f
  set m1 := condMass μ f (fun S ↦ i ∈ S)
  have hρ : ∀ p : Finset (Fin n) × Finset (Fin n), 0 ≤ μ p.1 * μ p.2 :=
    fun p ↦ mul_nonneg (hμ p.1) (hμ p.2)
  have hm : ∀ c, 0 ≤ m c := fiberMass_nonneg hμ f
  have hm1 : ∀ c, m1 c ≤ m c := condMass_le_fiberMass hμ f _
  have hmean : ∑ c, m c * (m1 c / m c) = ∑ S with i ∈ S, μ S := by
    rw [← sum_condMass μ f]
    refine sum_congr rfl fun c _ ↦ ?_
    rcases (hm c).eq_or_lt with h | h
    · rw [← h, zero_mul]
      exact (le_antisymm (h ▸ hm1 c) (condMass_nonneg hμ f _ c)).symm
    · exact mul_div_cancel₀ _ h.ne'
  have key := key_lemma m (fun c ↦ m1 c / m c) hm (by rw [sum_fiberMass, hμ1])
    (fun c ↦ div_nonneg (condMass_nonneg hμ f _ c) (hm c))
    (fun c ↦ div_le_one_of_le₀ (hm1 c) (hm c)) (hmean.trans_le hfreq)
  rw [← condBinEnt_prod μ f (fun S ↦ i ∈ S) (fun p ↦ i ∈ p.1 ∪ p.2) fun p ↦ mem_union] at key
  rw [unionDist_eq_fiberMass, condBinEnt_push]
  have hF : (fun p : Finset (Fin n) × Finset (Fin n) ↦ f (p.1 ∪ p.2)) =
      fun p ↦ (fun c : Finset (Fin n) × Finset (Fin n) ↦ c.1 ∪ c.2) (f p.1, f p.2) := by
    funext p
    exact prefixSet_union _ _ _
  rw [hF, condBinEnt_def]
  exact key.trans (condBinEnt_le_comp hρ (fun p ↦ (f p.1, f p.2))
    (fun c : Finset (Fin n) × Finset (Fin n) ↦ c.1 ∪ c.2) _)

/-- **Theorem 1.** Let `A, B` be independent samples of a distribution over subsets of `[n]`
with `Pr[i ∈ A] ≤ 0.01` for all `i`. Then `H(A ∪ B) ≥ 1.26 H(A)`. -/
theorem entropy_unionDist_ge (μ : Finset (Fin n) → ℝ) (hμ : ∀ S, 0 ≤ μ S)
    (hμ1 : ∑ S, μ S = 1) (hfreq : ∀ i : Fin n, ∑ S with i ∈ S, μ S ≤ 1 / 100) :
    126 / 100 * entropy μ ≤ entropy (unionDist μ) := by
  rw [entropy_eq_sum_condBinEnt μ hμ hμ1,
    entropy_eq_sum_condBinEnt _ (unionDist_nonneg hμ) (sum_unionDist hμ1), mul_sum]
  exact sum_le_sum fun i _ ↦ condBinEnt_unionDist_ge μ hμ hμ1 i (hfreq i)

/-- **Theorem 1, strict form.** If moreover `H(A) > 0`, then `H(A ∪ B) > H(A)`. -/
theorem entropy_lt_entropy_unionDist (μ : Finset (Fin n) → ℝ) (hμ : ∀ S, 0 ≤ μ S)
    (hμ1 : ∑ S, μ S = 1) (hfreq : ∀ i : Fin n, ∑ S with i ∈ S, μ S ≤ 1 / 100)
    (hpos : 0 < entropy μ) : entropy μ < entropy (unionDist μ) := by
  have := entropy_unionDist_ge μ hμ hμ1 hfreq
  linarith

/-! ### Theorem 2 -/

section UniformOn

variable {F : Finset (Finset (Fin n))}

theorem sum_uniformOn_ite (F : Finset (Finset (Fin n))) (φ : Finset (Fin n) → ℝ) :
    ∑ S, (if S ∈ F then φ S else 0) = ∑ S ∈ F, φ S :=
  Fintype.sum_ite_mem F φ

theorem uniformOn_nonneg (S : Finset (Fin n)) : 0 ≤ uniformOn F S := by
  rw [uniformOn]
  split_ifs <;> positivity

theorem sum_uniformOn (hne : F.Nonempty) : ∑ S, uniformOn F S = 1 := by
  simp only [uniformOn]
  rw [sum_uniformOn_ite, sum_const, nsmul_eq_mul]
  exact mul_inv_cancel₀ (by exact_mod_cast hne.card_pos.ne')

theorem entropy_uniformOn (hne : F.Nonempty) : entropy (uniformOn F) = log #F := by
  have hk : (0 : ℝ) < #F := by exact_mod_cast hne.card_pos
  have h : ∀ S, negMulLog (uniformOn F S) = if S ∈ F then negMulLog (#F : ℝ)⁻¹ else 0 := by
    intro S
    rw [uniformOn]
    split_ifs <;> simp
  rw [entropy_def, sum_congr rfl fun S _ ↦ h S, sum_uniformOn_ite, sum_const, nsmul_eq_mul,
    negMulLog, log_inv]
  field_simp

theorem sum_uniformOn_mem (hne : F.Nonempty) (i : Fin n) :
    ∑ S with i ∈ S, uniformOn F S = #{S ∈ F | i ∈ S} / #F := by
  have _ := hne
  simp only [uniformOn]
  rw [sum_ite_mem, sum_const, nsmul_eq_mul, div_eq_mul_inv]
  congr 3
  ext S
  simp [and_comm]

/-- For `A, B` uniform on a union-closed family `F`, `A ∪ B` is supported on `F`. -/
theorem unionDist_uniformOn_eq_zero (hF : PaperLib.Finset.IsUnionClosed F) {T : Finset (Fin n)}
    (hT : T ∉ F) : unionDist (uniformOn F) T = 0 := by
  rw [unionDist]
  refine sum_eq_zero fun p hp ↦ ?_
  rw [mem_filter] at hp
  by_cases h1 : p.1 ∈ F
  · by_cases h2 : p.2 ∈ F
    · exact absurd (hp.2 ▸ hF.union_mem h1 h2) hT
    · simp [uniformOn, h2]
  · simp [uniformOn, h1]

/-- **The union-closed observation.** If `A, B` are uniform on a union-closed family `F`, then
`H(A ∪ B) ≤ H(A)`. -/
theorem entropy_unionDist_le_of_isUnionClosed (hF : PaperLib.Finset.IsUnionClosed F)
    (hne : F.Nonempty) : entropy (unionDist (uniformOn F)) ≤ entropy (uniformOn F) := by
  rw [entropy_uniformOn hne]
  exact entropy_le_log_card F (unionDist_nonneg uniformOn_nonneg)
    (fun T hT ↦ unionDist_uniformOn_eq_zero hF hT) (sum_unionDist (sum_uniformOn hne))

end UniformOn

/-- **Theorem 2.** Let `F ⊆ 2^[n]` be a nonempty union-closed family with `F ≠ {∅}`. Then some
`i ∈ [n]` is contained in at least a `0.01` fraction of the sets of `F`. -/
theorem exists_frequent_element (F : Finset (Finset (Fin n)))
    (hF : PaperLib.Finset.IsUnionClosed F) (hne : F.Nonempty) (hF0 : F ≠ {∅}) :
    ∃ i : Fin n, #F ≤ 100 * #{S ∈ F | i ∈ S} := by
  by_contra hcon
  simp only [not_exists, not_le] at hcon
  have hk : (0 : ℝ) < #F := by exact_mod_cast hne.card_pos
  have hfreq : ∀ i : Fin n, ∑ S with i ∈ S, uniformOn F S ≤ 1 / 100 := by
    intro i
    rw [sum_uniformOn_mem hne, div_le_iff₀ hk]
    have : (100 : ℝ) * #{S ∈ F | i ∈ S} < #F := by exact_mod_cast hcon i
    linarith
  have h1 := entropy_unionDist_ge (uniformOn F) uniformOn_nonneg (sum_uniformOn hne) hfreq
  have h2 := entropy_unionDist_le_of_isUnionClosed hF hne
  rw [entropy_uniformOn hne] at h1 h2
  have hk1 : #F ≤ 1 := by
    by_contra h
    have := log_pos (by exact_mod_cast not_le.1 h : (1 : ℝ) < #F)
    linarith
  obtain ⟨S, hS⟩ := card_eq_one.1 (le_antisymm hk1 hne.card_pos)
  obtain ⟨i, hi⟩ : S.Nonempty := nonempty_iff_ne_empty.2 fun h ↦ hF0 (by rw [hS, h])
  have := hcon i
  rw [hS] at this
  simp [hi] at this

end Papers.arxiv_2211_09055
