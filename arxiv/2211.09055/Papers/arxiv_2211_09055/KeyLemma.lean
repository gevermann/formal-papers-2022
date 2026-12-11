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

public import Mathlib.Analysis.SpecialFunctions.BinaryEntropy
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.SpecialFunctions.Log.Deriv

/-!
# The key lemma (Section 4)

Writing `h = Real.binEntropy` (in nats), this file proves the paper's analytic lemmas:

* `binEntropy_union_ge` (Lemma 2, `lem:l1`): for `p, p' ∈ [0, 0.1]`,
  `h(p + p' - p p') ≥ 1.4 (h(p) + h(p')) / 2`.
* `one_sub_mul_binEntropy_le` (Lemma 3, `lem:l2`): for `p, p' ∈ [0, 1]`,
  `h(p + p' - p p') ≥ (1 - p) h(p')`.
* `key_lemma` (Lemma 1, `lem:l5`, in its "succinct" form): if `q` is a probability vector on a
  finite set, `p_c ∈ [0, 1]` and `∑_c q_c p_c ≤ 0.01`, then
  `∑_{c, c'} q_c q_{c'} h(p_c + p_{c'} - p_c p_{c'}) ≥ 1.26 ∑_c q_c h(p_c)`.
  Its proof is the paper's decomposition into the blocks `C₀ × C₀` (Lemma 4, `lem:l3`),
  `C₀ × C₁` and `C₁ × C₀` (Lemma 5, `lem:l4`), and `C₁ × C₁`.

The numerical core of Lemma 2 is `binEntropy_nine_fifths_mul_ge`:
`h(1.8 m) ≥ 1.4 h(m)` for `m ∈ [0, 0.1]`.
-/

public section

open Finset Real

namespace Papers.arxiv_2211_09055

/-- The numerical core of Lemma 2: `h(1.8 m) ≥ 1.4 h(m)` for `0 ≤ m ≤ 0.1`. -/
theorem binEntropy_nine_fifths_mul_ge {m : ℝ} (hm0 : 0 ≤ m) (hm : m ≤ 1 / 10) :
    7 / 5 * binEntropy m ≤ binEntropy (9 / 5 * m) := by
  rcases hm0.eq_or_lt with rfl | hm0
  · simp
  obtain ⟨y, hy⟩ : ∃ y : ℝ, y = 9 / 5 * m := ⟨_, rfl⟩
  have hy0 : 0 < y := by rw [hy]; positivity
  have hy1 : y ≤ 9 / 50 := by linarith
  have h1y : 0 < 1 - y := by linarith
  have h1m : 0 < 1 - m := by linarith
  -- `log m ≤ -log 10`
  have hL : log m ≤ -log 10 := by
    rw [← log_inv]
    exact log_le_log hm0 (by linarith)
  -- `log y = log (9/5) + log m`
  have hlogy : log y = log (9 / 5) + log m := by rw [hy]; exact log_mul (by norm_num) hm0.ne'
  -- `(1 - m) log (1 - m) ≥ -m`
  have hB : -m ≤ (1 - m) * log (1 - m) := by
    have := one_sub_inv_le_log_of_pos h1m
    calc -m = (1 - m) * (1 - (1 - m)⁻¹) := by field_simp; ring
      _ ≤ _ := mul_le_mul_of_nonneg_left this h1m.le
  -- `-(1 - y) log (1 - y) ≥ (1 - y)(y + y²/2 + y³/3) - y⁴`
  have hA : (1 - y) * (y + y ^ 2 / 2 + y ^ 3 / 3) - y ^ 4 ≤ -((1 - y) * log (1 - y)) := by
    have habs := abs_log_sub_add_sum_range_le (x := y) (by rw [abs_of_pos hy0]; linarith) 3
    simp only [sum_range_succ, sum_range_zero, abs_of_pos hy0] at habs
    have h1 := (abs_le.mp habs).2
    norm_num at h1
    have h2 : log (1 - y) ≤ y ^ 4 / (1 - y) - (y + y ^ 2 / 2 + y ^ 3 / 3) := by linarith
    have h3 := mul_le_mul_of_nonneg_left h2 h1y.le
    rw [mul_sub, mul_div_cancel₀ _ h1y.ne'] at h3
    linarith
  -- `9 log (9/5) ≤ log 2 + 2 log 10`, since `(9/5)^9 ≤ 200`
  have hc : 9 * log (9 / 5) ≤ log 2 + 2 * log 10 := by
    have e1 : 9 * log (9 / 5 : ℝ) = log ((9 / 5) ^ 9) := by rw [log_pow]; norm_num
    have e2 : log 2 + 2 * log 10 = log (2 * 10 ^ 2 : ℝ) := by
      rw [log_mul (by norm_num) (by norm_num), log_pow]; norm_num
    rw [e1, e2]
    exact log_le_log (by norm_num) (by norm_num)
  have hl2 := log_two_lt_d9
  have P1 := mul_le_mul_of_nonneg_left hL hm0.le
  have P2 := mul_le_mul_of_nonneg_left hc hm0.le
  have P3 := mul_le_mul_of_nonneg_left hl2.le hm0.le
  have hpoly : 0 ≤ m * (2613 / 10000 - 162 / 100 * m - 972 / 1000 * m ^ 2 - 14 * m ^ 3) := by
    refine mul_nonneg hm0.le ?_
    have : m ^ 2 ≤ 1 / 100 := by nlinarith
    have : m ^ 3 ≤ 1 / 1000 := by nlinarith
    nlinarith
  simp only [binEntropy_eq_negMulLog_add_negMulLog_one_sub, negMulLog_def]
  rw [← hy, hlogy]
  subst hy
  linarith [pow_nonneg hm0.le 4]

/-- **Lemma 3 (`lem:l2`).** For `p, p' ∈ [0, 1]`, `h(p + p' - p p') ≥ (1 - p) h(p')`. -/
theorem one_sub_mul_binEntropy_le {p p' : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (hp'0 : 0 ≤ p')
    (hp'1 : p' ≤ 1) : (1 - p) * binEntropy p' ≤ binEntropy (p + p' - p * p') := by
  have := strictConcave_binEntropy.concaveOn.2 (x := 1) (y := p') ⟨zero_le_one, le_rfl⟩
    ⟨hp'0, hp'1⟩ hp0 (sub_nonneg.2 hp1) (by ring)
  simp only [smul_eq_mul, binEntropy_one, mul_zero, zero_add, mul_one] at this
  convert this using 2
  ring

/-- **Lemma 2 (`lem:l1`).** For `p, p' ∈ [0, 0.1]`,
`h(p + p' - p p') ≥ 1.4 (h(p) + h(p')) / 2`. -/
theorem binEntropy_union_ge {p p' : ℝ} (hp0 : 0 ≤ p) (hp : p ≤ 1 / 10) (hp'0 : 0 ≤ p')
    (hp' : p' ≤ 1 / 10) : 7 / 10 * (binEntropy p + binEntropy p') ≤
      binEntropy (p + p' - p * p') := by
  set m := (p + p') / 2
  have hconc := strictConcave_binEntropy.concaveOn.2 (⟨hp0, by linarith⟩ : p ∈ Set.Icc 0 1)
    (⟨hp'0, by linarith⟩ : p' ∈ Set.Icc 0 1) (by norm_num : (0 : ℝ) ≤ 1 / 2)
    (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num)
  simp only [smul_eq_mul] at hconc
  have hm : 1 / 2 * p + 1 / 2 * p' = m := by simp only [m]; ring
  rw [hm] at hconc
  have hcore := binEntropy_nine_fifths_mul_ge (m := m) (by positivity) (by simp only [m]; linarith)
  have hpp : p * p' ≤ 1 / 10 * p := by nlinarith
  have hmono : binEntropy (9 / 5 * m) ≤ binEntropy (p + p' - p * p') :=
    binEntropy_strictMonoOn.monotoneOn ⟨by positivity, by simp only [m]; linarith⟩
      ⟨by nlinarith, by nlinarith⟩ (by simp only [m]; nlinarith)
  linarith

/-- Factorisation of a double sum of products. -/
theorem sum_sum_mul_mul {ι : Type*} (s t : Finset ι) (f g : ι → ℝ) (k : ℝ) :
    ∑ c ∈ s, ∑ c' ∈ t, f c * g c' * k = k * ((∑ c ∈ s, f c) * ∑ c' ∈ t, g c') := by
  rw [sum_mul_sum, mul_sum]
  refine sum_congr rfl fun _ _ ↦ ?_
  rw [mul_sum]
  exact sum_congr rfl fun _ _ ↦ by ring

/-- **Lemma 4 (`lem:l3`).** Contribution of the `C₀ × C₀` block in `key_lemma`. -/
theorem key_lemma_C0 {ι : Type*} [Fintype ι] (q p : ι → ℝ) (hq : ∀ c, 0 ≤ q c)
    (hq1 : ∑ c, q c = 1) (hp0 : ∀ c, 0 ≤ p c)
    (hmean : ∑ c, q c * p c ≤ 1 / 100) :
    126 / 100 * ∑ c with p c ≤ 1 / 10, q c * binEntropy (p c) ≤
      ∑ c with p c ≤ 1 / 10, ∑ c' with p c' ≤ 1 / 10,
        q c * q c' * binEntropy (p c + p c' - p c * p c') := by
  classical
  set s0 := univ.filter fun c ↦ p c ≤ 1 / 10
  set s1 := univ.filter fun c ↦ ¬p c ≤ 1 / 10
  set H : ι → ℝ := fun c ↦ binEntropy (p c) with hHd
  set T : ι → ι → ℝ := fun c c' ↦ q c * q c' * binEntropy (p c + p c' - p c * p c') with hTd
  set Q0 := ∑ c ∈ s0, q c with hQ0d
  set Q1 := ∑ c ∈ s1, q c with hQ1d
  set S0 := ∑ c ∈ s0, q c * H c with hS0d
  have hQ : Q0 + Q1 = 1 := by rw [← hq1]; exact sum_filter_add_sum_filter_not _ _ _
  have hS0 : 0 ≤ S0 := sum_nonneg fun c hc ↦
    mul_nonneg (hq c) (binEntropy_nonneg (hp0 c) (by linarith [(mem_filter.1 hc).2]))
  have hQ0 : 9 / 10 ≤ Q0 := by
    have h1 : ∑ c ∈ s1, q c * (1 / 10) ≤ ∑ c ∈ s1, q c * p c :=
      sum_le_sum fun c hc ↦ mul_le_mul_of_nonneg_left
        (le_of_lt (not_le.1 (mem_filter.1 hc).2)) (hq c)
    have h2 : ∑ c ∈ s1, q c * p c ≤ ∑ c, q c * p c :=
      sum_le_sum_of_subset_of_nonneg (filter_subset _ _)
        fun c _ _ ↦ mul_nonneg (hq c) (hp0 c)
    rw [← sum_mul] at h1
    linarith
  have hb00 : 7 / 5 * Q0 * S0 ≤ ∑ c ∈ s0, ∑ c' ∈ s0, T c c' := by
    have hle : ∀ c ∈ s0, ∀ c' ∈ s0,
        q c * H c * q c' * (7 / 10) + q c * (q c' * H c') * (7 / 10) ≤ T c c' := by
      intro c hc c' hc'
      have := mul_le_mul_of_nonneg_left (binEntropy_union_ge (hp0 c) (mem_filter.1 hc).2
        (hp0 c') (mem_filter.1 hc').2) (mul_nonneg (hq c) (hq c'))
      simp only [hTd, hHd] at this ⊢
      linarith
    have heq : ∑ c ∈ s0, ∑ c' ∈ s0,
        (q c * H c * q c' * (7 / 10) + q c * (q c' * H c') * (7 / 10)) = 7 / 5 * Q0 * S0 := by
      simp only [sum_add_distrib]
      rw [sum_sum_mul_mul, sum_sum_mul_mul (f := q) (g := fun c' ↦ q c' * H c'), ← hS0d, ← hQ0d]
      ring
    rw [← heq]
    exact sum_le_sum fun c hc ↦ sum_le_sum fun c' hc' ↦ hle c hc c' hc'
  have : 126 / 100 * S0 ≤ 7 / 5 * Q0 * S0 := by nlinarith
  exact this.trans hb00

/-- **Lemma 5 (`lem:l4`).** Contribution of the `C₀ × C₁` and `C₁ × C₀` blocks in `key_lemma`. -/
theorem key_lemma_C0_C1 {ι : Type*} [Fintype ι] (q p : ι → ℝ) (hq : ∀ c, 0 ≤ q c)
    (hq1 : ∑ c, q c = 1) (hp0 : ∀ c, 0 ≤ p c) (hp1 : ∀ c, p c ≤ 1)
    (hmean : ∑ c, q c * p c ≤ 1 / 100) :
    162 / 100 * ∑ c with 1 / 10 < p c, q c * binEntropy (p c) ≤
      2 * ∑ c with p c ≤ 1 / 10, ∑ c' with 1 / 10 < p c',
        q c * q c' * binEntropy (p c + p c' - p c * p c') := by
  classical
  set s0 := univ.filter fun c ↦ p c ≤ 1 / 10
  set s1 := univ.filter fun c ↦ 1 / 10 < p c
  set H : ι → ℝ := fun c ↦ binEntropy (p c) with hHd
  set T : ι → ι → ℝ := fun c c' ↦ q c * q c' * binEntropy (p c + p c' - p c * p c') with hTd
  set Q0 := ∑ c ∈ s0, q c with hQ0d
  set Q1 := ∑ c ∈ s1, q c with hQ1d
  set S1 := ∑ c ∈ s1, q c * H c with hS1d
  have hQ : Q0 + Q1 = 1 := by
    have hs1 : s1 = univ.filter fun c ↦ ¬p c ≤ 1 / 10 := by
      ext c; simp [s1, not_le]
    rw [← hq1, hQ0d, hQ1d, hs1]
    exact sum_filter_add_sum_filter_not _ _ _
  have hS1 : 0 ≤ S1 := sum_nonneg fun c _ ↦
    mul_nonneg (hq c) (binEntropy_nonneg (hp0 c) (hp1 c))
  have hQ0 : 9 / 10 ≤ Q0 := by
    have h1 : ∑ c ∈ s1, q c * (1 / 10) ≤ ∑ c ∈ s1, q c * p c :=
      sum_le_sum fun c hc ↦ mul_le_mul_of_nonneg_left (le_of_lt (mem_filter.1 hc).2) (hq c)
    have h2 : ∑ c ∈ s1, q c * p c ≤ ∑ c, q c * p c :=
      sum_le_sum_of_subset_of_nonneg (filter_subset _ _)
        fun c _ _ ↦ mul_nonneg (hq c) (hp0 c)
    rw [← sum_mul] at h1
    linarith
  have hE : ∑ c ∈ s0, ∑ c' ∈ s1, q c * (q c' * H c') * (9 / 10) = 9 / 10 * Q0 * S1 := by
    rw [sum_sum_mul_mul (f := q) (g := fun c' ↦ q c' * H c'), ← hS1d, ← hQ0d]
    ring
  have hb01 : 9 / 10 * Q0 * S1 ≤ ∑ c ∈ s0, ∑ c' ∈ s1, T c c' := by
    have hle : ∀ c ∈ s0, ∀ c' ∈ s1, q c * (q c' * H c') * (9 / 10) ≤ T c c' := by
      intro c hc c' _
      have h1 := one_sub_mul_binEntropy_le (hp0 c) (hp1 c) (hp0 c') (hp1 c')
      have h2 : 9 / 10 * H c' ≤ (1 - p c) * H c' :=
        mul_le_mul_of_nonneg_right (by linarith [(mem_filter.1 hc).2])
          (binEntropy_nonneg (hp0 c') (hp1 c'))
      have := mul_le_mul_of_nonneg_left (h2.trans h1) (mul_nonneg (hq c) (hq c'))
      simp only [hTd, hHd] at this ⊢
      linarith
    rw [← hE]
    exact sum_le_sum fun c hc ↦ sum_le_sum fun c' hc' ↦ hle c hc c' hc'
  have : 162 / 100 * S1 ≤ 2 * (9 / 10 * Q0 * S1) := by nlinarith
  exact this.trans (by linarith)

/-- **Lemma 1 (`lem:l5`), succinct form.** Let `q` be a probability vector on a finite set and
`p_c ∈ [0, 1]` with `∑_c q_c p_c ≤ 0.01`. Then
`∑_{c, c'} q_c q_{c'} h(p_c + p_{c'} - p_c p_{c'}) ≥ 1.26 ∑_c q_c h(p_c)`. -/
theorem key_lemma {ι : Type*} [Fintype ι] (q p : ι → ℝ) (hq : ∀ c, 0 ≤ q c)
    (hq1 : ∑ c, q c = 1) (hp0 : ∀ c, 0 ≤ p c) (hp1 : ∀ c, p c ≤ 1)
    (hmean : ∑ c, q c * p c ≤ 1 / 100) :
    126 / 100 * ∑ c, q c * binEntropy (p c) ≤
      ∑ c, ∑ c', q c * q c' * binEntropy (p c + p c' - p c * p c') := by
  classical
  set s0 := univ.filter fun c ↦ p c ≤ 1 / 10
  set s1 := univ.filter fun c ↦ ¬p c ≤ 1 / 10
  set H : ι → ℝ := fun c ↦ binEntropy (p c) with hHd
  set T : ι → ι → ℝ := fun c c' ↦ q c * q c' * binEntropy (p c + p c' - p c * p c') with hTd
  have hH : ∀ c, 0 ≤ H c := fun c ↦ binEntropy_nonneg (hp0 c) (hp1 c)
  have hT : ∀ c c', 0 ≤ T c c' := fun c c' ↦ mul_nonneg (mul_nonneg (hq c) (hq c'))
    (binEntropy_nonneg (by nlinarith [hp0 c, hp0 c', hp1 c, hp1 c'])
      (by nlinarith [hp0 c, hp0 c', hp1 c, hp1 c']))
  set Q0 := ∑ c ∈ s0, q c with hQ0d
  set Q1 := ∑ c ∈ s1, q c with hQ1d
  set S0 := ∑ c ∈ s0, q c * H c with hS0d
  set S1 := ∑ c ∈ s1, q c * H c with hS1d
  have hQ : Q0 + Q1 = 1 := by rw [← hq1]; exact sum_filter_add_sum_filter_not _ _ _
  have hS : S0 + S1 = ∑ c, q c * H c := sum_filter_add_sum_filter_not _ _ _
  have hS0 : 0 ≤ S0 := sum_nonneg fun c _ ↦ mul_nonneg (hq c) (hH c)
  have hS1 : 0 ≤ S1 := sum_nonneg fun c _ ↦ mul_nonneg (hq c) (hH c)
  -- Markov's inequality: `Pr[C₁] ≤ 0.1`, hence `Pr[C₀] ≥ 0.9`.
  have hQ0 : 9 / 10 ≤ Q0 := by
    have h1 : ∑ c ∈ s1, q c * (1 / 10) ≤ ∑ c ∈ s1, q c * p c :=
      sum_le_sum fun c hc ↦ mul_le_mul_of_nonneg_left
        (le_of_lt (not_le.1 (mem_filter.1 hc).2)) (hq c)
    have h2 : ∑ c ∈ s1, q c * p c ≤ ∑ c, q c * p c :=
      sum_le_sum_of_subset_of_nonneg (filter_subset _ _)
        fun c _ _ ↦ mul_nonneg (hq c) (hp0 c)
    rw [← sum_mul] at h1
    linarith
  -- Splitting the double sum into four blocks.
  have hsplit : ∑ c, ∑ c', T c c' =
      (∑ c ∈ s0, ∑ c' ∈ s0, T c c' + ∑ c ∈ s0, ∑ c' ∈ s1, T c c') +
      (∑ c ∈ s1, ∑ c' ∈ s0, T c c' + ∑ c ∈ s1, ∑ c' ∈ s1, T c c') := by
    rw [← sum_add_distrib, ← sum_add_distrib, sum_filter_add_sum_filter_not]
    exact sum_congr rfl fun c _ ↦ (sum_filter_add_sum_filter_not _ _ _).symm
  -- Lemma 4 (`lem:l3`): the block `C₀ × C₀`.
  have hb00 : 7 / 5 * Q0 * S0 ≤ ∑ c ∈ s0, ∑ c' ∈ s0, T c c' := by
    have hle : ∀ c ∈ s0, ∀ c' ∈ s0,
        q c * H c * q c' * (7 / 10) + q c * (q c' * H c') * (7 / 10) ≤ T c c' := by
      intro c hc c' hc'
      have := mul_le_mul_of_nonneg_left (binEntropy_union_ge (hp0 c) (mem_filter.1 hc).2
        (hp0 c') (mem_filter.1 hc').2) (mul_nonneg (hq c) (hq c'))
      simp only [hTd, hHd] at this ⊢
      linarith
    have heq : ∑ c ∈ s0, ∑ c' ∈ s0,
        (q c * H c * q c' * (7 / 10) + q c * (q c' * H c') * (7 / 10)) = 7 / 5 * Q0 * S0 := by
      simp only [sum_add_distrib]
      rw [sum_sum_mul_mul, sum_sum_mul_mul (f := q) (g := fun c' ↦ q c' * H c'), ← hS0d, ← hQ0d]
      ring
    rw [← heq]
    exact sum_le_sum fun c hc ↦ sum_le_sum fun c' hc' ↦ hle c hc c' hc'
  -- Lemma 5 (`lem:l4`): the blocks `C₀ × C₁` and `C₁ × C₀`.
  have hE : ∑ c ∈ s0, ∑ c' ∈ s1, q c * (q c' * H c') * (9 / 10) = 9 / 10 * Q0 * S1 := by
    rw [sum_sum_mul_mul (f := q) (g := fun c' ↦ q c' * H c'), ← hS1d, ← hQ0d]
    ring
  have hb01 : 9 / 10 * Q0 * S1 ≤ ∑ c ∈ s0, ∑ c' ∈ s1, T c c' := by
    have hle : ∀ c ∈ s0, ∀ c' ∈ s1, q c * (q c' * H c') * (9 / 10) ≤ T c c' := by
      intro c hc c' _
      have h1 := one_sub_mul_binEntropy_le (hp0 c) (hp1 c) (hp0 c') (hp1 c')
      have h2 : 9 / 10 * H c' ≤ (1 - p c) * H c' :=
        mul_le_mul_of_nonneg_right (by linarith [(mem_filter.1 hc).2]) (hH c')
      have := mul_le_mul_of_nonneg_left (h2.trans h1) (mul_nonneg (hq c) (hq c'))
      simp only [hTd, hHd] at this ⊢
      linarith
    rw [← hE]
    exact sum_le_sum fun c hc ↦ sum_le_sum fun c' hc' ↦ hle c hc c' hc'
  have hb10 : 9 / 10 * Q0 * S1 ≤ ∑ c ∈ s1, ∑ c' ∈ s0, T c c' := by
    have hle : ∀ c ∈ s1, ∀ c' ∈ s0, q c' * (q c * H c) * (9 / 10) ≤ T c c' := by
      intro c _ c' hc'
      have h1 := one_sub_mul_binEntropy_le (hp0 c') (hp1 c') (hp0 c) (hp1 c)
      have h2 : 9 / 10 * H c ≤ (1 - p c') * H c :=
        mul_le_mul_of_nonneg_right (by linarith [(mem_filter.1 hc').2]) (hH c)
      have := mul_le_mul_of_nonneg_left (h2.trans h1) (mul_nonneg (hq c) (hq c'))
      have e : p c' + p c - p c' * p c = p c + p c' - p c * p c' := by ring
      rw [e] at this
      simp only [hTd, hHd] at this ⊢
      linarith
    rw [← hE, sum_comm]
    exact sum_le_sum fun c hc ↦ sum_le_sum fun c' hc' ↦ hle c hc c' hc'
  have hb11 : 0 ≤ ∑ c ∈ s1, ∑ c' ∈ s1, T c c' :=
    sum_nonneg fun c _ ↦ sum_nonneg fun c' _ ↦ hT c c'
  have hfin : 126 / 100 * (S0 + S1) ≤
      7 / 5 * Q0 * S0 + 9 / 10 * Q0 * S1 + 9 / 10 * Q0 * S1 := by
    nlinarith
  rw [← hS]
  change 126 / 100 * (S0 + S1) ≤ ∑ c, ∑ c', T c c'
  linarith

end Papers.arxiv_2211_09055
