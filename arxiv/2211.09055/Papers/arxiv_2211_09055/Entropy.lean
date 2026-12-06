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
import Mathlib.Analysis.Convex.Jensen
import Mathlib.Algebra.BigOperators.Field

/-!
# Finite Shannon entropy via fibers

Discrete random variables are modelled by real weights `ν : α → ℝ` on a finite sample space
`α` (nonnegative, summing to `1` where needed), and a random variable `f(X)` by a function
`f : α → β`. Entropy is measured in nats (`Real.negMulLog`); the paper's base-2 logarithm only
rescales every entropy by `1 / log 2`, which does not affect the paper's (homogeneous)
inequalities.

* `fiberMass ν f c = Pr[f(X) = c]`, `condMass ν f b c = Pr[f(X) = c ∧ b(X)]`.
* `fiberEnt ν f = H(f(X))` and `entropy ν = H(X)`.
* `condBinEnt ν f b = H(1_{b(X)} | f(X)) = ∑_c Pr[f(X) = c] · h(Pr[b(X) | f(X) = c])`.

The main facts are the binary chain rule `fiberEnt_pair` (`H(f, 1_b) = H(f) + H(1_b | f)`),
the kernel invariance `fiberEnt_congr`, the conditioning inequality `condBinEnt_le_comp`
(`H(1_b | f) ≤ H(1_b | g ∘ f)`, property (2) of the paper's preliminaries for binary
variables), pushforward invariance `condBinEnt_push`, and the maximum-entropy bound
`entropy_le_log_card`.
-/

public section

open Finset Real

namespace Papers.arxiv_2211_09055

variable {α β γ : Type*} [Fintype α] [DecidableEq β] [DecidableEq γ]

/-- The mass `Pr[f(X) = c]` of the fiber of `f` over `c`. -/
noncomputable def fiberMass (ν : α → ℝ) (f : α → β) (c : β) : ℝ := ∑ x with f x = c, ν x

theorem fiberMass_def (ν : α → ℝ) (f : α → β) (c : β) :
    fiberMass ν f c = ∑ x with f x = c, ν x := by
  rw [fiberMass]

/-- The mass `Pr[f(X) = c ∧ b(X)]`. -/
noncomputable def condMass (ν : α → ℝ) (f : α → β) (b : α → Prop) [DecidablePred b] (c : β) :
    ℝ :=
  ∑ x with f x = c ∧ b x, ν x

theorem condMass_def (ν : α → ℝ) (f : α → β) (b : α → Prop) [DecidablePred b] (c : β) :
    condMass ν f b c = ∑ x with f x = c ∧ b x, ν x := by
  rw [condMass]

/-- The Shannon entropy (in nats) of a weight function. -/
noncomputable def entropy (ν : α → ℝ) : ℝ := ∑ x, negMulLog (ν x)

theorem entropy_def (ν : α → ℝ) : entropy ν = ∑ x, negMulLog (ν x) := by
  rw [entropy]

/-- The entropy `H(f(X))` of the pushforward of `ν` along `f`. -/
noncomputable def fiberEnt [Fintype β] (ν : α → ℝ) (f : α → β) : ℝ :=
  ∑ c, negMulLog (fiberMass ν f c)

theorem fiberEnt_def [Fintype β] (ν : α → ℝ) (f : α → β) :
    fiberEnt ν f = ∑ c, negMulLog (fiberMass ν f c) := by
  rw [fiberEnt]

/-- The conditional entropy `H(1_{b(X)} | f(X))` of the indicator of `b` given `f(X)`. -/
noncomputable def condBinEnt [Fintype β] (ν : α → ℝ) (f : α → β) (b : α → Prop)
    [DecidablePred b] : ℝ :=
  ∑ c, fiberMass ν f c * binEntropy (condMass ν f b c / fiberMass ν f c)

theorem condBinEnt_def [Fintype β] (ν : α → ℝ) (f : α → β) (b : α → Prop) [DecidablePred b] :
    condBinEnt ν f b =
      ∑ c, fiberMass ν f c * binEntropy (condMass ν f b c / fiberMass ν f c) := by
  rw [condBinEnt]

variable {ν : α → ℝ}

theorem fiberMass_nonneg (hν : ∀ x, 0 ≤ ν x) (f : α → β) (c : β) : 0 ≤ fiberMass ν f c :=
  sum_nonneg fun x _ ↦ hν x

theorem condMass_nonneg (hν : ∀ x, 0 ≤ ν x) (f : α → β) (b : α → Prop) [DecidablePred b]
    (c : β) : 0 ≤ condMass ν f b c :=
  sum_nonneg fun x _ ↦ hν x

theorem condMass_le_fiberMass (hν : ∀ x, 0 ≤ ν x) (f : α → β) (b : α → Prop)
    [DecidablePred b] (c : β) : condMass ν f b c ≤ fiberMass ν f c := by
  rw [condMass, fiberMass]
  refine sum_le_sum_of_subset_of_nonneg (fun x hx ↦ ?_) fun x _ _ ↦ hν x
  simp only [mem_filter, mem_univ, true_and] at hx ⊢
  exact hx.1

variable [Fintype β]

theorem sum_fiberMass (ν : α → ℝ) (f : α → β) : ∑ c, fiberMass ν f c = ∑ x, ν x := by
  simp only [fiberMass]
  exact sum_fiberwise univ f ν

theorem sum_condMass (ν : α → ℝ) (f : α → β) (b : α → Prop) [DecidablePred b] :
    ∑ c, condMass ν f b c = ∑ x with b x, ν x := by
  rw [← sum_fiberwise (univ.filter b) f ν]
  refine sum_congr rfl fun c _ ↦ ?_
  rw [condMass, filter_filter]
  exact sum_congr (by ext x; simp [and_comm]) fun _ _ ↦ rfl

omit [Fintype β] in
/-- The complementary mass: `Pr[f(X) = c ∧ ¬b(X)] = Pr[f(X) = c] - Pr[f(X) = c ∧ b(X)]`. -/
theorem sum_filter_not_eq (ν : α → ℝ) (f : α → β) (b : α → Prop) [DecidablePred b] (c : β) :
    ∑ x with f x = c ∧ ¬b x, ν x = fiberMass ν f c - condMass ν f b c := by
  rw [fiberMass, condMass, ← sum_filter_add_sum_filter_not (univ.filter (f · = c)) b,
    filter_filter, filter_filter]
  ring

/-- The pointwise formula `H(f(X)) = -∑_x ν(x) log Pr[f(X) = f(x)]`. -/
theorem fiberEnt_eq_sum (ν : α → ℝ) (f : α → β) :
    fiberEnt ν f = ∑ x, -(ν x * log (fiberMass ν f (f x))) := by
  rw [fiberEnt, ← sum_fiberwise univ f fun x ↦ -(ν x * log (fiberMass ν f (f x)))]
  refine sum_congr rfl fun c _ ↦ ?_
  have h : ∀ x ∈ univ.filter (f · = c),
      -(ν x * log (fiberMass ν f (f x))) = -(ν x * log (fiberMass ν f c)) := by
    intro x hx
    rw [(mem_filter.1 hx).2]
  rw [sum_congr rfl h, sum_neg_distrib, ← sum_mul, negMulLog, neg_mul]
  congr 2

/-- `H(f(X))` only depends on the partition of `α` into the fibers of `f`. -/
theorem fiberEnt_congr [Fintype γ] (ν : α → ℝ) {f : α → β} {g : α → γ}
    (h : ∀ x y, f x = f y ↔ g x = g y) : fiberEnt ν f = fiberEnt ν g := by
  rw [fiberEnt_eq_sum, fiberEnt_eq_sum]
  refine sum_congr rfl fun x _ ↦ ?_
  rw [fiberMass, fiberMass, filter_congr fun y _ ↦ h y x]

/-- The entropy of a constant random variable is `negMulLog` of the total mass. -/
theorem fiberEnt_of_const (ν : α → ℝ) {f : α → β} (h : ∀ x y, f x = f y) :
    fiberEnt ν f = negMulLog (∑ x, ν x) := by
  rw [fiberEnt_eq_sum]
  have hm : ∀ x, fiberMass ν f (f x) = ∑ y, ν y := by
    intro x
    rw [fiberMass, filter_true_of_mem fun y _ ↦ h y x]
  simp only [hm, ← sum_mul, ← neg_mul, negMulLog]
  rw [sum_neg_distrib]

/-- The entropy of an injective function of `X` is `H(X)`. -/
theorem fiberEnt_of_injective (ν : α → ℝ) {f : α → β} (hf : Function.Injective f) :
    fiberEnt ν f = entropy ν := by
  rw [fiberEnt_eq_sum, entropy]
  refine sum_congr rfl fun x _ ↦ ?_
  have : fiberMass ν f (f x) = ν x := by
    rw [fiberMass, sum_filter, sum_eq_single x (fun y _ hy ↦ by simp [hf.ne hy]) (by simp)]
    simp
  rw [this, negMulLog, neg_mul]

/-- The two-point identity behind the binary chain rule:
`negMulLog a + negMulLog (m - a) = negMulLog m + m h(a / m)` for `0 ≤ a ≤ m`. -/
theorem negMulLog_add_negMulLog_sub {a m : ℝ} (ha : 0 ≤ a) (ham : a ≤ m) :
    negMulLog a + negMulLog (m - a) = negMulLog m + m * binEntropy (a / m) := by
  rcases (ha.trans ham).eq_or_lt with rfl | hm
  · obtain rfl : a = 0 := le_antisymm ham ha
    simp
  set t := a / m
  have h1 : a = t * m := by simp only [t]; field_simp
  have h2 : m - a = (1 - t) * m := by simp only [t]; field_simp
  rw [show negMulLog a + negMulLog (m - a) = negMulLog (t * m) + negMulLog ((1 - t) * m) by
    rw [← h1, ← h2], negMulLog_mul, negMulLog_mul, binEntropy_eq_negMulLog_add_negMulLog_one_sub]
  ring

/-- **Binary chain rule.** `H(f(X), 1_{b(X)}) = H(f(X)) + H(1_{b(X)} | f(X))`. -/
theorem fiberEnt_pair (hν : ∀ x, 0 ≤ ν x) (f : α → β) (b : α → Prop) [DecidablePred b] :
    fiberEnt ν (fun x ↦ (f x, decide (b x))) = fiberEnt ν f + condBinEnt ν f b := by
  have htrue : ∀ c, fiberMass ν (fun x ↦ (f x, decide (b x))) (c, true) = condMass ν f b c := by
    intro c
    rw [fiberMass, condMass]
    exact sum_congr (by ext x; simp) fun _ _ ↦ rfl
  have hfalse : ∀ c, fiberMass ν (fun x ↦ (f x, decide (b x))) (c, false) =
      fiberMass ν f c - condMass ν f b c := by
    intro c
    rw [← sum_filter_not_eq, fiberMass]
    exact sum_congr (by ext x; simp) fun _ _ ↦ rfl
  rw [fiberEnt, Fintype.sum_prod_type, fiberEnt, condBinEnt, ← sum_add_distrib]
  refine sum_congr rfl fun c _ ↦ ?_
  rw [Fintype.sum_bool, htrue, hfalse]
  exact negMulLog_add_negMulLog_sub (condMass_nonneg hν f b c)
    (condMass_le_fiberMass hν f b c)

/-- Weighted Jensen inequality for the binary entropy, with unnormalised weights:
`∑ w_c h(a_c / w_c) ≤ (∑ w_c) h((∑ a_c) / (∑ w_c))` whenever `0 ≤ a_c ≤ w_c`. -/
theorem sum_mul_binEntropy_le {ι : Type*} (s : Finset ι) (w a : ι → ℝ) (ha : ∀ c ∈ s, 0 ≤ a c)
    (haw : ∀ c ∈ s, a c ≤ w c) :
    ∑ c ∈ s, w c * binEntropy (a c / w c) ≤
      (∑ c ∈ s, w c) * binEntropy ((∑ c ∈ s, a c) / ∑ c ∈ s, w c) := by
  have hw : ∀ c ∈ s, 0 ≤ w c := fun c hc ↦ (ha c hc).trans (haw c hc)
  rcases (sum_nonneg hw).eq_or_lt with hW | hW
  · have h0 : ∀ c ∈ s, w c = 0 := (sum_eq_zero_iff_of_nonneg hw).1 hW.symm
    rw [← hW, zero_mul]
    exact (sum_eq_zero fun c hc ↦ by rw [h0 c hc, zero_mul]).le
  set W := ∑ c ∈ s, w c
  have hmem : ∀ c ∈ s, a c / w c ∈ Set.Icc (0 : ℝ) 1 := fun c hc ↦
    ⟨div_nonneg (ha c hc) (hw c hc), div_le_one_of_le₀ (haw c hc) (hw c hc)⟩
  have key := strictConcave_binEntropy.concaveOn.le_map_sum (t := s) (w := fun c ↦ w c / W)
    (p := fun c ↦ a c / w c) (fun c hc ↦ div_nonneg (hw c hc) hW.le)
    (by rw [← sum_div, div_self hW.ne']) hmem
  have hpt : ∀ c ∈ s, (w c / W) • (a c / w c) = a c / W := by
    intro c hc
    rcases (hw c hc).eq_or_lt with h | h
    · have : a c = 0 := le_antisymm (h ▸ haw c hc) (ha c hc)
      simp [← h, this]
    · rw [smul_eq_mul]
      field_simp
  rw [sum_congr rfl hpt, ← sum_div] at key
  have hlhs : ∑ c ∈ s, w c * binEntropy (a c / w c) =
      W * ∑ c ∈ s, (w c / W) • binEntropy (a c / w c) := by
    rw [mul_sum]
    refine sum_congr rfl fun c _ ↦ ?_
    rw [smul_eq_mul]
    field_simp
  rw [hlhs]
  exact mul_le_mul_of_nonneg_left key hW.le

/-- Fiberwise regrouping of a pushforward:
`∑_{y : Q y} ∑_{x : φ x = y ∧ R x} ρ x = ∑_{x : Q (φ x) ∧ R x} ρ x`. -/
theorem sum_filter_push {δ : Type*} [Fintype δ] (ρ : δ → ℝ) (φ : δ → β)
    (Q : β → Prop) [DecidablePred Q] (R : δ → Prop) [DecidablePred R] :
    ∑ y with Q y, ∑ x with φ x = y ∧ R x, ρ x = ∑ x with Q (φ x) ∧ R x, ρ x := by
  rw [← sum_fiberwise_of_maps_to (s := univ.filter fun x ↦ Q (φ x) ∧ R x) (t := univ.filter Q)
    (g := φ) (fun x hx ↦ by simp only [mem_filter, mem_univ, true_and] at hx ⊢; exact hx.1)]
  refine sum_congr rfl fun y hy ↦ sum_congr ?_ fun _ _ ↦ rfl
  simp only [mem_filter, mem_univ, true_and] at hy
  ext x
  simp only [mem_filter, mem_univ, true_and]
  constructor
  · rintro ⟨rfl, h⟩
    exact ⟨⟨hy, h⟩, rfl⟩
  · rintro ⟨⟨_, h⟩, rfl⟩
    exact ⟨rfl, h⟩

theorem fiberMass_push {δ : Type*} [Fintype δ] (ρ : δ → ℝ) (φ : δ → β) (f : β → γ) (c : γ) :
    fiberMass (fiberMass ρ φ) f c = fiberMass ρ (fun x ↦ f (φ x)) c := by
  simp only [fiberMass]
  simpa using sum_filter_push ρ φ (f · = c) fun _ ↦ True

theorem condMass_push {δ : Type*} [Fintype δ] (ρ : δ → ℝ) (φ : δ → β) (f : β → γ)
    (b : β → Prop) [DecidablePred b] (c : γ) :
    condMass (fiberMass ρ φ) f b c = condMass ρ (fun x ↦ f (φ x)) (fun x ↦ b (φ x)) c := by
  simp only [condMass, fiberMass]
  simpa using sum_filter_push ρ φ (fun y ↦ f y = c ∧ b y) fun _ ↦ True

/-- Conditional entropies can be computed on the original sample space of a pushforward. -/
theorem condBinEnt_push [Fintype γ] {δ : Type*} [Fintype δ] (ρ : δ → ℝ) (φ : δ → β) (f : β → γ)
    (b : β → Prop) [DecidablePred b] :
    condBinEnt (fiberMass ρ φ) f b = condBinEnt ρ (fun x ↦ f (φ x)) (fun x ↦ b (φ x)) := by
  simp only [condBinEnt, fiberMass_push, condMass_push]

/-- **Conditioning on less increases entropy** (for a binary variable):
`H(1_b | f(X)) ≤ H(1_b | g(f(X)))`. -/
theorem condBinEnt_le_comp [Fintype γ] (hν : ∀ x, 0 ≤ ν x) (f : α → β) (g : β → γ) (b : α → Prop)
    [DecidablePred b] : condBinEnt ν f b ≤ condBinEnt ν (fun x ↦ g (f x)) b := by
  have hM : ∀ d, fiberMass ν (fun x ↦ g (f x)) d = ∑ c with g c = d, fiberMass ν f c := by
    intro d
    simp only [fiberMass]
    simpa using (sum_filter_push ν f (g · = d) fun _ ↦ True).symm
  have hC : ∀ d, condMass ν (fun x ↦ g (f x)) b d = ∑ c with g c = d, condMass ν f b c := by
    intro d
    simp only [condMass]
    exact (sum_filter_push ν f (g · = d) b).symm
  rw [condBinEnt, condBinEnt, ← sum_fiberwise univ g]
  refine sum_le_sum fun d _ ↦ ?_
  rw [hM, hC]
  exact sum_mul_binEntropy_le _ _ _ (fun c _ ↦ condMass_nonneg hν f b c)
    fun c _ ↦ condMass_le_fiberMass hν f b c

/-- **Maximum entropy.** A distribution supported on `s` has entropy at most `log |s|`. -/
theorem entropy_le_log_card (s : Finset α) (hν : ∀ x, 0 ≤ ν x) (hsupp : ∀ x ∉ s, ν x = 0)
    (h1 : ∑ x, ν x = 1) : entropy ν ≤ log #s := by
  have hsub : ∀ φ : ℝ → ℝ, φ 0 = 0 → ∑ x, φ (ν x) = ∑ x ∈ s, φ (ν x) := fun φ hφ ↦
    (sum_subset (subset_univ s) fun x _ hx ↦ by rw [hsupp x hx, hφ]).symm
  have h1s : ∑ x ∈ s, ν x = 1 := by rw [← h1]; exact (hsub id rfl).symm
  have hs : s.Nonempty := by
    by_contra h
    rw [not_nonempty_iff_eq_empty.1 h, sum_empty] at h1s
    exact zero_ne_one h1s
  have hk : (0 : ℝ) < #s := by exact_mod_cast hs.card_pos
  have key := concaveOn_negMulLog.le_map_sum (t := s) (w := fun _ ↦ (#s : ℝ)⁻¹) (p := ν)
    (fun _ _ ↦ by positivity) (by rw [sum_const, nsmul_eq_mul, mul_inv_cancel₀ hk.ne'])
    fun x _ ↦ Set.mem_Ici.2 (hν x)
  simp only [smul_eq_mul, ← mul_sum, h1s, mul_one] at key
  rw [entropy, hsub negMulLog negMulLog_zero]
  have hval : negMulLog (#s : ℝ)⁻¹ = (#s : ℝ)⁻¹ * log #s := by
    rw [negMulLog, log_inv]
    ring
  rw [hval] at key
  have := mul_le_mul_of_nonneg_left key hk.le
  rwa [← mul_assoc, ← mul_assoc, mul_inv_cancel₀ hk.ne', one_mul, one_mul] at this

end Papers.arxiv_2211_09055
