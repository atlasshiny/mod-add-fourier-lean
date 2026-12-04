import Mathlib.Tactic
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Data.ZMod.Basic
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring
import ModAddFourierLean.Common
import ModAddFourierLean.Tier1
import ModAddFourierLean.Tier3

open scoped BigOperators
open ModAddFourierLean.Tier3

namespace ModAddFourierLean.Tier2

noncomputable section

/-- Ablation retains only the surviving frequency set. -/
def ablatedLogit
    (p : ℕ) (S : Finset ℕ) :
    ZMod p → ZMod p → ZMod p → ℝ :=
  fourierLogit p S

/-- Any nonempty subset of a coprime frequency set retains
    noiseless strict correctness. -/
theorem ablatedLogit_hasStrictMargin
    (p : ℕ) [Fact (0 < p)]
    (K S : Finset ℕ)
    (hSK : S ⊆ K)
    (hS : S.Nonempty)
    (hcop : ∀ k ∈ K, Nat.Coprime k p) :
    HasStrictMargin (ablatedLogit p S) := by
  exact fourierLogit_hasStrictMargin p S hS
    (fun k hk => hcop k (hSK hk))

/-- A nonempty surviving subset has a positive uniform margin. -/
theorem ablatedLogit_exists_positiveMargin
    (p : ℕ) [Fact (0 < p)]
    (K S : Finset ℕ)
    (hSK : S ⊆ K)
    (hS : S.Nonempty)
    (hcop : ∀ k ∈ K, Nat.Coprime k p) :
    ∃ γS : ℝ, 0 < γS ∧
      HasMarginAtLeast (ablatedLogit p S) γS := by
  exact fourierLogit_hasMarginAtLeast p S hS
    (fun k hk => hcop k (hSK hk))

/-- Removing each frequency changes a score gap by at most two.
    No coprimality assumption is needed for this bound. -/
lemma ablatedLogit_gap_change_abs_le
    (p : ℕ) (K S : Finset ℕ)
    (hSK : S ⊆ K)
    (a b c : ZMod p) :
    |(fourierLogit p K a b (a + b) -
        fourierLogit p K a b c) -
      (ablatedLogit p S a b (a + b) -
        ablatedLogit p S a b c)|
      ≤ 2 * ((K \ S).card : ℝ) := by
  classical
  let T : ℕ → ℝ := fun k =>
    Real.cos (freqAngle p k * ((a.val : ℝ) + (b.val : ℝ) - ((a + b).val : ℝ)))
  let W : ℕ → ℝ := fun k =>
    Real.cos (freqAngle p k * ((a.val : ℝ) + (b.val : ℝ) - (c.val : ℝ)))
  have hKtrue : fourierLogit p K a b (a + b) = ∑ k ∈ K, T k := by
    rw [fourierLogit_eq_sum_cos_sub]
  have hKwrong : fourierLogit p K a b c = ∑ k ∈ K, W k := by
    rw [fourierLogit_eq_sum_cos_sub]
  have hStrue : ablatedLogit p S a b (a + b) = ∑ k ∈ S, T k := by
    rw [ablatedLogit, fourierLogit_eq_sum_cos_sub]
  have hSwrong : ablatedLogit p S a b c = ∑ k ∈ S, W k := by
    rw [ablatedLogit, fourierLogit_eq_sum_cos_sub]
  rw [hKtrue, hKwrong, hStrue, hSwrong]
  have hsplit : (∑ k ∈ K, T k - ∑ k ∈ K, W k) -
        (∑ k ∈ S, T k - ∑ k ∈ S, W k) =
      ∑ k ∈ K \ S, (T k - W k) := by
    have hT := Finset.sum_sdiff_eq_sub (s₁ := S) (s₂ := K) (f := T) hSK
    have hW := Finset.sum_sdiff_eq_sub (s₁ := S) (s₂ := K) (f := W) hSK
    rw [Finset.sum_sub_distrib]
    linarith
  rw [hsplit]
  calc
    |∑ k ∈ K \ S, (T k - W k)| ≤ ∑ k ∈ K \ S, |T k - W k| :=
      Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ k ∈ K \ S, (2 : ℝ) := by
      refine Finset.sum_le_sum ?_
      intro k hk
      have h1 : |T k| ≤ 1 := Real.abs_cos_le_one _
      have h2 : |W k| ≤ 1 := Real.abs_cos_le_one _
      have htri : |T k - W k| ≤ |T k| + |W k| := by
        simpa [sub_eq_add_neg] using abs_add_le (T k) (-(W k))
      linarith
    _ = 2 * ((K \ S).card : ℝ) := by
      rw [Finset.sum_const, nsmul_eq_mul]
      ring

/-- Ablation reduces a supplied margin by at most `2 * |K \ S|`. -/
theorem ablatedLogit_hasMarginAtLeast
    (p : ℕ) (K S : Finset ℕ)
    (γ : ℝ)
    (hSK : S ⊆ K)
    (hclean : HasMarginAtLeast (fourierLogit p K) γ) :
    HasMarginAtLeast (ablatedLogit p S)
      (γ - 2 * ((K \ S).card : ℝ)) := by
  intro a b c hc
  have hcleanGap := hclean a b c hc
  have hchange :=
    (abs_le.mp
      (ablatedLogit_gap_change_abs_le p K S hSK a b c)).2
  linarith

/-- A positive surviving margin implies strict correctness.
    Proved directly to avoid importing the leakage file. -/
theorem ablatedLogit_hasStrictMargin_of_budget
    (p : ℕ) (K S : Finset ℕ)
    (γ : ℝ)
    (hSK : S ⊆ K)
    (hclean : HasMarginAtLeast (fourierLogit p K) γ)
    (hbudget : 2 * ((K \ S).card : ℝ) < γ) :
    HasStrictMargin (ablatedLogit p S) := by
  intro a b c hc
  have hgap :=
    ablatedLogit_hasMarginAtLeast p K S γ hSK hclean a b c hc
  linarith

/-- Complete ablation gives zero scores for every candidate. -/
lemma ablatedLogit_empty
    (p : ℕ) (a b c : ZMod p) :
    ablatedLogit p ∅ a b c = 0 := by
  simp [ablatedLogit, fourierLogit]

/-- Complete ablation destroys strict correctness when
    the modulus admits at least two candidates. -/
theorem ablatedLogit_empty_not_hasStrictMargin
    (p : ℕ) (hp : 2 ≤ p) :
    ¬ HasStrictMargin (ablatedLogit p ∅) := by
  intro h
  have hp1 : p ≠ 1 := by omega
  have hv : (1 : ZMod p).val = 1 := ZMod.val_one'' hp1
  have hc : (1 : ZMod p) ≠ 0 + 0 := by
    intro hz
    have hvz := congrArg ZMod.val hz
    simp [hv] at hvz
  have hzero := h 0 0 1 hc
  simp [ablatedLogit_empty] at hzero

/-! ## Exact ablation margin -/

/-- Since `ablatedLogit p S = fourierLogit p S`, the exact worst-case margin of the
    ablated logit is `exactMargin p S`.  This complements the conservative `γ - 2 * |K \ S|`
    bound (positive only if `γ > 2 * |K \ S|`) with an exact finite minimum that works for
    any `S`, including singletons where `γ ≈ 2 * π^2 / p^2`.  The bound is sharp:
    no larger uniform margin can be guaranteed. -/
theorem ablatedLogit_hasMarginAtLeast_exactMargin
    (p : ℕ) [Fact (0 < p)] (S : Finset ℕ) :
    HasMarginAtLeast (ablatedLogit p S) (exactMargin p S) := by
  exact fourierLogit_hasMarginAtLeast_exactMargin p S

/-- Sharpness of the exact ablation margin: for `p ≥ 2`, no `γ > exactMargin p S`
    can be a uniform margin for `ablatedLogit p S`. -/
theorem ablatedLogit_exactMargin_sharp
    (p : ℕ) [Fact (0 < p)] (S : Finset ℕ) (hp : 2 ≤ p) {γ : ℝ}
    (hγ : exactMargin p S < γ) :
    ¬ HasMarginAtLeast (ablatedLogit p S) γ := by
  exact not_hasMarginAtLeast_of_lt_exactMargin p S hp hγ

/-- Clean ablation is strictly correct exactly when the surviving indices jointly
separate residues. No nonemptiness or individual coprimality assumption is needed. -/
theorem ablatedLogit_hasStrictMargin_iff_jointGcd_eq_one
    (p : ℕ) [Fact (0 < p)] (S : Finset ℕ) :
    HasStrictMargin (ablatedLogit p S) ↔ jointGcd p S = 1 := by
  exact fourierLogit_hasStrictMargin_iff_jointGcd_eq_one p S

/-- For p ≥ 2, the exact finite minimum characterizes every uniform margin. -/
theorem ablatedLogit_hasMarginAtLeast_iff
    (p : ℕ) [Fact (0 < p)] (S : Finset ℕ) (hp : 2 ≤ p) (γ : ℝ) :
    HasMarginAtLeast (ablatedLogit p S) γ ↔ γ ≤ exactMargin p S := by
  constructor
  · intro h
    by_contra hnot
    exact ablatedLogit_exactMargin_sharp p S hp (lt_of_not_ge hnot) h
  · intro h a b c hc
    have hgap := ablatedLogit_hasMarginAtLeast_exactMargin p S a b c hc
    linarith

end

end ModAddFourierLean.Tier2
