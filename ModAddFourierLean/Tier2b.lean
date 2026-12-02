import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Data.ZMod.Basic
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring
import ModAddFourierLean.Common
import ModAddFourierLean.Tier1

open scoped BigOperators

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

end

end ModAddFourierLean.Tier2
