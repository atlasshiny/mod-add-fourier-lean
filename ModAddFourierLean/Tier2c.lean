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

open scoped BigOperators

namespace ModAddFourierLean.Tier2

noncomputable section

/-! ## Generic margin lemmas -/

/-- A positive quantitative margin implies strict correctness. -/
lemma hasStrictMargin_of_hasMarginAtLeast
    {p : ℕ}
    {logit : ZMod p → ZMod p → ZMod p → ℝ}
    {γ : ℝ}
    (hmargin : HasMarginAtLeast logit γ)
    (hγ : 0 < γ) :
    HasStrictMargin logit := by
  intro a b c hc
  have hgap := hmargin a b c hc
  linarith

/-- A pointwise error budget `ε` reduces the margin by at most `2 * ε`. -/
lemma perturbedLogit_hasMarginAtLeast
    {p : ℕ}
    (base err : ZMod p → ZMod p → ZMod p → ℝ)
    (γ ε : ℝ)
    (hbase : HasMarginAtLeast base γ)
    (herr : BoundedError err ε) :
    HasMarginAtLeast (PerturbedLogit base err) (γ - 2 * ε) := by
  intro a b c hc
  have hgap := hbase a b c hc
  have hwrong := (abs_le.mp (herr a b c)).2
  have htrue := (abs_le.mp (herr a b (a + b))).1
  dsimp [PerturbedLogit]
  linarith

/-- Strict correctness survives when the remaining margin is positive. -/
theorem perturbedLogit_hasStrictMargin
    {p : ℕ}
    (base err : ZMod p → ZMod p → ZMod p → ℝ)
    (γ ε : ℝ)
    (hbase : HasMarginAtLeast base γ)
    (herr : BoundedError err ε)
    (hbudget : 2 * ε < γ) :
    HasStrictMargin (PerturbedLogit base err) := by
  apply hasStrictMargin_of_hasMarginAtLeast
    (perturbedLogit_hasMarginAtLeast base err γ ε hbase herr)
  linarith

/-! ## Phase-shifted leakage -/

/-- Scaled phase-shifted leakage. -/
def phaseLeakageError
    (p : ℕ) (M : Finset ℕ) (φ : ℕ → ℝ) (α : ℝ)
    (a b c : ZMod p) : ℝ :=
  α * ∑ k ∈ M,
    Real.cos
      (freqAngle p k *
        ((a.val : ℝ) + (b.val : ℝ) - (c.val : ℝ)) + φ k)

/-- Clean Fourier logit plus leakage. -/
def phaseLeakedLogit
    (p : ℕ) (K M : Finset ℕ) (φ : ℕ → ℝ) (α : ℝ) :
    ZMod p → ZMod p → ZMod p → ℝ :=
  PerturbedLogit
    (fourierLogit p K)
    (phaseLeakageError p M φ α)

/-- Proof obligation: bound each cosine by one, then sum. -/
lemma phaseLeakageError_bounded
    (p : ℕ) (M : Finset ℕ) (φ : ℕ → ℝ) (α : ℝ) :
    BoundedError (phaseLeakageError p M φ α)
      (|α| * (M.card : ℝ)) := by
  intro a b c
  dsimp [phaseLeakageError]
  calc
    |α * ∑ k ∈ M,
        Real.cos
          (freqAngle p k *
            ((a.val : ℝ) + (b.val : ℝ) - (c.val : ℝ)) + φ k)|
        = |α| * |∑ k ∈ M,
            Real.cos
              (freqAngle p k *
                ((a.val : ℝ) + (b.val : ℝ) - (c.val : ℝ)) + φ k)| := by
          rw [abs_mul]
    _ ≤ |α| * ∑ k ∈ M,
          |Real.cos
            (freqAngle p k *
              ((a.val : ℝ) + (b.val : ℝ) - (c.val : ℝ)) + φ k)| := by
          gcongr
          exact Finset.abs_sum_le_sum_abs _ _
    _ ≤ |α| * ∑ k ∈ M, (1 : ℝ) := by
          gcongr with k hk
          exact Real.abs_cos_le_one _
    _ = |α| * (M.card : ℝ) := by
          simp

/-- A supplied clean margin gives an explicit robustness threshold. -/
theorem phaseLeakedLogit_hasStrictMargin
    (p : ℕ) (K M : Finset ℕ) (φ : ℕ → ℝ)
    (α γ : ℝ)
    (hclean : HasMarginAtLeast (fourierLogit p K) γ)
    (hbudget : 2 * (|α| * (M.card : ℝ)) < γ) :
    HasStrictMargin (phaseLeakedLogit p K M φ α) := by
  exact perturbedLogit_hasStrictMargin
    (fourierLogit p K)
    (phaseLeakageError p M φ α)
    γ (|α| * (M.card : ℝ))
    hclean
    (phaseLeakageError_bounded p M φ α)
    hbudget

/-- Tier 1 supplies a positive margin usable for all leakage choices. -/
theorem phaseLeakedLogit_exists_robustness_budget
    (p : ℕ) [Fact (0 < p)] (K : Finset ℕ)
    (hK : K.Nonempty)
    (hcop : ∀ k ∈ K, Nat.Coprime k p) :
    ∃ γ : ℝ, 0 < γ ∧
      ∀ (M : Finset ℕ) (φ : ℕ → ℝ) (α : ℝ),
        2 * (|α| * (M.card : ℝ)) < γ →
        HasStrictMargin (phaseLeakedLogit p K M φ α) := by
  obtain ⟨γ, hγ, hclean⟩ :=
    fourierLogit_hasMarginAtLeast p K hK hcop
  refine ⟨γ, hγ, ?_⟩
  intro M φ α hbudget
  exact phaseLeakedLogit_hasStrictMargin
    p K M φ α γ hclean hbudget

/-! ## Explicit counterexample -/

/-- Modulus 4: clean frequency 1; leakage frequency 2 with phase π. -/
def counterexampleLogit (α : ℝ) :
    ZMod 4 → ZMod 4 → ZMod 4 → ℝ :=
  phaseLeakedLogit 4 {1} {2} (fun _ => Real.pi) α

/-- Proof obligation: evaluate the correct-minus-wrong score gap. -/
lemma counterexample_gap (α : ℝ) :
    counterexampleLogit α 0 0 0 -
      counterexampleLogit α 0 0 1 = 1 - 2 * α := by
  unfold counterexampleLogit phaseLeakedLogit PerturbedLogit phaseLeakageError
  rw [fourierLogit_eq_sum_cos_sub 4 {1} 0 0 0,
    fourierLogit_eq_sum_cos_sub 4 {1} 0 0 1]
  have h0 : (0 : ZMod 4).val = 0 := rfl
  have h1 : (1 : ZMod 4).val = 1 := by decide
  norm_num [freqAngle, Finset.sum_singleton, h0, h1]
  have hpi2 : 2 * Real.pi / 4 = Real.pi / 2 := by ring
  have hpipi : 2 * Real.pi * 2 / 4 = Real.pi := by ring
  rw [hpi2, hpipi, Real.cos_pi_div_two, Real.cos_pi]
  ring

/-- At and above amplitude 1/2, strict correctness fails. -/
theorem counterexample_not_hasStrictMargin
    (α : ℝ) (hα : 1 / 2 ≤ α) :
    ¬ HasStrictMargin (counterexampleLogit α) := by
  intro h
  have hc : (1 : ZMod 4) ≠ 0 + 0 := by
    decide
  have hs : counterexampleLogit α 0 0 1 <
      counterexampleLogit α 0 0 0 := by
    simpa using h 0 0 1 hc
  have hg := counterexample_gap α
  linarith

end

end ModAddFourierLean.Tier2
