import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Data.ZMod.Basic
import Mathlib.Algebra.BigOperators.Group.Finset.Basic

namespace ModAddFourierLean

/-- Angular frequency `2 * π * k / p` associated with frequency index `k : ℕ` modulo `p : ℕ`. -/
noncomputable def freqAngle (p k : ℕ) : ℝ :=
  2 * Real.pi * (k : ℝ) / (p : ℝ)

/-- Idealized Fourier-circuit logit for candidate answer `c : ZMod p` on inputs `a b : ZMod p`,
    aggregated over active frequency indices `K : Finset ℕ`. -/
noncomputable def fourierLogit (p : ℕ) (K : Finset ℕ) (a b c : ZMod p) : ℝ :=
  ∑ k ∈ K,
    (Real.cos (freqAngle p k * (a.val : ℝ)) * Real.cos (freqAngle p k * (b.val : ℝ)) -
     Real.sin (freqAngle p k * (a.val : ℝ)) * Real.sin (freqAngle p k * (b.val : ℝ))) *
    Real.cos (freqAngle p k * (c.val : ℝ)) +
  ∑ k ∈ K,
    (Real.sin (freqAngle p k * (a.val : ℝ)) * Real.cos (freqAngle p k * (b.val : ℝ)) +
     Real.cos (freqAngle p k * (a.val : ℝ)) * Real.sin (freqAngle p k * (b.val : ℝ))) *
    Real.sin (freqAngle p k * (c.val : ℝ))

/-- Strict argmax property: for every input pair `(a, b)`, the true sum `a + b` in `ZMod p`
    achieves a strictly higher logit than any other candidate `c ≠ a + b`. -/
def HasStrictMargin {p : ℕ} (logit : ZMod p → ZMod p → ZMod p → ℝ) : Prop :=
  ∀ a b c : ZMod p, c ≠ a + b → logit a b c < logit a b (a + b)

/-- Quantitative margin property: the true sum `a + b` beats every `c ≠ a + b` by at least `γ`. -/
def HasMarginAtLeast {p : ℕ} (logit : ZMod p → ZMod p → ZMod p → ℝ) (γ : ℝ) : Prop :=
  ∀ a b c : ZMod p, c ≠ a + b → logit a b c + γ ≤ logit a b (a + b)

/-- Perturbed logit model for Tier 2 analyses: an idealized logit plus a bounded error term
    `err a b c` constrained by `|err a b c| ≤ ε`. -/
def PerturbedLogit {p : ℕ} (baseLogit err : ZMod p → ZMod p → ZMod p → ℝ) :
    ZMod p → ZMod p → ZMod p → ℝ :=
  fun a b c => baseLogit a b c + err a b c

def BoundedError {p : ℕ} (err : ZMod p → ZMod p → ZMod p → ℝ) (ε : ℝ) : Prop :=
  ∀ a b c : ZMod p, |err a b c| ≤ ε

end ModAddFourierLean
