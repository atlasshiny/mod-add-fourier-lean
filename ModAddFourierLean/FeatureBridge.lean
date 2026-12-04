import Mathlib.Tactic
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Data.ZMod.Basic
import Mathlib.Tactic.Ring
import ModAddFourierLean.Common
import ModAddFourierLean.Tier1

open scoped BigOperators

namespace ModAddFourierLean.Bridge

noncomputable section

/-- Bilinear / angle-addition readout of cosine and sine features at input `a` and `b`
    for angular frequency `θ` into the target sum features `cos(θ * (α + β))` and
    `sin(θ * (α + β))`. -/
lemma cos_sin_sum_of_features (θ α β : ℝ) :
    Real.cos (θ * α) * Real.cos (θ * β) - Real.sin (θ * α) * Real.sin (θ * β) =
      Real.cos (θ * (α + β)) ∧
    Real.sin (θ * α) * Real.cos (θ * β) + Real.cos (θ * α) * Real.sin (θ * β) =
      Real.sin (θ * (α + β)) := by
  constructor
  · rw [← Real.cos_add]
    congr 1
    ring
  · rw [← Real.sin_add]
    congr 1
    ring

/-- Combining the summed `(a + b)` cosine/sine pair with the candidate `c` cosine/sine
    features produces `cos(θ * (α + β - γ))`. -/
lemma cos_diff_of_sum_and_candidate (θ α β γ : ℝ) :
    Real.cos (θ * (α + β)) * Real.cos (θ * γ) +
      Real.sin (θ * (α + β)) * Real.sin (θ * γ) =
      Real.cos (θ * (α + β - γ)) := by
  rw [← Real.cos_sub]
  congr 1
  ring

/-- End-to-end feature-combination identity for a single frequency `k` on `(a, b, c)`:
    first forms `cos/sin` of `ω_p(k) * (a.val + b.val)` from `a` and `b` features, then
    projects against candidate `c` features to get `cos(ω_p(k) * (a.val + b.val - c.val))`. -/
lemma feature_readout_eq_cos_sub (p k : ℕ) (a b c : ZMod p) :
    let θ := freqAngle p k
    let α := (a.val : ℝ)
    let β := (b.val : ℝ)
    let γ := (c.val : ℝ)
    (Real.cos (θ * α) * Real.cos (θ * β) - Real.sin (θ * α) * Real.sin (θ * β)) *
      Real.cos (θ * γ) +
    (Real.sin (θ * α) * Real.cos (θ * β) + Real.cos (θ * α) * Real.sin (θ * β)) *
      Real.sin (θ * γ) =
      Real.cos (θ * (α + β - γ)) := by
  dsimp
  obtain ⟨hcos, hsin⟩ :=
    cos_sin_sum_of_features (freqAngle p k) (a.val : ℝ) (b.val : ℝ)
  rw [hcos, hsin]
  exact cos_diff_of_sum_and_candidate (freqAngle p k) (a.val : ℝ) (b.val : ℝ) (c.val : ℝ)

/-- Summing the feature-readout terms over `k ∈ K` recovers `fourierLogit p K a b c`. -/
theorem fourierLogit_eq_feature_readout_sum (p : ℕ) (K : Finset ℕ) (a b c : ZMod p) :
    fourierLogit p K a b c =
      ∑ k ∈ K,
        ((Real.cos (freqAngle p k * (a.val : ℝ)) * Real.cos (freqAngle p k * (b.val : ℝ)) -
          Real.sin (freqAngle p k * (a.val : ℝ)) * Real.sin (freqAngle p k * (b.val : ℝ))) *
          Real.cos (freqAngle p k * (c.val : ℝ)) +
         (Real.sin (freqAngle p k * (a.val : ℝ)) * Real.cos (freqAngle p k * (b.val : ℝ)) +
          Real.cos (freqAngle p k * (a.val : ℝ)) * Real.sin (freqAngle p k * (b.val : ℝ))) *
          Real.sin (freqAngle p k * (c.val : ℝ))) := by
  rw [fourierLogit_eq_sum_cos_sub]
  refine Finset.sum_congr rfl fun k _ => (feature_readout_eq_cos_sub p k a b c).symm

end

end ModAddFourierLean.Bridge
