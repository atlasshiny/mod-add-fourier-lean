import Mathlib.Tactic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Data.ZMod.Basic
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import ModAddFourierLean.Common

open scoped BigOperators

set_option linter.style.haveILetI false

namespace ModAddFourierLean

/-- Rewrites the expanded cosine/sine logit into a single sum of cosines of
    angle differences over frequency indices `k ∈ K`. -/
lemma fourierLogit_eq_sum_cos_sub (p : ℕ) (K : Finset ℕ) (a b c : ZMod p) :
    fourierLogit p K a b c =
      ∑ k ∈ K,
        Real.cos (freqAngle p k * ((a.val : ℝ) + (b.val : ℝ) - (c.val : ℝ))) := by
  unfold fourierLogit
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl ?_
  intro k hk
  have hcos :
      Real.cos (freqAngle p k * (a.val : ℝ)) * Real.cos (freqAngle p k * (b.val : ℝ)) -
          Real.sin (freqAngle p k * (a.val : ℝ)) * Real.sin (freqAngle p k * (b.val : ℝ)) =
        Real.cos (freqAngle p k * ((a.val : ℝ) + (b.val : ℝ))) := by
    rw [← Real.cos_add]
    congr 1
    ring
  have hsin :
      Real.sin (freqAngle p k * (a.val : ℝ)) * Real.cos (freqAngle p k * (b.val : ℝ)) +
          Real.cos (freqAngle p k * (a.val : ℝ)) * Real.sin (freqAngle p k * (b.val : ℝ)) =
        Real.sin (freqAngle p k * ((a.val : ℝ) + (b.val : ℝ))) := by
    rw [← Real.sin_add]
    congr 1
    ring
  rw [hcos, hsin]
  rw [← Real.cos_sub]
  congr 1
  ring

/-- At the true modular sum `c = a + b` (for `0 < p`), the frequency phase difference
    reduces cleanly modulo `2 * π` times an integer, giving constructive interference. -/
theorem fourierLogit_at_sum (p : ℕ) [Fact (0 < p)] (K : Finset ℕ) (a b : ZMod p) :
    fourierLogit p K a b (a + b) =
      ∑ k ∈ K,
        Real.cos (freqAngle p k *
          ((a.val : ℝ) + (b.val : ℝ) - ((a + b).val : ℝ))) := by
  exact fourierLogit_eq_sum_cos_sub p K a b (a + b)

/-- Strict margin theorem: under a non-empty set of active frequencies `K` and
    non-degenerate frequency/modulus conditions, the true sum `a + b` strictly
    outscores every wrong candidate `c ≠ a + b`.

    The coprimality hypothesis `hcop` is necessary: if `k` shares a factor with `p`,
    then `k * r` can be a multiple of `p` for some nonzero residue `r`, making a wrong
    candidate interfere constructively as well (e.g. `p = 4`, `k = 2`, `r = 2`).
    Likewise `hK` is needed so that the two logits are not both zero. -/
theorem fourierLogit_hasStrictMargin (p : ℕ) [Fact (0 < p)] (K : Finset ℕ)
    (hK : K.Nonempty) (hcop : ∀ k ∈ K, Nat.Coprime k p) :
    HasStrictMargin (fourierLogit p K) := by
  intro a b c hc
  haveI : NeZero p := ⟨(Fact.out : 0 < p).ne'⟩
  rw [fourierLogit_eq_sum_cos_sub p K a b c,
    fourierLogit_eq_sum_cos_sub p K a b (a + b)]
  have htrue : ∀ k ∈ K,
      Real.cos (freqAngle p k *
        ((a.val : ℝ) + (b.val : ℝ) - ((a + b).val : ℝ))) = 1 := by
    intro k hk
    have hD : ((a.val : ℤ) + (b.val : ℤ) - ((a + b).val : ℤ)) ≡ 0 [ZMOD p] := by
      apply (ZMod.intCast_eq_intCast_iff _ 0 p).mp
      simp
    have h := cos_freqAngle_mul_eq_one p k _ hD
    simpa using h
  rw [Finset.sum_congr rfl htrue]
  have hr0 : (a + b - c).val ≠ 0 := by
    intro hr
    have hzero : a + b - c = 0 := (ZMod.val_eq_zero (a + b - c)).mp hr
    exact hc (sub_eq_zero.mp hzero).symm
  have hrp : (a + b - c).val < p := ZMod.val_lt _
  have hD : ((a.val : ℤ) + (b.val : ℤ) - (c.val : ℤ)) ≡
      ((a + b - c).val : ℤ) [ZMOD p] := by
    apply (ZMod.intCast_eq_intCast_iff _ _ p).mp
    simp
  refine Finset.sum_lt_sum_of_nonempty hK ?_
  intro k hk
  have h := cos_freqAngle_lt_one p k _ ((a + b - c).val) hD hr0 hrp (hcop k hk)
  simpa using h

/-- Quantitative margin version: exhibits a concrete margin `γ > 0` guaranteed
    over all input pairs `(a, b)` and wrong candidates `c ≠ a + b`.

    Since the domain is finite, the strict margin implies a positive minimum gap. -/
theorem fourierLogit_hasMarginAtLeast (p : ℕ) [Fact (0 < p)] (K : Finset ℕ)
    (hK : K.Nonempty) (hcop : ∀ k ∈ K, Nat.Coprime k p) :
    ∃ γ : ℝ, 0 < γ ∧ HasMarginAtLeast (fourierLogit p K) γ := by
  classical
  haveI : NeZero p := ⟨(Fact.out : 0 < p).ne'⟩
  let S : Finset (ZMod p × ZMod p × ZMod p) :=
    Finset.univ.filter (fun x => x.2.2 ≠ x.1 + x.2.1)
  let gap : ZMod p × ZMod p × ZMod p → ℝ :=
    fun x => fourierLogit p K x.1 x.2.1 (x.1 + x.2.1) - fourierLogit p K x.1 x.2.1 x.2.2
  by_cases hS : S.Nonempty
  · obtain ⟨x, hx, hmin⟩ := Finset.exists_min_image S gap hS
    refine ⟨gap x, ?_, ?_⟩
    · have hxprop : x.2.2 ≠ x.1 + x.2.1 := (Finset.mem_filter.mp hx).2
      have hstrict := fourierLogit_hasStrictMargin p K hK hcop x.1 x.2.1 x.2.2 hxprop
      dsimp [gap]
      linarith
    · intro a b c hc
      have hmem : (a, b, c) ∈ S := by
        simp [S, hc]
      have hle := hmin (a, b, c) hmem
      dsimp [gap] at hle ⊢
      linarith
  · refine ⟨1, by norm_num, ?_⟩
    intro a b c hc
    have hmem : (a, b, c) ∈ S := by
      simp [S, hc]
    have hEmpty : S = ∅ := Finset.not_nonempty_iff_eq_empty.mp hS
    rw [hEmpty] at hmem
    simp at hmem

end ModAddFourierLean
