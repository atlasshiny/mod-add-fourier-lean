import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Data.ZMod.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring
import ModAddFourierLean.Common
import ModAddFourierLean.Tier1

open scoped BigOperators

namespace ModAddFourierLean.Tier4

noncomputable section

/-- Generalized weighted Fourier logit with arbitrary real weights `w : ℕ → ℝ`. -/
def signedWeightedLogit (p : ℕ) (K : Finset ℕ) (w : ℕ → ℝ) (a b c : ZMod p) : ℝ :=
  ∑ k ∈ K,
    w k * Real.cos (freqAngle p k * ((a.val : ℝ) + (b.val : ℝ) - (c.val : ℝ)))

/-- Helper: if the offset `D` is divisible by `p`, every frequency term has cosine `1`. -/
private lemma cos_freqAngle_mul_eq_one (p k : ℕ) [Fact (0 < p)] (D : ℤ)
    (hD : D ≡ 0 [ZMOD p]) :
    Real.cos (freqAngle p k * (D : ℝ)) = 1 := by
  obtain ⟨m, hm⟩ := Int.modEq_zero_iff_dvd.mp hD
  have hp : (p : ℝ) ≠ 0 := by exact_mod_cast (Fact.out : 0 < p).ne'
  have hphase : freqAngle p k * (D : ℝ) = ((k : ℤ) * m : ℤ) * (2 * Real.pi) := by
    rw [hm]
    unfold freqAngle
    push_cast
    field_simp [hp]
  rw [hphase, Real.cos_int_mul_two_pi]

/-- Helper: a frequency index divisible by `p` has phase an integer multiple of `2π`,
    hence cosine identically `1` for every integer offset. -/
private lemma cos_freqAngle_mul_eq_one_of_dvd (p k : ℕ) [Fact (0 < p)] (D : ℤ)
    (hk : p ∣ k) :
    Real.cos (freqAngle p k * (D : ℝ)) = 1 := by
  obtain ⟨m, rfl⟩ := hk
  have hp : (p : ℝ) ≠ 0 := by exact_mod_cast (Fact.out : 0 < p).ne'
  have hphase : freqAngle p (p * m) * (D : ℝ) =
      (((m : ℤ) * D : ℤ) : ℝ) * (2 * Real.pi) := by
    unfold freqAngle
    push_cast
    field_simp [hp]
  rw [hphase, Real.cos_int_mul_two_pi]

/-- Helper: for a frequency coprime to `p` and a nonzero offset, the cosine is strictly
    less than `1` (otherwise the offset would have to be `0` modulo `p`). -/
private lemma cos_freqAngle_lt_one_of_coprime (p k : ℕ) [Fact (0 < p)] (D : ℤ) (r : ℕ)
    (hD : D ≡ (r : ℤ) [ZMOD p]) (hr0 : r ≠ 0) (hrp : r < p)
    (hcop : Nat.Coprime k p) :
    Real.cos (freqAngle p k * (D : ℝ)) < 1 := by
  have : NeZero p := ⟨(Fact.out : 0 < p).ne'⟩
  refine lt_of_le_of_ne (Real.cos_le_one _) ?_
  intro hcos
  rw [Real.cos_eq_one_iff] at hcos
  obtain ⟨n, hn⟩ := hcos
  have hp : (p : ℝ) ≠ 0 := by exact_mod_cast (Fact.out : 0 < p).ne'
  have hEqR : (n : ℝ) * (p : ℝ) = (k : ℝ) * (D : ℝ) := by
    unfold freqAngle at hn
    field_simp [hp] at hn
    nlinarith [Real.pi_pos]
  have hEqZ : n * (p : ℤ) = (k : ℤ) * D := by
    exact_mod_cast hEqR
  have hcast : (k : ZMod p) * (D : ZMod p) = 0 := by
    have h := congrArg (fun z : ℤ => (z : ZMod p)) hEqZ
    push_cast at h
    simpa using h.symm
  have hunit : IsUnit (k : ZMod p) := (ZMod.isUnit_iff_coprime k p).mpr hcop
  have hDzero : (D : ZMod p) = 0 := hunit.mul_right_eq_zero.mp hcast
  have hrd : (D : ZMod p) = (r : ZMod p) := by
    have h := (ZMod.intCast_eq_intCast_iff D (r : ℤ) p).mpr hD
    simpa using h
  have hrzero : (r : ZMod p) = 0 := by rw [← hrd, hDzero]
  have hdvd : p ∣ r := (ZMod.natCast_eq_zero_iff r p).mp hrzero
  have hle : p ≤ r := Nat.le_of_dvd (Nat.pos_of_ne_zero hr0) hdvd
  omega

/-- Unequal positive weights (`0 < w k` for all `k ∈ K`) preserve strict margin on a
    nonempty coprime frequency set `K`. -/
theorem unequal_positive_weights_hasStrictMargin
    (p : ℕ) [Fact (0 < p)] (K : Finset ℕ) (w : ℕ → ℝ)
    (hK : K.Nonempty)
    (hpos : ∀ k ∈ K, 0 < w k)
    (hcop : ∀ k ∈ K, Nat.Coprime k p) :
    HasStrictMargin (signedWeightedLogit p K w) := by
  intro a b c hc
  have : NeZero p := ⟨(Fact.out : 0 < p).ne'⟩
  have htrue : signedWeightedLogit p K w a b (a + b) = ∑ k ∈ K, w k := by
    unfold signedWeightedLogit
    refine Finset.sum_congr rfl ?_
    intro k hk
    have hD : ((a.val : ℤ) + (b.val : ℤ) - ((a + b).val : ℤ)) ≡ 0 [ZMOD p] := by
      apply (ZMod.intCast_eq_intCast_iff _ 0 p).mp
      simp
    have hcos : Real.cos (freqAngle p k *
        ((a.val : ℝ) + (b.val : ℝ) - ((a + b).val : ℝ))) = 1 := by
      have h := cos_freqAngle_mul_eq_one p k
        ((a.val : ℤ) + (b.val : ℤ) - ((a + b).val : ℤ)) hD
      simpa using h
    rw [hcos, mul_one]
  rw [htrue]
  unfold signedWeightedLogit
  have hr0 : (a + b - c).val ≠ 0 := by
    intro hr
    have hzero : a + b - c = 0 := (ZMod.val_eq_zero (a + b - c)).mp hr
    exact hc (sub_eq_zero.mp hzero).symm
  have hrp : (a + b - c).val < p := ZMod.val_lt _
  have hD : ((a.val : ℤ) + (b.val : ℤ) - (c.val : ℤ)) ≡
      ((a + b - c).val : ℤ) [ZMOD p] := by
    apply (ZMod.intCast_eq_intCast_iff _ _ p).mp
    simp
  obtain ⟨k0, hk0⟩ := hK
  refine Finset.sum_lt_sum (fun k hk => ?_) ⟨k0, hk0, ?_⟩
  · have hcos : Real.cos (freqAngle p k * ((a.val : ℝ) + (b.val : ℝ) - (c.val : ℝ))) ≤ 1 :=
      Real.cos_le_one _
    have hw := hpos k hk
    nlinarith
  · have hcos := cos_freqAngle_lt_one_of_coprime p k0
      ((a.val : ℤ) + (b.val : ℤ) - (c.val : ℤ)) ((a + b - c).val) hD hr0 hrp (hcop k0 hk0)
    have hw := hpos k0 hk0
    have hcos' : Real.cos (freqAngle p k0 * ((a.val : ℝ) + (b.val : ℝ) - (c.val : ℝ))) < 1 := by
      simpa using hcos
    nlinarith

/-- Predicate capturing a mixed-sign weight assignment over `K`: both strictly positive
    and strictly negative weights appear on `K`. -/
def HasMixedSigns (K : Finset ℕ) (w : ℕ → ℝ) : Prop :=
  (∃ k ∈ K, 0 < w k) ∧ (∃ k ∈ K, w k < 0)

/-- On `p = 4` with `K = {1, 3}` and weights `(1, -1)`, the two cosine terms cancel for
    every input: `cos (3π/2 · D) = cos (π/2 · D)` because the arguments differ by an
    integer multiple of `2π`. -/
private lemma logit_four_eq_zero (a b c : ZMod 4) :
    signedWeightedLogit 4 ({1, 3} : Finset ℕ)
      (fun k => if k = 1 then (1 : ℝ) else -1) a b c = 0 := by
  unfold signedWeightedLogit
  rw [Finset.sum_insert (by decide : (1 : ℕ) ∉ ({3} : Finset ℕ)), Finset.sum_singleton]
  have hw3 : (if (3 : ℕ) = 1 then (1 : ℝ) else -1) = -1 := by norm_num
  simp only [ite_true, hw3]
  set D : ℤ := (a.val : ℤ) + (b.val : ℤ) - (c.val : ℤ) with hDdef
  have hθ : ((a.val : ℝ) + (b.val : ℝ) - (c.val : ℝ)) = (D : ℝ) := by
    rw [hDdef]; push_cast; ring
  rw [hθ]
  have hcos_eq : Real.cos (freqAngle 4 3 * (D : ℝ)) =
      Real.cos (freqAngle 4 1 * (D : ℝ)) := by
    have h3 : freqAngle 4 3 * (D : ℝ) =
        (D : ℝ) * (2 * Real.pi) - (Real.pi / 2 * (D : ℝ)) := by
      unfold freqAngle; push_cast; ring
    have h1 : freqAngle 4 1 * (D : ℝ) = Real.pi / 2 * (D : ℝ) := by
      unfold freqAngle; push_cast; ring
    rw [h3, h1, Real.cos_int_mul_two_pi_sub]
  rw [hcos_eq]
  ring

/-- Counterexample family / failure witness: mixed-sign weights can break
    `HasStrictMargin` even when `K` is nonempty and coprime to `p`. -/
theorem exists_mixed_sign_counterexample :
    ∃ (p : ℕ) (_ : Fact (0 < p)) (K : Finset ℕ) (w : ℕ → ℝ),
      K.Nonempty ∧
      (∀ k ∈ K, Nat.Coprime k p) ∧
      HasMixedSigns K w ∧
      ¬ HasStrictMargin (signedWeightedLogit p K w) := by
  refine ⟨4, ⟨by norm_num⟩, {1, 3}, fun k => if k = 1 then (1 : ℝ) else -1, ?_, ?_, ?_, ?_⟩
  · simp
  · intro k hk
    simp only [Finset.mem_insert, Finset.mem_singleton] at hk
    rcases hk with rfl | rfl <;> decide
  · constructor
    · exact ⟨1, by simp, by norm_num⟩
    · exact ⟨3, by simp, by norm_num⟩
  · intro hstrict
    have hc : (1 : ZMod 4) ≠ (0 : ZMod 4) + 0 := by decide
    have h := hstrict 0 0 (1 : ZMod 4) hc
    rw [logit_four_eq_zero, logit_four_eq_zero] at h
    exact lt_irrefl (0 : ℝ) h

/-- A sufficient condition for retaining strict margin with possibly mixed-sign weights:
    indices that are not coprime to `p` must be multiples of `p` (then their cosine phase
    is identically `1`), while every coprime index carries a strictly positive weight and
    at least one such index exists. -/
def MixedSignAdmissible (p : ℕ) (K : Finset ℕ) (w : ℕ → ℝ) : Prop :=
  (∀ k ∈ K, p ∣ k ∨ (Nat.Coprime k p ∧ 0 < w k)) ∧
  (∃ k ∈ K, Nat.Coprime k p ∧ 0 < w k)

/-- Sufficient condition: if all non-`p`-multiples have strictly positive weights and at
    least one coprime index is present, strictly positive weights on the coprime part
    dominate any (possibly negative) weights attached to multiples of `p`. -/
theorem signedWeightedLogit_hasStrictMargin_of_admissible
    (p : ℕ) [Fact (0 < p)] (K : Finset ℕ) (w : ℕ → ℝ)
    (hadm : MixedSignAdmissible p K w) :
    HasStrictMargin (signedWeightedLogit p K w) := by
  intro a b c hc
  have : NeZero p := ⟨(Fact.out : 0 < p).ne'⟩
  have htrue : signedWeightedLogit p K w a b (a + b) = ∑ k ∈ K, w k := by
    unfold signedWeightedLogit
    refine Finset.sum_congr rfl ?_
    intro k hk
    have hD : ((a.val : ℤ) + (b.val : ℤ) - ((a + b).val : ℤ)) ≡ 0 [ZMOD p] := by
      apply (ZMod.intCast_eq_intCast_iff _ 0 p).mp
      simp
    have hcos : Real.cos (freqAngle p k *
        ((a.val : ℝ) + (b.val : ℝ) - ((a + b).val : ℝ))) = 1 := by
      have h := cos_freqAngle_mul_eq_one p k
        ((a.val : ℤ) + (b.val : ℤ) - ((a + b).val : ℤ)) hD
      simpa using h
    rw [hcos, mul_one]
  rw [htrue]
  unfold signedWeightedLogit
  have hr0 : (a + b - c).val ≠ 0 := by
    intro hr
    have hzero : a + b - c = 0 := (ZMod.val_eq_zero (a + b - c)).mp hr
    exact hc (sub_eq_zero.mp hzero).symm
  have hrp : (a + b - c).val < p := ZMod.val_lt _
  have hD : ((a.val : ℤ) + (b.val : ℤ) - (c.val : ℤ)) ≡
      ((a + b - c).val : ℤ) [ZMOD p] := by
    apply (ZMod.intCast_eq_intCast_iff _ _ p).mp
    simp
  obtain ⟨k0, hk0, hcop0, hpos0⟩ := hadm.2
  refine Finset.sum_lt_sum (fun k hk => ?_) ⟨k0, hk0, ?_⟩
  · rcases hadm.1 k hk with hdvd | ⟨hcop, hpos⟩
    · have hcos : Real.cos (freqAngle p k *
          ((a.val : ℝ) + (b.val : ℝ) - (c.val : ℝ))) = 1 := by
        have h := cos_freqAngle_mul_eq_one_of_dvd p k
          ((a.val : ℤ) + (b.val : ℤ) - (c.val : ℤ)) hdvd
        simpa using h
      rw [hcos, mul_one]
    · have hcos : Real.cos (freqAngle p k *
          ((a.val : ℝ) + (b.val : ℝ) - (c.val : ℝ))) ≤ 1 := Real.cos_le_one _
      nlinarith
  · have hcos := cos_freqAngle_lt_one_of_coprime p k0
      ((a.val : ℤ) + (b.val : ℤ) - (c.val : ℤ)) ((a + b - c).val) hD hr0 hrp hcop0
    have hcos' : Real.cos (freqAngle p k0 *
        ((a.val : ℝ) + (b.val : ℝ) - (c.val : ℝ))) < 1 := by
      simpa using hcos
    nlinarith

end

end ModAddFourierLean.Tier4
