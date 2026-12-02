import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Data.ZMod.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring
import ModAddFourierLean.Common
import ModAddFourierLean.Tier1

open scoped BigOperators

namespace ModAddFourierLean.Tier2

noncomputable section

/-- If an integer is congruent to `0` modulo `p`, the corresponding Fourier phase is a
full multiple of `2 * π`, so its cosine is `1`. -/
private lemma cos_freqAngle_mul_eq_one (p k : ℕ) [Fact (0 < p)] (D : ℤ)
    (hD : D ≡ 0 [ZMOD p]) :
    Real.cos (freqAngle p k * (D : ℝ)) = 1 := by
  have : NeZero p := ⟨(Fact.out : 0 < p).ne'⟩
  obtain ⟨m, hm⟩ := Int.modEq_zero_iff_dvd.mp hD
  have hp : (p : ℝ) ≠ 0 := by exact_mod_cast (Fact.out : 0 < p).ne'
  have hphase : freqAngle p k * (D : ℝ) = ((k : ℤ) * m : ℤ) * (2 * Real.pi) := by
    rw [hm]
    unfold freqAngle
    push_cast
    field_simp [hp]
  rw [hphase, Real.cos_int_mul_two_pi]

/-- If `k` is coprime to `p` and `r` is a nonzero residue modulo `p`, then the phase
`2 * π * k * D / p` is not a full multiple of `2 * π`, so its cosine is below `1`. -/
private lemma cos_freqAngle_lt_one (p k : ℕ) [Fact (0 < p)] (D : ℤ) (r : ℕ)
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

/-- Fourier logit with frequency-dependent amplitudes. -/
def weightedLogit
    (p : ℕ) (K : Finset ℕ) (w : ℕ → ℝ)
    (a b c : ZMod p) : ℝ :=
  ∑ k ∈ K,
    w k * Real.cos
      (freqAngle p k *
        ((a.val : ℝ) + (b.val : ℝ) - (c.val : ℝ)))

/-- Unit weights recover the Tier 1 logit. -/
lemma weightedLogit_one
    (p : ℕ) (K : Finset ℕ) (a b c : ZMod p) :
    weightedLogit p K (fun _ => 1) a b c =
      fourierLogit p K a b c := by
  simp only [weightedLogit, one_mul]
  exact (fourierLogit_eq_sum_cos_sub p K a b c).symm

/-- The correct answer achieves the sum of the weights.
    No positivity or coprimality assumptions are needed. -/
lemma weightedLogit_at_sum
    (p : ℕ) [Fact (0 < p)]
    (K : Finset ℕ) (w : ℕ → ℝ)
    (a b : ZMod p) :
    weightedLogit p K w a b (a + b) =
      ∑ k ∈ K, w k := by
  unfold weightedLogit
  have : NeZero p := ⟨(Fact.out : 0 < p).ne'⟩
  refine Finset.sum_congr rfl ?_
  intro k hk
  have hD : ((a.val : ℤ) + (b.val : ℤ) - ((a + b).val : ℤ)) ≡ 0 [ZMOD p] := by
    apply (ZMod.intCast_eq_intCast_iff _ 0 p).mp
    simp
  have h := cos_freqAngle_mul_eq_one p k _ hD
  have h' : Real.cos (freqAngle p k *
      ((a.val : ℝ) + (b.val : ℝ) - ((a + b).val : ℝ))) = 1 := by
    simpa using h
  rw [h']
  ring

/-- Positive weights on a nonempty coprime frequency set
    preserve strict correctness. -/
theorem weightedLogit_hasStrictMargin
    (p : ℕ) [Fact (0 < p)]
    (K : Finset ℕ) (w : ℕ → ℝ)
    (hK : K.Nonempty)
    (hw : ∀ k ∈ K, 0 < w k)
    (hcop : ∀ k ∈ K, Nat.Coprime k p) :
    HasStrictMargin (weightedLogit p K w) := by
  intro a b c hc
  have : NeZero p := ⟨(Fact.out : 0 < p).ne'⟩
  rw [weightedLogit_at_sum]
  unfold weightedLogit
  refine Finset.sum_lt_sum_of_nonempty hK ?_
  intro k hk
  have hr0 : (a + b - c).val ≠ 0 := by
    intro hr
    have hzero : a + b - c = 0 := (ZMod.val_eq_zero (a + b - c)).mp hr
    exact hc (sub_eq_zero.mp hzero).symm
  have hrp : (a + b - c).val < p := ZMod.val_lt _
  have hD : ((a.val : ℤ) + (b.val : ℤ) - (c.val : ℤ)) ≡
      ((a + b - c).val : ℤ) [ZMOD p] := by
    apply (ZMod.intCast_eq_intCast_iff _ _ p).mp
    simp
  have hlt := cos_freqAngle_lt_one p k _ ((a + b - c).val) hD hr0 hrp (hcop k hk)
  have := mul_lt_mul_of_pos_left hlt (hw k hk)
  simpa using this

/-- A nonnegative lower weight bound scales a supplied clean margin. -/
theorem weightedLogit_hasMarginAtLeast
    (p : ℕ) [Fact (0 < p)]
    (K : Finset ℕ) (w : ℕ → ℝ)
    (lam γ : ℝ)
    (hlam : 0 ≤ lam)
    (hw : ∀ k ∈ K, lam ≤ w k)
    (_hcop : ∀ k ∈ K, Nat.Coprime k p)
    (hclean : HasMarginAtLeast (fourierLogit p K) γ) :
    HasMarginAtLeast (weightedLogit p K w) (lam * γ) := by
  intro a b c hc
  have : NeZero p := ⟨(Fact.out : 0 < p).ne'⟩
  let d : ℕ → ℝ := fun k =>
    Real.cos (freqAngle p k * ((a.val : ℝ) + (b.val : ℝ) - (c.val : ℝ)))
  have htrue_f : fourierLogit p K a b (a + b) = ∑ k ∈ K, (1 : ℝ) := by
    rw [fourierLogit_eq_sum_cos_sub]
    refine Finset.sum_congr rfl ?_
    intro k hk
    have hD : ((a.val : ℤ) + (b.val : ℤ) - ((a + b).val : ℤ)) ≡ 0 [ZMOD p] := by
      apply (ZMod.intCast_eq_intCast_iff _ 0 p).mp
      simp
    have h := cos_freqAngle_mul_eq_one p k _ hD
    simpa using h
  have hfourier_gap : γ ≤ ∑ k ∈ K, (1 - d k) := by
    have h := hclean a b c hc
    rw [htrue_f, fourierLogit_eq_sum_cos_sub] at h
    have hsub : ∑ k ∈ K, ((1 : ℝ) - d k) =
        ∑ k ∈ K, (1 : ℝ) - ∑ k ∈ K, d k :=
      Finset.sum_sub_distrib _ _
    rw [hsub]
    linarith
  have hweighted_wrong : weightedLogit p K w a b c = ∑ k ∈ K, w k * d k := by
    simp only [weightedLogit, d]
  have hgap_eq : ∑ k ∈ K, w k - weightedLogit p K w a b c =
      ∑ k ∈ K, w k * (1 - d k) := by
    rw [hweighted_wrong, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl ?_
    intro k hk
    ring
  have hpoint : ∀ k ∈ K, lam * (1 - d k) ≤ w k * (1 - d k) := by
    intro k hk
    exact mul_le_mul_of_nonneg_right (hw k hk)
      (sub_nonneg.mpr (Real.cos_le_one _))
  have hbound : lam * (∑ k ∈ K, (1 - d k)) ≤
      ∑ k ∈ K, w k * (1 - d k) := by
    rw [Finset.mul_sum]
    exact Finset.sum_le_sum hpoint
  have hfinal : lam * γ ≤ ∑ k ∈ K, w k * (1 - d k) := by
    have h := mul_le_mul_of_nonneg_left hfourier_gap hlam
    linarith
  rw [weightedLogit_at_sum]
  have hwrong : weightedLogit p K w a b c =
      ∑ k ∈ K, w k - ∑ k ∈ K, w k * (1 - d k) := by
    linarith
  rw [hwrong]
  linarith

/-- Tier 1 and a positive lower weight bound give a positive
    uniform weighted margin. -/
theorem weightedLogit_exists_positiveMargin
    (p : ℕ) [Fact (0 < p)]
    (K : Finset ℕ) (w : ℕ → ℝ)
    (lam : ℝ)
    (hK : K.Nonempty)
    (hlam : 0 < lam)
    (hw : ∀ k ∈ K, lam ≤ w k)
    (hcop : ∀ k ∈ K, Nat.Coprime k p) :
    ∃ γw : ℝ, 0 < γw ∧
      HasMarginAtLeast (weightedLogit p K w) γw := by
  obtain ⟨γ, hγ, hclean⟩ :=
    fourierLogit_hasMarginAtLeast p K hK hcop
  exact ⟨lam * γ, mul_pos hlam hγ,
    weightedLogit_hasMarginAtLeast
      p K w lam γ (le_of_lt hlam) hw hcop hclean⟩

/-- A negative weight can invert the correct-versus-wrong ordering. -/
lemma weightedLogit_negative_weight_wrong_wins :
    weightedLogit 4 {1} (fun _ => -1) 0 0 0 <
      weightedLogit 4 {1} (fun _ => -1) 0 0 1 := by
  unfold weightedLogit
  have h0 : (0 : ZMod 4).val = 0 := rfl
  have h1 : (1 : ZMod 4).val = 1 := by decide
  norm_num [freqAngle, Finset.sum_singleton, h0, h1]
  have hpi2 : 2 * Real.pi / 4 = Real.pi / 2 := by ring
  rw [hpi2, Real.cos_pi_div_two]
  norm_num

end

end ModAddFourierLean.Tier2
