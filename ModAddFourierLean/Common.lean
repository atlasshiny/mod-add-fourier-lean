import Mathlib.Tactic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Data.ZMod.Basic
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

open scoped BigOperators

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

/-- If an integer offset `D` is congruent to `0` modulo `p`, then the corresponding
Fourier phase is a full multiple of `2 * π`, so its cosine is `1`. -/
lemma cos_freqAngle_mul_eq_one (p k : ℕ) [Fact (0 < p)] (D : ℤ)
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

/-- Cosine of a Fourier phase depends only on the offset modulo `p`.  In other words,
replacing an integer offset by a congruent residue does not change the cosine term. -/
lemma cos_freqAngle_eq_of_modEq (p k : ℕ) [Fact (0 < p)] {D E : ℤ}
    (h : D ≡ E [ZMOD p]) :
    Real.cos (freqAngle p k * (D : ℝ)) = Real.cos (freqAngle p k * (E : ℝ)) := by
  obtain ⟨m, hm⟩ := h.dvd
  have hp : (p : ℝ) ≠ 0 := by exact_mod_cast (Fact.out : 0 < p).ne'
  have hEint : E = D + (p : ℤ) * m := by omega
  have hE : (E : ℝ) = (D : ℝ) + (p : ℝ) * (m : ℝ) := by
    rw [hEint]
    push_cast
    ring
  rw [hE]
  have hphase : freqAngle p k * ((D : ℝ) + (p : ℝ) * (m : ℝ)) =
      freqAngle p k * (D : ℝ) + (((k : ℤ) * m : ℤ) : ℝ) * (2 * Real.pi) := by
    unfold freqAngle
    push_cast
    field_simp [hp]
  rw [hphase, Real.cos_add_int_mul_two_pi]

/-- A frequency index divisible by `p` has phase an integer multiple of `2π`,
hence cosine identically `1` for every integer offset. -/
lemma cos_freqAngle_mul_eq_one_of_dvd (p k : ℕ) [Fact (0 < p)] (D : ℤ)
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

/-- For a frequency coprime to `p` and a nonzero offset, the cosine is strictly
less than `1` (otherwise the offset would have to be `0` modulo `p`). -/
lemma cos_freqAngle_lt_one (p k : ℕ) [Fact (0 < p)] (D : ℤ) (r : ℕ)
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

/-- Cosine of a shifted Fourier phase is unchanged when the integer offset is
replaced by a congruent residue. -/
lemma cos_freqAngle_add_eq_of_modEq (p k : ℕ) [Fact (0 < p)] {D E : ℤ}
    (h : D ≡ E [ZMOD p]) (φ : ℝ) :
    Real.cos (freqAngle p k * (D : ℝ) + φ) =
      Real.cos (freqAngle p k * (E : ℝ) + φ) := by
  obtain ⟨m, hm⟩ := h.dvd
  have hp : (p : ℝ) ≠ 0 := by exact_mod_cast (Fact.out : 0 < p).ne'
  have hEint : E = D + (p : ℤ) * m := by omega
  have hE : (E : ℝ) = (D : ℝ) + (p : ℝ) * (m : ℝ) := by
    rw [hEint]
    push_cast
    ring
  have hphase : freqAngle p k * (E : ℝ) + φ =
      (freqAngle p k * (D : ℝ) + φ) + (((k : ℤ) * m : ℤ) : ℝ) * (2 * Real.pi) := by
    rw [hE]
    unfold freqAngle
    push_cast
    field_simp [hp]
    ring
  rw [hphase, Real.cos_add_int_mul_two_pi]

end ModAddFourierLean
