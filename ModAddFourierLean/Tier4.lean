import Mathlib.Tactic
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Data.ZMod.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring
import ModAddFourierLean.Common
import ModAddFourierLean.Tier1
import ModAddFourierLean.Tier2a
import ModAddFourierLean.Tier3

open scoped BigOperators

namespace ModAddFourierLean.Tier4

noncomputable section

/-- Generalized weighted Fourier logit with arbitrary real weights `w : ℕ → ℝ`.
This is a thin alias for `Tier2.weightedLogit`; no separate implementation is maintained. -/
abbrev signedWeightedLogit (p : ℕ) (K : Finset ℕ) (w : ℕ → ℝ)
    (a b c : ZMod p) : ℝ :=
  Tier2.weightedLogit p K w a b c

/-- Unequal positive weights (`0 < w k` for all `k ∈ K`) preserve strict margin on a
    nonempty coprime frequency set `K`.  This is exactly
    `Tier2.weightedLogit_hasStrictMargin`, restated for the signed alias. -/
theorem unequal_positive_weights_hasStrictMargin
    (p : ℕ) [Fact (0 < p)] (K : Finset ℕ) (w : ℕ → ℝ)
    (hK : K.Nonempty)
    (hpos : ∀ k ∈ K, 0 < w k)
    (hcop : ∀ k ∈ K, Nat.Coprime k p) :
    HasStrictMargin (signedWeightedLogit p K w) := by
  simpa [signedWeightedLogit] using
    Tier2.weightedLogit_hasStrictMargin p K w hK hpos hcop

/-- The score gap of the weighted Fourier logit is exactly the weighted per-offset
`1 - cos` loss.  This is the periodicity bridge used to characterize signed weights. -/
lemma signedWeightedLogit_gap_eq_sum
    (p : ℕ) [Fact (0 < p)] (K : Finset ℕ) (w : ℕ → ℝ)
    (a b c : ZMod p) :
    signedWeightedLogit p K w a b (a + b) - signedWeightedLogit p K w a b c =
      ∑ k ∈ K, w k * (1 - Real.cos (freqAngle p k * ((a + b - c).val : ℝ))) := by
  have : NeZero p := ⟨(Fact.out : 0 < p).ne'⟩
  rw [show signedWeightedLogit p K w a b (a + b) = ∑ k ∈ K, w k from
    Tier2.weightedLogit_at_sum p K w a b]
  simp only [signedWeightedLogit, ModAddFourierLean.Tier2.weightedLogit]
  rw [← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl ?_
  intro k _
  have hD : ((a.val : ℤ) + (b.val : ℤ) - (c.val : ℤ)) ≡
      ((a + b - c).val : ℤ) [ZMOD p] := by
    apply (ZMod.intCast_eq_intCast_iff _ _ p).mp
    simp
  have hcos : Real.cos (freqAngle p k *
      ((a.val : ℝ) + (b.val : ℝ) - (c.val : ℝ))) =
      Real.cos (freqAngle p k * ((a + b - c).val : ℝ)) := by
    simpa using cos_freqAngle_eq_of_modEq p k hD
  rw [hcos]
  ring

/-- Exact characterization of strict margin for arbitrary (signed) weights: the logit is
strictly correct iff every nonzero offset has strictly positive weighted `1 - cos` loss.
This is the finite/orbit-level answer for signed weights; structural simplifications of
the condition are a separate question. -/
theorem signedWeightedLogit_hasStrictMargin_iff
    (p : ℕ) [Fact (0 < p)] (K : Finset ℕ) (w : ℕ → ℝ) :
    HasStrictMargin (signedWeightedLogit p K w) ↔
      ∀ d ∈ Finset.Icc 1 (p - 1),
        0 < ∑ k ∈ K, w k * (1 - Real.cos (freqAngle p k * (d : ℝ))) := by
  constructor
  · intro h d hd
    have hd1 : 1 ≤ d := (Finset.mem_Icc.mp hd).1
    have hd2 : d ≤ p - 1 := (Finset.mem_Icc.mp hd).2
    have hdpos : 0 < d := by omega
    have hdlt : d < p := by omega
    let a : ZMod p := (d : ZMod p)
    let b : ZMod p := 0
    let c : ZMod p := 0
    have hc : c ≠ a + b := by
      intro hEq
      have hzero : (d : ZMod p) = 0 := by
        simpa [a, b, c] using hEq.symm
      have hdvd : p ∣ d := (ZMod.natCast_eq_zero_iff d p).mp hzero
      have hle : p ≤ d := Nat.le_of_dvd hdpos hdvd
      omega
    have hgap := signedWeightedLogit_gap_eq_sum p K w a b c
    have hval : (a + b - c).val = d := by
      simp [a, b, c, ZMod.val_natCast_of_lt hdlt]
    rw [hval] at hgap
    have hpos := h a b c hc
    linarith
  · intro h a b c hc
    have : NeZero p := ⟨(Fact.out : 0 < p).ne'⟩
    have hr0 : (a + b - c).val ≠ 0 := by
      intro hr
      have hzero : a + b - c = 0 := (ZMod.val_eq_zero (a + b - c)).mp hr
      exact hc (sub_eq_zero.mp hzero).symm
    have hrp : (a + b - c).val < p := ZMod.val_lt _
    have hd1 : 1 ≤ (a + b - c).val := Nat.succ_le_of_lt (Nat.pos_of_ne_zero hr0)
    have hd2 : (a + b - c).val ≤ p - 1 := by omega
    have hmem : (a + b - c).val ∈ Finset.Icc 1 (p - 1) :=
      Finset.mem_Icc.mpr ⟨hd1, hd2⟩
    have hpos := h _ hmem
    have hgap := signedWeightedLogit_gap_eq_sum p K w a b c
    linarith

/-- For strictly positive weights on active frequencies `K`, strict margin holds
    if and only if the modulus and `K` are jointly coprime. -/
theorem signedWeightedLogit_hasStrictMargin_iff_of_pos
    (p : ℕ) [Fact (0 < p)] (K : Finset ℕ) (w : ℕ → ℝ)
    (hw : ∀ k ∈ K, 0 < w k) :
    HasStrictMargin (signedWeightedLogit p K w) ↔ Tier3.jointGcd p K = 1 := by
  classical
  rw [signedWeightedLogit_hasStrictMargin_iff]
  constructor
  · intro hmargin
    by_contra hne
    let g := Tier3.jointGcd p K
    have hg_dvd_p : g ∣ p := Nat.gcd_dvd_left _ _
    have hg_dvd_G : g ∣ K.gcd id := Nat.gcd_dvd_right _ _
    have hg_dvd_k : ∀ k ∈ K, g ∣ k := by
      intro k hk
      exact hg_dvd_G.trans (Finset.gcd_dvd hk)
    have hp : 0 < p := Fact.out
    have hg_pos : 0 < g := Nat.pos_of_dvd_of_pos hg_dvd_p (Fact.out : 0 < p)
    have hg_ne1 : g ≠ 1 := by simpa [g] using hne
    have hg_gt1 : 1 < g :=
      lt_of_le_of_ne (Nat.succ_le_of_lt hg_pos) (Ne.symm hg_ne1)
    let q := p / g
    have hgq : g * q = p := by
      dsimp [q]
      exact Nat.mul_div_cancel' hg_dvd_p
    have hq_pos : 0 < q := by
      by_contra h
      have hq0 : q = 0 := Nat.eq_zero_of_not_pos h
      rw [hq0, mul_zero] at hgq
      omega
    have hq_lt : q < p := by
      rw [← hgq]
      simpa using Nat.mul_lt_mul_of_pos_right hg_gt1 hq_pos
    have hq_mem : q ∈ Finset.Icc 1 (p - 1) := by
      exact Finset.mem_Icc.mpr ⟨hq_pos, by omega⟩
    have hcos : ∀ k ∈ K, Real.cos (freqAngle p k * (q : ℝ)) = 1 := by
      intro k hk
      obtain ⟨m, rfl⟩ := hg_dvd_k k hk
      have harg : freqAngle p (g * m) * (q : ℝ) =
          (m : ℝ) * (2 * Real.pi) := by
        unfold freqAngle
        rw [← hgq]
        have hgR : (g : ℝ) ≠ 0 := by exact_mod_cast (ne_of_gt hg_pos)
        have hqR : (q : ℝ) ≠ 0 := by exact_mod_cast (ne_of_gt hq_pos)
        push_cast
        field_simp [hgR, hqR]
      rw [harg, Real.cos_nat_mul_two_pi]
    have hzero :
        (∑ k ∈ K, w k * (1 - Real.cos (freqAngle p k * (q : ℝ)))) = 0 := by
      apply Finset.sum_eq_zero
      intro k hk
      rw [hcos k hk]
      ring
    have hpos := hmargin q hq_mem
    rw [hzero] at hpos
    exact (lt_irrefl 0) hpos
  · intro hcop d hd
    have hdpos : 0 < d := by
      have hd1 : 1 ≤ d := (Finset.mem_Icc.mp hd).1
      omega
    have hdlt : d < p := by
      have hd2 : d ≤ p - 1 := (Finset.mem_Icc.mp hd).2
      omega
    obtain ⟨k, hk, hndvd⟩ :=
      Tier3.exists_not_dvd_mul_of_jointGcd_eq_one p K hcop
        (d := d) hdpos hdlt
    have hD : (d : ℤ) ≡ (d : ℤ) [ZMOD p] := Int.ModEq.refl _
    have hcos : Real.cos (freqAngle p k * (d : ℝ)) < 1 :=
      Tier3.cos_freqAngle_lt_one_of_not_dvd p k (d : ℤ) d hD hndvd
    have hterm : 0 < w k * (1 - Real.cos (freqAngle p k * (d : ℝ))) :=
      mul_pos (hw k hk) (by linarith)
    have hnonneg : ∀ j ∈ K,
        0 ≤ w j * (1 - Real.cos (freqAngle p j * (d : ℝ))) := by
      intro j hj
      exact mul_nonneg (le_of_lt (hw j hj))
        (sub_nonneg.mpr (Real.cos_le_one _))
    have hsum :
        w k * (1 - Real.cos (freqAngle p k * (d : ℝ))) ≤
          ∑ j ∈ K, w j * (1 - Real.cos (freqAngle p j * (d : ℝ))) :=
      Finset.single_le_sum (fun j hj => hnonneg j hj) hk
    exact lt_of_lt_of_le hterm hsum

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
  simp only [signedWeightedLogit, ModAddFourierLean.Tier2.weightedLogit]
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

/-- A sufficient condition for retaining strict margin when negative weights occur only
on **constant terms** (`p ∣ k`).  Such terms contribute `w k` to every candidate score,
so they cancel in every gap regardless of the sign of `w k`. This sufficient condition does not
assert that negative informative weights always destroy correctness.  On every informative (coprime) index the weight must be
strictly positive, and at least one such index must be present.

This deliberately does **not** cover negative weights on informative frequencies: the
exact condition for arbitrary signed weights is
`signedWeightedLogit_hasStrictMargin_iff`.  The orbit results below give a structural reduction for paired frequencies;
the general condition remains a finite positivity check. -/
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
    simp only [signedWeightedLogit, ModAddFourierLean.Tier2.weightedLogit]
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
  simp only [signedWeightedLogit, ModAddFourierLean.Tier2.weightedLogit]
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
  · have hcos := cos_freqAngle_lt_one p k0
      ((a.val : ℤ) + (b.val : ℤ) - (c.val : ℤ)) ((a + b - c).val) hD hr0 hrp hcop0
    have hcos' : Real.cos (freqAngle p k0 *
        ((a.val : ℝ) + (b.val : ℝ) - (c.val : ℝ))) < 1 := by
      simpa using hcos
    nlinarith

/-! ## Orbit structure of signed weights -/

/-- Frequencies `k` and `p - k` give identical cosines at every integer offset, since
    their phases are negatives modulo `2 * π`.  Thus only the orbit-aggregated weight
    `w k + w (p - k)` matters when both distinct frequencies are active. -/
lemma cos_freqAngle_compl (p k : ℕ) [Fact (0 < p)] (hk : k ≤ p) (D : ℤ) :
    Real.cos (freqAngle p (p - k) * (D : ℝ)) =
      Real.cos (freqAngle p k * (D : ℝ)) := by
  have hp : (p : ℝ) ≠ 0 := by exact_mod_cast (Fact.out : 0 < p).ne'
  have hphase : freqAngle p (p - k) * (D : ℝ) =
      -(freqAngle p k * (D : ℝ)) + ((D : ℤ) : ℝ) * (2 * Real.pi) := by
    unfold freqAngle
    rw [Nat.cast_sub hk]
    field_simp [hp]
    ring
  rw [hphase, Real.cos_add_int_mul_two_pi, Real.cos_neg]

/-- At a paired orbit `{k, p - k}`, the weighted cosine terms combine into a single
    coefficient `w k + w (p - k)` multiplying the shared cosine.  This is the orbit
    aggregation that underlies any structural simplification of the signed-weight
    characterization. -/
lemma weightedLogit_orbit_pair
    (p : ℕ) [Fact (0 < p)] (w : ℕ → ℝ) (k : ℕ) (hk : k ≤ p) (D : ℤ) :
    w k * Real.cos (freqAngle p k * (D : ℝ)) +
      w (p - k) * Real.cos (freqAngle p (p - k) * (D : ℝ)) =
    (w k + w (p - k)) * Real.cos (freqAngle p k * (D : ℝ)) := by
  have hcos_eq : Real.cos (freqAngle p (p - k) * (D : ℝ)) =
      Real.cos (freqAngle p k * (D : ℝ)) := by
    exact cos_freqAngle_compl p k hk D
  rw [hcos_eq]
  ring

/-- A genuine two-element active orbit reduces to a singleton with the aggregate
weight. The distinctness hypothesis excludes self-paired residues (0 and p/2). -/
lemma signedWeightedLogit_pair_eq_singleton
    (p : ℕ) [Fact (0 < p)] (w : ℕ → ℝ) (k : ℕ)
    (hk : k ≤ p) (hne : k ≠ p - k) (a b c : ZMod p) :
    signedWeightedLogit p {k, p - k} w a b c =
      signedWeightedLogit p {k} (fun _ => w k + w (p - k)) a b c := by
  classical
  simp only [signedWeightedLogit, ModAddFourierLean.Tier2.weightedLogit]
  rw [Finset.sum_insert (by simpa using hne), Finset.sum_singleton,
    Finset.sum_singleton]
  have hcos := cos_freqAngle_compl p k hk
    ((a.val : ℤ) + (b.val : ℤ) - (c.val : ℤ))
  have hcos' :
      Real.cos (freqAngle p (p - k) *
        ((a.val : ℝ) + (b.val : ℝ) - (c.val : ℝ))) =
      Real.cos (freqAngle p k *
        ((a.val : ℝ) + (b.val : ℝ) - (c.val : ℝ))) := by
    simpa only [Int.cast_sub, Int.cast_add, Int.cast_natCast] using hcos
  rw [hcos']
  ring

/-- For a distinct coprime pair, strict correctness is equivalent to positivity
of the aggregate weight, not positivity of each individual weight. -/
theorem signedWeightedLogit_pair_hasStrictMargin_iff
    (p : ℕ) [Fact (0 < p)] (w : ℕ → ℝ) (k : ℕ)
    (hp : 2 ≤ p) (hk : k ≤ p) (hne : k ≠ p - k)
    (hcop : Nat.Coprime k p) :
    HasStrictMargin (signedWeightedLogit p {k, p - k} w) ↔
      0 < w k + w (p - k) := by
  have heq : signedWeightedLogit p {k, p - k} w =
      signedWeightedLogit p {k} (fun _ => w k + w (p - k)) := by
    funext a b c
    exact signedWeightedLogit_pair_eq_singleton p w k hk hne a b c
  rw [heq, signedWeightedLogit_hasStrictMargin_iff]
  constructor
  · intro h
    have hmem : 1 ∈ Finset.Icc 1 (p - 1) := by
      simp only [Finset.mem_Icc]
      omega
    have hgap := h 1 hmem
    simp only [Finset.sum_singleton, Nat.cast_one, mul_one] at hgap
    have hcos : Real.cos (freqAngle p k) < 1 := by
      simpa using cos_freqAngle_lt_one p k (1 : ℤ) 1 (by rfl)
        (by decide) (by omega) hcop
    by_contra hnot
    have hprod := mul_nonpos_of_nonpos_of_nonneg (le_of_not_gt hnot)
      (le_of_lt (sub_pos.mpr hcos))
    linarith
  · intro hpos d hd
    have hd1 := (Finset.mem_Icc.mp hd).1
    have hd2 := (Finset.mem_Icc.mp hd).2
    have hcos : Real.cos (freqAngle p k * (d : ℝ)) < 1 := by
      simpa using cos_freqAngle_lt_one p k (d : ℤ) d (by rfl)
        (by omega) (by omega) hcop
    simpa only [Finset.sum_singleton] using mul_pos hpos (sub_pos.mpr hcos)

/-- Negative informative weights can be harmless: the paired cosine coefficients
2 and -1 aggregate to a positive coefficient on modulus 4. -/
theorem informative_mixed_sign_hasStrictMargin :
    HasMixedSigns ({1, 3} : Finset ℕ)
      (fun k => if k = 1 then (2 : ℝ) else -1) ∧
    HasStrictMargin (signedWeightedLogit 4 {1, 3}
      (fun k => if k = 1 then (2 : ℝ) else -1)) := by
  have : Fact (0 < 4) := ⟨by norm_num⟩
  constructor
  · constructor
    · exact ⟨1, by simp, by norm_num⟩
    · exact ⟨3, by simp, by norm_num⟩
  · apply (signedWeightedLogit_pair_hasStrictMargin_iff 4
      (fun k => if k = 1 then (2 : ℝ) else -1) 1
      (by norm_num) (by norm_num) (by norm_num) (by decide)).mpr
    norm_num

end

end ModAddFourierLean.Tier4
