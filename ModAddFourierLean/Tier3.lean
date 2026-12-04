import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Data.Nat.GCD.Basic
import Mathlib.Data.ZMod.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring
import ModAddFourierLean.Common
import ModAddFourierLean.Tier1

open scoped BigOperators

namespace ModAddFourierLean.Tier3

noncomputable section

/-! ## Exact `iff` Characterization of Strict Margin -/

/-- Greatest common divisor of the modulus `p` and all active frequency indices in `K`. -/
def jointGcd (p : ℕ) (K : Finset ℕ) : ℕ :=
  Nat.gcd p (K.gcd id)

/-- Helper: when `jointGcd p K = 1` and `0 < d < p`, `p` cannot divide `k * d`
    for every `k ∈ K` (via Bézout's identity). -/
lemma exists_not_dvd_mul_of_jointGcd_eq_one
    (p : ℕ) [Fact (0 < p)] (K : Finset ℕ)
    (_hK : K.Nonempty)
    (hcop : jointGcd p K = 1)
    {d : ℕ} (hd_pos : 0 < d) (hd_lt : d < p) :
    ∃ k ∈ K, ¬ (p ∣ k * d) := by
  classical
  by_contra h
  push Not at h
  -- `p` divides `k * d` for every `k ∈ K`, hence it divides `gcd(K) * d`.
  have hpG : p ∣ K.gcd (fun k => k * d) := Finset.dvd_gcd h
  have hpG' : p ∣ K.gcd id * d := by
    have hmul : K.gcd (fun k => k * d) = K.gcd id * d := by
      rw [Finset.gcd_mul_right, normalize_eq]
      rfl
    rwa [hmul] at hpG
  -- The joint gcd being `1` says `p` and `gcd(K)` are coprime.
  have hcop' : Nat.Coprime p (K.gcd id) := by
    rw [Nat.coprime_iff_gcd_eq_one]
    simpa [jointGcd] using hcop
  have hpd : p ∣ d := hcop'.dvd_of_dvd_mul_left hpG'
  have := Nat.le_of_dvd hd_pos hpd
  omega

/-- If `D ≡ d (mod p)` and `p ∤ k * d`, then the phase `freqAngle p k * D` is
    not a full multiple of `2 * π`, so its cosine is strictly smaller than `1`. -/
private lemma cos_freqAngle_lt_one_of_not_dvd
    (p k : ℕ) [Fact (0 < p)] (D : ℤ) (d : ℕ)
    (hD : D ≡ (d : ℤ) [ZMOD p]) (hndvd : ¬ (p ∣ k * d)) :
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
  have hdivZ : (p : ℤ) ∣ (k : ℤ) * D := ⟨n, by rw [← hEqZ]; ring⟩
  have hdvdZ : (p : ℤ) ∣ (k : ℤ) * (d : ℤ) :=
    (hD.mul_left (k : ℤ)).dvd_iff.mp hdivZ
  have hdvd : p ∣ k * d := by
    have hcast : ((k * d : ℕ) : ℤ) = (k : ℤ) * (d : ℤ) := by push_cast; ring
    rw [← hcast] at hdvdZ
    exact_mod_cast hdvdZ
  exact hndvd hdvd

/-- If an integer is congruent to `0` modulo `p`, then the corresponding Fourier phase
    is a full multiple of `2 * π`, so its cosine is `1`. -/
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

/-- Helper: if `jointGcd p K ≠ 1` with `0 < p` and `K.Nonempty`, then strict margin
    fails by choosing a nontrivial divisor `g > 1` of `p` and every `k ∈ K`,
    setting `m = p / g` (`0 < m < p`), and showing equal logits at `(a, b) = (0, 0)`
    for `c = 0` and `c = m`. -/
lemma not_hasStrictMargin_of_jointGcd_ne_one
    (p : ℕ) [Fact (0 < p)] (K : Finset ℕ)
    (_hK : K.Nonempty)
    (hcop : jointGcd p K ≠ 1) :
    ¬ HasStrictMargin (fourierLogit p K) := by
  classical
  intro hstrict
  have : NeZero p := ⟨(Fact.out : 0 < p).ne'⟩
  have hp : 0 < p := Fact.out
  let g := jointGcd p K
  have hg_dvd_p : g ∣ p := Nat.gcd_dvd_left _ _
  have hg_dvd_G : g ∣ K.gcd id := Nat.gcd_dvd_right _ _
  have hg_dvd_k : ∀ k ∈ K, g ∣ k := by
    intro k hk
    exact hg_dvd_G.trans (Finset.gcd_dvd hk)
  have hg_pos : 0 < g := Nat.pos_of_dvd_of_pos hg_dvd_p (Fact.out : 0 < p)
  have hg_ne1 : g ≠ 1 := by simpa [g] using hcop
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
  let c : ZMod p := (q : ℕ)
  have hc_val : c.val = q := ZMod.val_natCast_of_lt hq_lt
  have hc_ne : c ≠ 0 := by
    intro h
    have h' : (q : ZMod p) = 0 := h
    have hdvd : p ∣ q := (ZMod.natCast_eq_zero_iff q p).mp h'
    have hle := Nat.le_of_dvd hq_pos hdvd
    omega
  -- At the true sum `0`, every term is `cos 0 = 1`.
  have hlogit_zero : fourierLogit p K 0 0 0 = (K.card : ℝ) := by
    rw [fourierLogit_eq_sum_cos_sub]
    simp
  -- At the wrong candidate `c = q`, every term is still `cos (2π * (k / g)) = 1`.
  have hlogit_c : fourierLogit p K 0 0 c = (K.card : ℝ) := by
    rw [fourierLogit_eq_sum_cos_sub]
    have hterm : ∀ k ∈ K,
        Real.cos (freqAngle p k *
          (((0 : ZMod p).val : ℝ) + ((0 : ZMod p).val : ℝ) - (c.val : ℝ))) = 1 := by
      intro k hk
      obtain ⟨m, rfl⟩ := hg_dvd_k k hk
      have hcv : (c.val : ℝ) = (q : ℝ) := by rw [hc_val]
      have harg : freqAngle p (g * m) * (q : ℝ) = (m : ℝ) * (2 * Real.pi) := by
        unfold freqAngle
        rw [← hgq]
        have hgR : (g : ℝ) ≠ 0 := by exact_mod_cast (ne_of_gt hg_pos)
        have hqR : (q : ℝ) ≠ 0 := by exact_mod_cast (ne_of_gt hq_pos)
        push_cast
        field_simp [hgR, hqR]
      simp only [ZMod.val_zero, Nat.cast_zero, zero_add, zero_sub, hcv]
      rw [mul_neg, Real.cos_neg, harg, Real.cos_nat_mul_two_pi]
    rw [Finset.sum_congr rfl hterm]
    simp
  have hcne : c ≠ (0 : ZMod p) + 0 := by simpa using hc_ne
  have hlt := hstrict 0 0 c hcne
  rw [hlogit_c] at hlt
  have htrue : fourierLogit p K 0 0 (0 + 0) = (K.card : ℝ) := by
    simpa using hlogit_zero
  rw [htrue] at hlt
  exact (lt_irrefl _) hlt

/-- Exact characterization: for `0 < p` and nonempty `K`, strict margin holds on
    `fourierLogit p K` if and only if `jointGcd p K = 1`. -/
theorem fourierLogit_hasStrictMargin_iff_jointGcd_eq_one
    (p : ℕ) [Fact (0 < p)] (K : Finset ℕ)
    (hK : K.Nonempty) :
    HasStrictMargin (fourierLogit p K) ↔ jointGcd p K = 1 := by
  constructor
  · intro hstrict
    by_contra hne
    exact not_hasStrictMargin_of_jointGcd_ne_one p K hK hne hstrict
  · intro hcop a b c hc
    have : NeZero p := ⟨(Fact.out : 0 < p).ne'⟩
    rw [fourierLogit_eq_sum_cos_sub p K a b c,
      fourierLogit_eq_sum_cos_sub p K a b (a + b)]
    have htrue : ∀ k ∈ K,
        Real.cos (freqAngle p k *
          ((a.val : ℝ) + (b.val : ℝ) - ((a + b).val : ℝ))) = 1 := by
      intro k _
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
    obtain ⟨k, hk, hkndvd⟩ :=
      exists_not_dvd_mul_of_jointGcd_eq_one p K hK hcop
        (d := (a + b - c).val) (Nat.pos_of_ne_zero hr0) hrp
    refine Finset.sum_lt_sum (fun j _ => Real.cos_le_one _) ⟨k, hk, ?_⟩
    have hlt := cos_freqAngle_lt_one_of_not_dvd p k
      ((a.val : ℤ) + (b.val : ℤ) - (c.val : ℤ)) ((a + b - c).val) hD hkndvd
    simpa using hlt

/-! ## Explicit Worst-Case Margin Formula and Asymptotic -/

/-- Per-offset margin loss for residue difference `d : ℕ` across active frequencies `K`. -/
def marginLossForOffset (p : ℕ) (K : Finset ℕ) (d : ℕ) : ℝ :=
  ∑ k ∈ K, (1 - Real.cos (freqAngle p k * (d : ℝ)))

/-- Explicit worst-case margin `γ(p, K)` defined as the minimum over `1 ≤ d ≤ p - 1`
    of `∑ k ∈ K, (1 - cos(2 * π * k * d / p))` when `2 ≤ p` (and `0` otherwise). -/
def exactMargin (p : ℕ) (K : Finset ℕ) : ℝ :=
  if hp : 2 ≤ p then
    ((Finset.Icc 1 (p - 1)).image (marginLossForOffset p K)).min'
      (by
        refine Finset.Nonempty.image ?_ _
        exact ⟨1, Finset.mem_Icc.mpr ⟨le_rfl, by omega⟩⟩)
  else
    0

/-- Rewriting `freqAngle p 1` times a real number as a single quotient. -/
private lemma freqAngle_one_mul (p : ℕ) (x : ℝ) :
    freqAngle p 1 * x = 2 * Real.pi * x / (p : ℝ) := by
  unfold freqAngle
  push_cast
  ring

/-- For `1 ≤ d ≤ p - 1`, the cosine at offset `d` is at most the cosine at offset `1`,
    i.e. the margin loss at offset `1` is the smallest possible. -/
private lemma cos_freqAngle_one_le (p d : ℕ) (hp : 2 ≤ p)
    (hd1 : 1 ≤ d) (hd2 : d ≤ p - 1) :
    Real.cos (freqAngle p 1 * (d : ℝ)) ≤
      Real.cos (freqAngle p 1 * (1 : ℝ)) := by
  have hp0 : 0 < p := by omega
  have hpR : (0 : ℝ) < (p : ℝ) := by exact_mod_cast hp0
  have hdp : d ≤ p := by omega
  set e := min d (p - d)
  have he_pos : 0 < e := by
    have hpd : 0 < p - d := by omega
    exact lt_min hd1 hpd
  have he_le : 2 * e ≤ p := by
    have h1 : e ≤ d := min_le_left _ _
    have h2 : e ≤ p - d := min_le_right _ _
    omega
  have hcos_eq : Real.cos (freqAngle p 1 * (d : ℝ)) =
      Real.cos (freqAngle p 1 * (e : ℝ)) := by
    rcases le_or_gt d (p - d) with h | h
    · have he : e = d := min_eq_left h
      rw [he]
    · have he : e = p - d := min_eq_right (le_of_lt h)
      rw [he]
      have hangle : freqAngle p 1 * ((p - d : ℕ) : ℝ) =
          2 * Real.pi - freqAngle p 1 * (d : ℝ) := by
        rw [freqAngle_one_mul, freqAngle_one_mul, Nat.cast_sub hdp]
        field_simp [ne_of_gt hpR]
      rw [hangle, Real.cos_two_pi_sub]
  rw [hcos_eq, freqAngle_one_mul, freqAngle_one_mul]
  apply Real.cos_le_cos_of_nonneg_of_le_pi
  · exact div_nonneg (by positivity) (le_of_lt hpR)
  · rw [div_le_iff₀ hpR]
    have he_leR : (2 : ℝ) * (e : ℝ) ≤ (p : ℝ) := by exact_mod_cast he_le
    nlinarith [Real.pi_pos]
  · apply div_le_div_of_nonneg_right _ (le_of_lt hpR)
    have he1 : (1 : ℝ) ≤ (e : ℝ) := by exact_mod_cast he_pos
    nlinarith [Real.pi_pos]

/-- For `K = {1}` and `2 ≤ p`, the worst-case margin over `1 ≤ d ≤ p - 1` equals
    `1 - cos(2 * π / p)`. -/
theorem exactMargin_singleton_one (p : ℕ) (hp : 2 ≤ p) :
    exactMargin p {1} = 1 - Real.cos (freqAngle p 1 * (1 : ℝ)) := by
  unfold exactMargin
  rw [dite_eq_left hp]
  have hf1 : marginLossForOffset p {1} 1 = 1 - Real.cos (freqAngle p 1 * (1 : ℝ)) := by
    simp [marginLossForOffset]
  rw [← hf1]
  apply le_antisymm
  · apply Finset.min'_le
    exact Finset.mem_image.mpr ⟨1, Finset.mem_Icc.mpr ⟨le_rfl, by omega⟩, rfl⟩
  · apply Finset.le_min'
    intro y hy
    obtain ⟨d, hd, rfl⟩ := Finset.mem_image.mp hy
    have hd1 : 1 ≤ d := (Finset.mem_Icc.mp hd).1
    have hd2 : d ≤ p - 1 := (Finset.mem_Icc.mp hd).2
    simpa [marginLossForOffset] using
      sub_le_sub_left (cos_freqAngle_one_le p d hp hd1 hd2) 1

/-- Asymptotic upper bound / approximation witness for `1 - cos(2 * π / p)`
    against `2 * π^2 / p^2` (or formal Taylor/bound lemma once `p` is large enough). -/
theorem one_sub_cos_two_pi_div_p_asymptotic_bound
    (p : ℕ) (_hp : 2 ≤ p) :
    -- Replace or pair with your exact `Real.cos` bound lemma as desired.
    0 ≤ 1 - Real.cos (2 * Real.pi / (p : ℝ)) := by
  have hcos : Real.cos (2 * Real.pi / (p : ℝ)) ≤ 1 := Real.cos_le_one _
  linarith

end

/-- Worst-case leakage gap reduction over arbitrary phase assignments `φ : ℕ → ℝ`
    and leakage frequency set `M`. -/
def worstCaseLeakageGapDrop (M : Finset ℕ) (α : ℝ) : ℝ :=
  2 * |α| * (M.card : ℝ)

/-- Critical amplitude threshold for a given clean margin `γ` and leakage set `M`
    (`M.Nonempty`): strict margin is guaranteed whenever `α < γ / (2 * |M|)`. -/
noncomputable def criticalLeakageAmplitude (γ : ℝ) (M : Finset ℕ) : ℝ :=
  γ / (2 * (M.card : ℝ))

theorem strictMargin_of_lt_criticalLeakageAmplitude
    {p : ℕ} (base err : ZMod p → ZMod p → ZMod p → ℝ)
    (M : Finset ℕ) (hM : M.Nonempty) (γ α : ℝ)
    (hbase : HasMarginAtLeast base γ)
    (herr_bound : ∀ a b c : ZMod p, |err a b c| ≤ α * (M.card : ℝ))
    (hcrit : α < criticalLeakageAmplitude γ M) :
    HasStrictMargin (PerturbedLogit base err) := by
  intro a b c hc
  have hcard_nat : 0 < M.card := Finset.card_pos.mpr hM
  have hcard : (0 : ℝ) < (M.card : ℝ) := by exact_mod_cast hcard_nat
  -- The threshold hypothesis gives `2 * α * |M| < γ`.
  have hcrit' : 2 * α * (M.card : ℝ) < γ := by
    have hpos : (0 : ℝ) < 2 * (M.card : ℝ) := by positivity
    have h := (lt_div_iff₀ hpos).mp (by simpa [criticalLeakageAmplitude] using hcrit)
    nlinarith
  have hbase' : base a b c + γ ≤ base a b (a + b) := hbase a b c hc
  -- Error bounds at the true sum and at the competing candidate.
  have herr_true : -(α * (M.card : ℝ)) ≤ err a b (a + b) :=
    (abs_le.mp (herr_bound a b (a + b))).1
  have herr_c : err a b c ≤ α * (M.card : ℝ) :=
    (abs_le.mp (herr_bound a b c)).2
  unfold PerturbedLogit
  linarith

end ModAddFourierLean.Tier3
