import Mathlib.Tactic
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Analysis.Complex.Trigonometric
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Data.Nat.GCD.Basic
import Mathlib.Data.ZMod.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring
import ModAddFourierLean.Common
import ModAddFourierLean.Tier1
import ModAddFourierLean.Tier2c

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

/-- Helper: if `jointGcd p K ≠ 1` with `0 < p` and `K.Nonempty`, then strict margin
    fails by choosing a nontrivial divisor `g > 1` of `p` and every `k ∈ K`,
    setting `m = p / g` (`0 < m < p`), and showing equal logits at `(a, b) = (0, 0)`
    for `c = 0` and `c = m`. -/
lemma not_hasStrictMargin_of_jointGcd_ne_one
    (p : ℕ) [Fact (0 < p)] (K : Finset ℕ)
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

/-- Exact characterization: for `0 < p` and arbitrary `K` (including empty), strict margin holds on
    `fourierLogit p K` if and only if `jointGcd p K = 1`. -/
theorem fourierLogit_hasStrictMargin_iff_jointGcd_eq_one
    (p : ℕ) [Fact (0 < p)] (K : Finset ℕ) :
    HasStrictMargin (fourierLogit p K) ↔ jointGcd p K = 1 := by
  classical
  have : NeZero p := ⟨(Fact.out : 0 < p).ne'⟩
  constructor
  · intro hstrict
    by_contra hne
    exact not_hasStrictMargin_of_jointGcd_ne_one p K hne hstrict
  · intro hcop a b c hc

    rw [fourierLogit_eq_sum_cos_sub p K a b c,
      fourierLogit_eq_sum_cos_sub p K a b (a + b)]

    have htrue :
        ∀ k ∈ K,
          Real.cos
            (freqAngle p k *
              ((a.val : ℝ) + (b.val : ℝ) -
                ((a + b).val : ℝ))) = 1 := by
      intro k _
      have hD :
          ((a.val : ℤ) + (b.val : ℤ) -
            ((a + b).val : ℤ)) ≡ 0 [ZMOD p] := by
        apply (ZMod.intCast_eq_intCast_iff _ 0 p).mp
        simp
      simpa only [Int.cast_sub, Int.cast_add, Int.cast_natCast] using
        cos_freqAngle_mul_eq_one p k
          ((a.val : ℤ) + (b.val : ℤ) -
            ((a + b).val : ℤ)) hD

    rw [Finset.sum_congr rfl htrue]

    have hr0 : (a + b - c).val ≠ 0 := by
      intro hr
      have hzero : a + b - c = 0 :=
        (ZMod.val_eq_zero (a + b - c)).mp hr
      exact hc (sub_eq_zero.mp hzero).symm

    have hrp : (a + b - c).val < p :=
      ZMod.val_lt (a + b - c)

    have hD :
        ((a.val : ℤ) + (b.val : ℤ) - (c.val : ℤ)) ≡
          ((a + b - c).val : ℤ) [ZMOD p] := by
      apply (ZMod.intCast_eq_intCast_iff _ _ p).mp
      simp

    obtain ⟨k, hk, hkndvd⟩ :=
      exists_not_dvd_mul_of_jointGcd_eq_one p K hcop
        (d := (a + b - c).val)
        (Nat.pos_of_ne_zero hr0) hrp

    refine Finset.sum_lt_sum
      (fun j _ => Real.cos_le_one _) ⟨k, hk, ?_⟩

    simpa only [Int.cast_sub, Int.cast_add, Int.cast_natCast] using
      cos_freqAngle_lt_one_of_not_dvd p k
        ((a.val : ℤ) + (b.val : ℤ) - (c.val : ℤ))
        ((a + b - c).val) hD hkndvd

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

/-- The clean score gap at a wrong candidate equals the per-offset margin loss. -/
lemma fourierLogit_gap_eq_marginLoss
    (p : ℕ) [Fact (0 < p)] (K : Finset ℕ) (a b c : ZMod p) :
    fourierLogit p K a b (a + b) - fourierLogit p K a b c =
      marginLossForOffset p K ((a + b - c).val) := by
  have : NeZero p := ⟨(Fact.out : 0 < p).ne'⟩
  rw [fourierLogit_eq_sum_cos_sub p K a b (a + b),
    fourierLogit_eq_sum_cos_sub p K a b c]
  have htrue : ∀ k ∈ K,
      Real.cos (freqAngle p k *
        ((a.val : ℝ) + (b.val : ℝ) - ((a + b).val : ℝ))) = 1 := by
    intro k _
    have hD : ((a.val : ℤ) + (b.val : ℤ) - ((a + b).val : ℤ)) ≡ 0 [ZMOD p] := by
      apply (ZMod.intCast_eq_intCast_iff _ 0 p).mp
      simp
    simpa using cos_freqAngle_mul_eq_one p k _ hD
  rw [Finset.sum_congr rfl htrue, ← Finset.sum_sub_distrib]
  unfold marginLossForOffset
  refine Finset.sum_congr rfl ?_
  intro k _
  have hD : ((a.val : ℤ) + (b.val : ℤ) - (c.val : ℤ)) ≡
      ((a + b - c).val : ℤ) [ZMOD p] := by
    apply (ZMod.intCast_eq_intCast_iff _ _ p).mp
    simp
  have hcos : Real.cos (freqAngle p k * ((a.val : ℝ) + (b.val : ℝ) - (c.val : ℝ))) =
      Real.cos (freqAngle p k * ((a + b - c).val : ℝ)) := by
    simpa using cos_freqAngle_eq_of_modEq p k hD
  rw [hcos]

/-- The explicit margin `exactMargin p K` is achieved: it is a valid uniform margin
for the clean Fourier logit. -/
theorem fourierLogit_hasMarginAtLeast_exactMargin
    (p : ℕ) [Fact (0 < p)] (K : Finset ℕ) :
    HasMarginAtLeast (fourierLogit p K) (exactMargin p K) := by
  have : NeZero p := ⟨(Fact.out : 0 < p).ne'⟩
  have hp0 : 0 < p := Fact.out
  intro a b c hc
  by_cases hp : 2 ≤ p
  · have hr0 : (a + b - c).val ≠ 0 := by
      intro hr
      have hzero : a + b - c = 0 := (ZMod.val_eq_zero (a + b - c)).mp hr
      exact hc (sub_eq_zero.mp hzero).symm
    have hrp : (a + b - c).val < p := ZMod.val_lt _
    have hd1 : 1 ≤ (a + b - c).val := Nat.succ_le_of_lt (Nat.pos_of_ne_zero hr0)
    have hd2 : (a + b - c).val ≤ p - 1 := by omega
    have hmem : marginLossForOffset p K ((a + b - c).val) ∈
        (Finset.Icc 1 (p - 1)).image (marginLossForOffset p K) :=
      Finset.mem_image.mpr ⟨_, Finset.mem_Icc.mpr ⟨hd1, hd2⟩, rfl⟩
    have hmin : exactMargin p K ≤ marginLossForOffset p K ((a + b - c).val) := by
      unfold exactMargin
      rw [dite_eq_left hp]
      exact Finset.min'_le _ _ hmem
    have hgap := fourierLogit_gap_eq_marginLoss p K a b c
    linarith
  · have hp1 : p = 1 := by omega
    have : Subsingleton (ZMod p) := (ZMod.subsingleton_iff).mpr hp1
    exact absurd (Subsingleton.elim c (a + b)) hc

/-- The explicit margin `exactMargin p K` is sharp for `2 ≤ p`: no larger uniform
margin can be guaranteed. -/
theorem not_hasMarginAtLeast_of_lt_exactMargin
    (p : ℕ) [Fact (0 < p)] (K : Finset ℕ) (hp : 2 ≤ p) {γ : ℝ}
    (hγ : exactMargin p K < γ) :
    ¬ HasMarginAtLeast (fourierLogit p K) γ := by
  have : NeZero p := ⟨(Fact.out : 0 < p).ne'⟩
  have hp0 : 0 < p := Fact.out
  intro hmargin
  let S := (Finset.Icc 1 (p - 1)).image (marginLossForOffset p K)
  have hS : S.Nonempty := by
    refine Finset.Nonempty.image ?_ _
    exact ⟨1, Finset.mem_Icc.mpr ⟨le_rfl, by omega⟩⟩
  have hmem : exactMargin p K ∈ S := by
    unfold exactMargin
    rw [dite_eq_left hp]
    exact Finset.min'_mem _ _
  obtain ⟨d, hd, hdeq⟩ := Finset.mem_image.mp hmem
  have hd1 : 1 ≤ d := (Finset.mem_Icc.mp hd).1
  have hd2 : d ≤ p - 1 := (Finset.mem_Icc.mp hd).2
  have hdpos : 0 < d := by omega
  have hdlt : d < p := by omega
  let a : ZMod p := (d : ZMod p)
  let b : ZMod p := 0
  let c : ZMod p := 0
  have hc : c ≠ a + b := by
    intro h
    have hzero : (d : ZMod p) = 0 := by
      simpa [a, b, c] using h.symm
    have hdvd : p ∣ d := (ZMod.natCast_eq_zero_iff d p).mp hzero
    have hle : p ≤ d := Nat.le_of_dvd hdpos hdvd
    omega
  have hgap := fourierLogit_gap_eq_marginLoss p K a b c
  have hval : (a + b - c).val = d := by
    simp [a, b, c, ZMod.val_natCast_of_lt hdlt]
  rw [hval] at hgap
  have hcycle : γ ≤ exactMargin p K := by
    have h := hmargin a b c hc
    linarith
  linarith

/-- Two-sided quadratic control of the worst-case singleton margin:
`1 - cos(2π/p)` lies between `8/p²` and `2π²/p²` for `p ≥ 2`.  In particular the
margin is `Θ(1/p²)` with explicit constants. -/
theorem one_sub_cos_two_pi_div_p_asymptotic_bound
    (p : ℕ) (hp : 2 ≤ p) :
    8 / (p : ℝ) ^ 2 ≤ 1 - Real.cos (2 * Real.pi / (p : ℝ)) ∧
    1 - Real.cos (2 * Real.pi / (p : ℝ)) ≤ 2 * Real.pi ^ 2 / (p : ℝ) ^ 2 := by
  have hp0 : (0 : ℝ) < (p : ℝ) := by exact_mod_cast (by omega : 0 < p)
  have hpne : (p : ℝ) ≠ 0 := ne_of_gt hp0
  set x : ℝ := 2 * Real.pi / (p : ℝ) with hx
  have hx_nonneg : 0 ≤ x := by
    rw [hx]
    positivity
  have hx_abs : |x| ≤ Real.pi := by
    rw [abs_of_nonneg hx_nonneg, hx, div_le_iff₀ hp0]
    have hpR : (2 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hp
    nlinarith [Real.pi_pos]
  constructor
  · have hchord := Real.cos_le_one_sub_mul_cos_sq (x := x) hx_abs
    have hconst : (2 / Real.pi ^ 2) * x ^ 2 = 8 / (p : ℝ) ^ 2 := by
      rw [hx]
      field_simp [hpne, Real.pi_ne_zero]
      ring
    linarith
  · have hquad := Real.one_sub_sq_div_two_le_cos (x := x)
    have hconst : x ^ 2 / 2 = 2 * Real.pi ^ 2 / (p : ℝ) ^ 2 := by
      rw [hx]
      field_simp [hpne]
    linarith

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

/-! ## Exact leakage robustness -/

/-- Pointwise trigonometric envelope: shifting the phase by `θ` changes the cosine by at
most `2 * |sin (θ / 2)|`.  This is the exact worst case of a single leakage tone. -/
lemma abs_cos_add_sub_cos_le (θ φ : ℝ) :
    |Real.cos (θ + φ) - Real.cos φ| ≤ 2 * |Real.sin (θ / 2)| := by
  rw [Real.cos_sub_cos]
  have hφ : (θ + φ + φ) / 2 = θ / 2 + φ := by ring
  have hθ : (θ + φ - φ) / 2 = θ / 2 := by ring
  rw [hφ, hθ]
  calc
    |(-2 : ℝ) * Real.sin (θ / 2 + φ) * Real.sin (θ / 2)|
        = 2 * |Real.sin (θ / 2 + φ)| * |Real.sin (θ / 2)| := by
          rw [abs_mul, abs_mul]
          norm_num [mul_assoc]
    _ ≤ 2 * 1 * |Real.sin (θ / 2)| := by
      gcongr
      exact Real.abs_sin_le_one _
    _ = 2 * |Real.sin (θ / 2)| := by ring

/-- The envelope of `abs_cos_add_sub_cos_le` is attained by a suitable phase. -/
lemma exists_cos_add_sub_cos_eq_two_abs_sin (θ : ℝ) :
    ∃ φ, Real.cos (θ + φ) - Real.cos φ = 2 * |Real.sin (θ / 2)| := by
  by_cases h : 0 ≤ Real.sin (θ / 2)
  · refine ⟨-θ / 2 - Real.pi / 2, ?_⟩
    rw [Real.cos_sub_cos]
    have harg : (θ + (-θ / 2 - Real.pi / 2) + (-θ / 2 - Real.pi / 2)) / 2 =
        -Real.pi / 2 := by ring
    have hdiff : (θ + (-θ / 2 - Real.pi / 2) - (-θ / 2 - Real.pi / 2)) / 2 =
        θ / 2 := by ring
    rw [harg, hdiff]
    have hpi : -Real.pi / 2 = -(Real.pi / 2) := by ring
    rw [hpi, Real.sin_neg, Real.sin_pi_div_two, abs_of_nonneg h]
    ring
  · refine ⟨-θ / 2 + Real.pi / 2, ?_⟩
    rw [Real.cos_sub_cos]
    have harg : (θ + (-θ / 2 + Real.pi / 2) + (-θ / 2 + Real.pi / 2)) / 2 =
        Real.pi / 2 := by ring
    have hdiff : (θ + (-θ / 2 + Real.pi / 2) - (-θ / 2 + Real.pi / 2)) / 2 =
        θ / 2 := by ring
    rw [harg, hdiff, Real.sin_pi_div_two, abs_of_neg (by linarith)]
    ring

/-- Additive sinusoidal leakage at the leakage frequencies `M`, with amplitudes `α` and
arbitrary phases `φ`.  It is a function of the candidate offset `a + b - c` only. -/
noncomputable def leakageLogit (p : ℕ) (M : Finset ℕ) (α : ℝ) (φ : ℕ → ℝ)
    (a b c : ZMod p) : ℝ :=
  α * ∑ k ∈ M,
    Real.cos (freqAngle p k * ((a + b - c).val : ℝ) + φ k)

/-- At the true sum the leakage is the sum of the bare phase cosines. -/
lemma leakageLogit_at_sum (p : ℕ) (M : Finset ℕ) (α : ℝ) (φ : ℕ → ℝ)
    (a b : ZMod p) :
    leakageLogit p M α φ a b (a + b) = α * ∑ k ∈ M, Real.cos (φ k) := by
  unfold leakageLogit
  simp

/-- The leakage contribution to the score gap, before taking absolute values. -/
lemma leakageLogit_gap_eq (p : ℕ) (M : Finset ℕ) (α : ℝ) (φ : ℕ → ℝ)
    (a b c : ZMod p) :
    leakageLogit p M α φ a b (a + b) - leakageLogit p M α φ a b c =
      α * ∑ k ∈ M,
        (Real.cos (φ k) -
          Real.cos (freqAngle p k * ((a + b - c).val : ℝ) + φ k)) := by
  rw [leakageLogit_at_sum]
  unfold leakageLogit
  rw [← mul_sub, ← Finset.sum_sub_distrib]

/-- Tier 2c's `phaseLeakageError` and Tier 3's `leakageLogit` are the same object:
    the integer offset `a.val + b.val - c.val` and the residue `(a + b - c).val`
    differ by a multiple of `p`, so the cosines agree by `cos_freqAngle_add_eq_of_modEq`.
    This is the link that lets the paper's Eq. 5 example and Tier 3's tightness theorem
    refer to a single leakage model. -/
lemma leakageLogit_eq_phaseLeakageError
    (p : ℕ) [Fact (0 < p)] (M : Finset ℕ)
    (α : ℝ) (φ : ℕ → ℝ) (a b c : ZMod p) :
    leakageLogit p M α φ a b c =
      ModAddFourierLean.Tier2.phaseLeakageError p M φ α a b c := by
  have : NeZero p := ⟨(Fact.out : 0 < p).ne'⟩

  have hcast :
      (((a.val : ℤ) + (b.val : ℤ) - (c.val : ℤ) : ℤ) :
        ZMod p) =
      (((a + b - c).val : ℤ) : ZMod p) := by
    simp

  have hD :
      ((a.val : ℤ) + (b.val : ℤ) - (c.val : ℤ)) ≡
        ((a + b - c).val : ℤ) [ZMOD p] :=
    (ZMod.intCast_eq_intCast_iff _ _ p).mp hcast

  unfold leakageLogit ModAddFourierLean.Tier2.phaseLeakageError
  apply congrArg (fun x : ℝ => α * x)
  refine Finset.sum_congr rfl ?_
  intro k _
  have hcos :=
    cos_freqAngle_add_eq_of_modEq p k hD.symm (φ k)
  simpa only [Int.cast_sub, Int.cast_add, Int.cast_natCast] using hcos

/-- The absolute leakage gap is bounded by the exact per-tone envelope. -/
lemma abs_leakageLogit_gap_le
    (p : ℕ) [Fact (0 < p)] (M : Finset ℕ) (α : ℝ) (φ : ℕ → ℝ)
    (a b c : ZMod p) :
    |leakageLogit p M α φ a b (a + b) - leakageLogit p M α φ a b c| ≤
      |α| * ∑ k ∈ M,
        2 * |Real.sin (freqAngle p k * ((a + b - c).val : ℝ) / 2)| := by
  rw [leakageLogit_gap_eq, abs_mul]
  gcongr
  calc
    |∑ k ∈ M,
        (Real.cos (φ k) -
          Real.cos (freqAngle p k * ((a + b - c).val : ℝ) + φ k))|
        ≤ ∑ k ∈ M,
            |Real.cos (φ k) -
              Real.cos (freqAngle p k * ((a + b - c).val : ℝ) + φ k)| :=
          Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ k ∈ M,
          2 * |Real.sin (freqAngle p k * ((a + b - c).val : ℝ) / 2)| := by
        refine Finset.sum_le_sum ?_
        intro k _
        have h := abs_cos_add_sub_cos_le
          (freqAngle p k * ((a + b - c).val : ℝ)) (φ k)
        rwa [abs_sub_comm]

/-- Exact leakage survival condition: the clean margin loss at every nonzero offset must
exceed the sum of the exact per-tone leakage envelopes.  This is the sharp version of the
robustness statement, replacing the triangle-inequality bound. -/
theorem hasStrictMargin_of_exactLeakageBound
    (p : ℕ) [Fact (0 < p)] (K M : Finset ℕ) (α : ℝ) (φ : ℕ → ℝ)
    (hbound : ∀ d ∈ Finset.Icc 1 (p - 1),
      |α| * ∑ k ∈ M, 2 * |Real.sin (freqAngle p k * (d : ℝ) / 2)|
        < marginLossForOffset p K d) :
    HasStrictMargin (PerturbedLogit (fourierLogit p K) (leakageLogit p M α φ)) := by
  have : NeZero p := ⟨(Fact.out : 0 < p).ne'⟩
  intro a b c hc
  have hd0 : (a + b - c).val ≠ 0 := by
    intro hr
    have hzero : a + b - c = 0 := (ZMod.val_eq_zero (a + b - c)).mp hr
    exact hc (sub_eq_zero.mp hzero).symm
  have hdp : (a + b - c).val < p := ZMod.val_lt _
  have hd1 : 1 ≤ (a + b - c).val := Nat.succ_le_of_lt (Nat.pos_of_ne_zero hd0)
  have hd2 : (a + b - c).val ≤ p - 1 := by omega
  have hmem : (a + b - c).val ∈ Finset.Icc 1 (p - 1) :=
    Finset.mem_Icc.mpr ⟨hd1, hd2⟩
  have hb := hbound _ hmem
  have hgap := fourierLogit_gap_eq_marginLoss p K a b c
  have hleak := abs_leakageLogit_gap_le p M α φ a b c
  have hΔ := abs_le.mp hleak
  unfold PerturbedLogit
  linarith

/-- The exact envelope is at most the old triangle-inequality drop
`worstCaseLeakageGapDrop`.  Thus the old threshold is a conservative corollary. -/
lemma exactLeakageBound_le_worstCase
    (p : ℕ) (M : Finset ℕ) (α : ℝ) (d : ℕ) :
    |α| * ∑ k ∈ M, 2 * |Real.sin (freqAngle p k * (d : ℝ) / 2)|
      ≤ worstCaseLeakageGapDrop M α := by
  unfold worstCaseLeakageGapDrop
  have h1 : ∑ k ∈ M, 2 * |Real.sin (freqAngle p k * (d : ℝ) / 2)|
      ≤ ∑ _k ∈ M, (2 : ℝ) := by
    refine Finset.sum_le_sum ?_
    intro k _
    have h := Real.abs_sin_le_one (freqAngle p k * (d : ℝ) / 2)
    nlinarith
  have h2 : (∑ _k ∈ M, (2 : ℝ)) = 2 * (M.card : ℝ) := by
    simp [Finset.sum_const, mul_comm]
  calc
    |α| * ∑ k ∈ M, 2 * |Real.sin (freqAngle p k * (d : ℝ) / 2)|
        ≤ |α| * (2 * (M.card : ℝ)) := by
          exact mul_le_mul_of_nonneg_left (h1.trans h2.le) (abs_nonneg α)
    _ = 2 * |α| * (M.card : ℝ) := by ring

/-- On the `p = 4` instance the old triangle bound is actually attained.  With
`K = {1}`, `exactMargin = 1`; with leakage set `M = {2}` the critical amplitude is `1/2`.
At exactly that amplitude and with the worst phase, the perturbed logit is no longer
strictly correct.  Hence `criticalLeakageAmplitude` cannot be increased in general. -/
theorem criticalLeakageAmplitude_tight :
    ∃ φ : ℕ → ℝ,
      criticalLeakageAmplitude (exactMargin 4 ({1} : Finset ℕ)) ({2} : Finset ℕ) = 1 / 2 ∧
      ¬ HasStrictMargin
        (PerturbedLogit (fourierLogit 4 ({1} : Finset ℕ))
          (leakageLogit 4 ({2} : Finset ℕ) (1 / 2) φ)) := by
  refine ⟨fun _ => Real.pi, ?_, ?_⟩
  · unfold criticalLeakageAmplitude
    rw [exactMargin_singleton_one 4 (by norm_num)]
    have hfreq : freqAngle 4 1 * (1 : ℝ) = Real.pi / 2 := by
      unfold freqAngle
      norm_num
      ring
    rw [hfreq, Real.cos_pi_div_two]
    norm_num
  · intro hstrict
    have : Fact (0 < 4) := ⟨by norm_num⟩
    have hc : (0 : ZMod 4) ≠ (1 : ZMod 4) + 0 := by decide
    have hlt := hstrict 1 0 0 hc
    have hbase : fourierLogit 4 ({1} : Finset ℕ) 1 0 (1 + 0) -
        fourierLogit 4 ({1} : Finset ℕ) 1 0 0 = 1 := by
      rw [fourierLogit_gap_eq_marginLoss]
      have hval : (1 + 0 - 0 : ZMod 4).val = 1 := by decide
      rw [hval]
      unfold marginLossForOffset
      rw [Finset.sum_singleton]
      have hfreq : freqAngle 4 1 * ((1 : ℕ) : ℝ) = Real.pi / 2 := by
        unfold freqAngle
        norm_num
        ring
      rw [hfreq, Real.cos_pi_div_two]
      norm_num
    have hleak : leakageLogit 4 ({2} : Finset ℕ) (1 / 2) (fun _ => Real.pi) 1 0 (1 + 0) -
        leakageLogit 4 ({2} : Finset ℕ) (1 / 2) (fun _ => Real.pi) 1 0 0 = -1 := by
      rw [leakageLogit_gap_eq]
      rw [Finset.sum_singleton]
      have hfreq : freqAngle 4 2 = Real.pi := by
        unfold freqAngle
        norm_num
        ring
      have hval : (1 + 0 - 0 : ZMod 4).val = 1 := by decide
      rw [hfreq, hval, Nat.cast_one]
      have harg : Real.pi * 1 + Real.pi = 2 * Real.pi := by ring
      rw [harg, Real.cos_two_pi, Real.cos_pi]
      norm_num
    simp only [PerturbedLogit] at hlt
    have hb' : fourierLogit 4 ({1} : Finset ℕ) 1 0 (1 + 0) =
        fourierLogit 4 ({1} : Finset ℕ) 1 0 0 + 1 := by linarith
    have hl' : leakageLogit 4 ({2} : Finset ℕ) (1 / 2) (fun _ => Real.pi) 1 0 (1 + 0) =
        leakageLogit 4 ({2} : Finset ℕ) (1 / 2) (fun _ => Real.pi) 1 0 0 - 1 := by
      linarith
    rw [hb', hl'] at hlt
    norm_num at hlt

/-! ## Exact leakage survival: a true iff over all phases -/

/-- The negative envelope is also attained by a suitable phase (shift the positive
    attaining phase by `π`). -/
lemma exists_cos_add_sub_cos_eq_neg_two_abs_sin (θ : ℝ) :
    ∃ φ, Real.cos (θ + φ) - Real.cos φ = -(2 * |Real.sin (θ / 2)|) := by
  obtain ⟨φ, hφ⟩ := exists_cos_add_sub_cos_eq_two_abs_sin θ
  refine ⟨φ + Real.pi, ?_⟩
  have harg : θ + (φ + Real.pi) = (θ + φ) + Real.pi := by ring
  rw [harg, Real.cos_add_pi, Real.cos_add_pi]
  linarith

/-- If at some nonzero offset `d` the exact leakage envelope meets or exceeds the clean
    margin loss, then there is a phase assignment `φ` under which strict margin fails.
    For `α ≥ 0` the attaining phase drives each tone downward; for `α < 0` we shift by `π`. -/
lemma exists_failure_of_le_envelope
    (p : ℕ) [Fact (0 < p)] (K M : Finset ℕ) (α : ℝ)
    {d : ℕ} (hd : d ∈ Finset.Icc 1 (p - 1))
    (hfail : marginLossForOffset p K d ≤
      |α| * ∑ k ∈ M, 2 * |Real.sin (freqAngle p k * (d : ℝ) / 2)|) :
    ∃ φ : ℕ → ℝ,
      ¬ HasStrictMargin (PerturbedLogit (fourierLogit p K) (leakageLogit p M α φ)) := by
  classical
  have hd1 : 1 ≤ d := (Finset.mem_Icc.mp hd).1
  have hd2 : d ≤ p - 1 := (Finset.mem_Icc.mp hd).2
  have hlt : d < p := by omega
  have hex : ∃ φ : ℕ → ℝ, ∀ k ∈ M,
      α * (Real.cos (φ k) - Real.cos (freqAngle p k * (d : ℝ) + φ k)) =
        -(|α| * (2 * |Real.sin (freqAngle p k * (d : ℝ) / 2)|)) := by
    by_cases hα : 0 ≤ α
    · -- α ≥ 0: use the positive-attaining phase, so cos(φ) - cos(ωd + φ) = -2|sin|
      choose ψ hψ using fun k =>
        exists_cos_add_sub_cos_eq_two_abs_sin (freqAngle p k * (d : ℝ))
      refine ⟨ψ, ?_⟩
      intro k _
      have hk := hψ k
      rw [abs_of_nonneg hα]
      nlinarith [hk]
    · -- α < 0: use the negative-attaining phase, so cos(φ) - cos(ωd + φ) = +2|sin|
      have hα_neg : α < 0 := by
        by_contra h
        have hα_pos : 0 ≤ α := by linarith
        contradiction
      choose ψ hψ using fun k =>
        exists_cos_add_sub_cos_eq_neg_two_abs_sin (freqAngle p k * (d : ℝ))
      refine ⟨ψ, ?_⟩
      intro k _
      have hk := hψ k
      rw [abs_of_neg hα_neg]
      nlinarith [hk]
  obtain ⟨φ, hφ⟩ := hex
  refine ⟨φ, ?_⟩
  intro hstrict
  have hc : (0 : ZMod p) ≠ (d : ZMod p) + 0 := by
    intro h
    have hzero : (d : ZMod p) = 0 := by simpa using h.symm
    have hdvd : p ∣ d := (ZMod.natCast_eq_zero_iff d p).mp hzero
    have hle : p ≤ d := Nat.le_of_dvd hd1 hdvd
    omega
  have hlt2 := hstrict (d : ZMod p) 0 0 hc
  have hbase : fourierLogit p K (d : ZMod p) 0 ((d : ZMod p) + 0) -
      fourierLogit p K (d : ZMod p) 0 0 = marginLossForOffset p K d := by
    rw [fourierLogit_gap_eq_marginLoss]
    congr 1
    simp [ZMod.val_natCast_of_lt hlt]
  have hleak : leakageLogit p M α φ (d : ZMod p) 0 ((d : ZMod p) + 0) -
      leakageLogit p M α φ (d : ZMod p) 0 0 =
      -(|α| * ∑ k ∈ M, 2 * |Real.sin (freqAngle p k * (d : ℝ) / 2)|) := by
    rw [leakageLogit_gap_eq, Finset.mul_sum]
    trans ∑ k ∈ M, -(|α| * (2 * |Real.sin (freqAngle p k * (d : ℝ) / 2)|))
    · refine Finset.sum_congr rfl ?_
      intro k hk
      have hk' := hφ k hk
      have hval : ((d : ZMod p) + 0 - 0).val = d := by
        simp [ZMod.val_natCast_of_lt hlt]
      rw [hval]
      exact hk'
    · rw [Finset.sum_neg_distrib]
      congr 1
      rw [Finset.mul_sum]
  simp only [PerturbedLogit] at hlt2
  linarith

/-- The exact survival condition is a genuine iff over all phase assignments:
    strict margin holds under every leakage phase iff at every nonzero offset the clean
    margin loss strictly exceeds the exact per-tone leakage envelope. -/
theorem leakage_survival_iff
    (p : ℕ) [Fact (0 < p)] (K M : Finset ℕ) (α : ℝ) :
    (∀ φ : ℕ → ℝ,
      HasStrictMargin (PerturbedLogit (fourierLogit p K) (leakageLogit p M α φ))) ↔
      (∀ d ∈ Finset.Icc 1 (p - 1),
        |α| * ∑ k ∈ M, 2 * |Real.sin (freqAngle p k * (d : ℝ) / 2)|
          < marginLossForOffset p K d) := by
  constructor
  · -- Forward: if every phase preserves strict margin, the envelope condition holds.
    intro hall d hd
    by_contra hnot
    obtain ⟨φ, hbad⟩ :=
      exists_failure_of_le_envelope p K M α hd (le_of_not_gt hnot)
    exact hbad (hall φ)
  · -- Backward: the envelope condition implies strict margin for every phase.
    intro h φ
    exact hasStrictMargin_of_exactLeakageBound p K M α φ h

/-- The exact all-phases criterion for Tier 2c's original leakage model. -/
theorem phaseLeakedLogit_survival_iff
    (p : ℕ) [Fact (0 < p)] (K M : Finset ℕ) (α : ℝ) :
    (∀ φ : ℕ → ℝ,
      HasStrictMargin
        (ModAddFourierLean.Tier2.phaseLeakedLogit p K M φ α)) ↔
      (∀ d ∈ Finset.Icc 1 (p - 1),
        |α| * ∑ k ∈ M,
          2 * |Real.sin (freqAngle p k * (d : ℝ) / 2)|
          < marginLossForOffset p K d) := by
  have hmodel (φ : ℕ → ℝ) :
      ModAddFourierLean.Tier2.phaseLeakedLogit p K M φ α =
        PerturbedLogit (fourierLogit p K)
          (leakageLogit p M α φ) := by
    funext a b c
    exact congrArg
      (fun x : ℝ => fourierLogit p K a b c + x)
      (leakageLogit_eq_phaseLeakageError p M α φ a b c).symm
  constructor
  · intro hall
    apply (leakage_survival_iff p K M α).mp
    intro φ
    rw [← hmodel φ]
    exact hall φ
  · intro h φ
    rw [hmodel φ]
    exact hasStrictMargin_of_exactLeakageBound p K M α φ h

end

end ModAddFourierLean.Tier3
