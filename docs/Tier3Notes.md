# Tier 3 Notes


## Key finding: `jointGcd = 1` is *not* the same as all frequencies being coprime

The original skeleton of
`fourierLogit_hasStrictMargin_iff_jointGcd_eq_one` proposed bridging
`jointGcd p K = 1` to `∀ k ∈ K, Nat.Coprime k p` and then invoking
`fourierLogit_hasStrictMargin`.

That bridge is **false**.  Take `p = 6`, `K = {2, 3}`:

* `K.gcd id = gcd 2 3 = 1`, hence
  `jointGcd 6 {2, 3} = gcd 6 1 = 1`;
* but `Nat.Coprime 2 6` and `Nat.Coprime 3 6` are both false.

So the original route through Tier 1's `hcop : ∀ k ∈ K, Nat.Coprime k p`
hypothesis cannot work.  The theorem itself is still true: at `p = 6`, the
frequency `2` aliases only at candidates congruent to `3 (mod 6)`, while the
frequency `3` aliases only at candidates congruent to `2 (mod 6)`; no single
wrong candidate makes both phases a full multiple of `2π`.  A direct check of the
logits at `(a, b) = (0, 0)` gives `logit 0 = 2`, and the other candidates give
`-1.5, 0.5, 0, 0.5, -1.5`, so a strict margin indeed holds.

The correct proof uses two new helpers:

1. `exists_not_dvd_mul_of_jointGcd_eq_one`: if `p ∣ k*d` for every `k ∈ K`, then
   `p ∣ gcd(K)*d`; since `gcd(p, gcd(K)) = 1`, this forces `p ∣ d`, contradicting
   `0 < d < p`.  This is the Bézout/gcd step.
2. `cos_freqAngle_lt_one_of_not_dvd`: if `cos(freqAngle p k * D) = 1`, then
   `p ∣ k*D`; together with `D ≡ d (mod p)` and `¬ p ∣ k*d` this is a
   contradiction.

Thus strict margin follows without individual coprimality: at least one cosine is
strictly below `1`, every other cosine is at most `1`, so the wrong-candidate sum
is strictly below `|K|`, the value at the true sum.

## Issues found in the original skeleton (all fixed)

* The forward direction of the `iff` was
  `exact not_hasStrictMargin_of_jointGcd_ne_one p K hK ∘ mt`, which is ill-typed
  (`mt` is applied in the wrong position).  Replaced by an explicit
  `by_contra` argument.
* The nonempty proof of `exactMargin` used
  `Nat.sub_le_sub_left hp 1` to prove `1 ≤ p - 1`; this has the wrong direction
  (`Nat.sub_le_sub_left` produces `1 - p ≤ 1 - 2`).  Replaced with `by omega`.
* `exactMargin_singleton_one` needs a cosine-monotonicity argument: for
  `1 ≤ d ≤ p - 1`, reduce `d` to `e = min d (p - d)` using
  `cos (2π - x) = cos x`, so that `0 < 2πe/p ≤ π`, then use
  `Real.cos_le_cos_of_nonneg_of_le_pi`.

## Sanity checks and edge cases

* For `K = {1}`:
  * `p = 2`: margin is `1 - cos π = 2`;
  * `p = 3`: margin is `1 - cos(2π/3) = 3/2`;
  * `p = 4`: margin is `1 - cos(π/2) = 1`.
  All match `1 - cos(2π/p)`.
* For even `p`, the offset `d = p/2` gives `cos = -1`, which is a large *loss*,
  not the minimum loss.  The minimum is at `d = 1` (equivalently `d = p - 1`).
  This is why the proof reduces modulo `p` rather than assuming monotonicity of
  `marginLossForOffset` on all of `[1, p-1]`.
* `K.Nonempty` is genuinely needed: `jointGcd p ∅ = gcd p 0 = p`, and with no
  active frequencies both logits are `0`, so strict margin fails.
* The current theorem `one_sub_cos_two_pi_div_p_asymptotic_bound` only proves
  nonnegativity of `1 - cos(2π/p)`; it does **not** yet establish the advertised
  `2π²/p²` asymptotic.  A genuine two-sided Taylor bound remains a TODO.

## Leakage / critical-amplitude theorem

The later additions
`worstCaseLeakageGapDrop`, `criticalLeakageAmplitude`, and
`strictMargin_of_lt_criticalLeakageAmplitude` were also completed (the last one
was the most recent `sorry`).

Proof idea: for a wrong candidate `c` and the true sum `a + b`,
`HasMarginAtLeast base γ` gives
`base c + γ ≤ base (a+b)`.  The error bound gives
`err (a+b) ≥ -α|M|` and `err c ≤ α|M|`.  Therefore the perturbed gap is at least
`γ - 2α|M|`.  The hypothesis `α < γ/(2|M|)` gives `2α|M| < γ`, so the gap is
strictly positive; `linarith` closes the goal.  The bound `2α|M|` is the quantity
represented by `worstCaseLeakageGapDrop M α`.

Compile issues found in the new block (fixed):

* `criticalLeakageAmplitude` performs real division outside the earlier
  `noncomputable section`, so it had to be marked `noncomputable def`.
* there was an extra bare `end` before `end ModAddFourierLean.Tier3`, which Lean
  rejected because the remaining scope is the named namespace `Tier3`.
