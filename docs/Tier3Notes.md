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
* `0 ∈ K` is allowed.  Its `Finset.gcd` contribution is neutral (`gcd 0 a = a`),
  so `jointGcd` is unchanged, and the frequency term is `cos 0 = 1` for every
  offset; it therefore contributes the same constant to all candidate scores and
  cancels from every gap.
* `one_sub_cos_two_pi_div_p_asymptotic_bound` is now two-sided for `p ≥ 2`:
  ```
  8 / p^2  ≤  1 - cos(2π/p)  ≤  2 π^2 / p^2.
  ```
  The lower bound uses the chord bound
  `Real.cos_le_one_sub_mul_cos_sq` at `x = 2π/p` (with `|x| ≤ π`), giving
  `1 - cos x ≥ (2/π^2) x^2 = 8/p^2`.  The upper bound uses
  `Real.one_sub_sq_div_two_le_cos`, i.e. `1 - cos x ≤ x^2/2 = 2π^2/p^2`.
  Hence the singleton margin is `Θ(1/p^2)` with explicit constants; no
  asymptotic gap remains.

## The exact margin is achieved and sharp

`exactMargin p K` is no longer only a definition tied to `K = {1}`.  The
periodicity bridge is

```
fourierLogit_gap_eq_marginLoss :
  fourierLogit p K a b (a+b) - fourierLogit p K a b c
    = marginLossForOffset p K ((a+b-c).val).
```

This follows from `fourierLogit_eq_sum_cos_sub`, the true-sum identity
`cos(freqAngle p k * 0) = 1`, and the fact that the cosine at offset `a+b-c`
agrees with the cosine at its residue `(a+b-c).val` (both `Common` lemmas).

Two consequences are now proved:

* `fourierLogit_hasMarginAtLeast_exactMargin`:
  `HasMarginAtLeast (fourierLogit p K) (exactMargin p K)`.  For `p ≥ 2` the
  residue `d = (a+b-c).val` lies in `Icc 1 (p-1)` whenever `c ≠ a+b`, so the
  minimum defining `exactMargin` is at most the actual gap.  The `p = 1` case is
  vacuous because `ZMod 1` is a subsingleton.
* `not_hasMarginAtLeast_of_lt_exactMargin`: if `γ > exactMargin p K` then
  `¬ HasMarginAtLeast (fourierLogit p K) γ`.  Choose `d ∈ Icc 1 (p-1)`
  attaining the minimum, set `a = d`, `b = c = 0`; then `(a+b-c).val = d`, so
  the gap is exactly `exactMargin` and any uniform `γ` larger than it fails.

Together these say the closed form `exactMargin p K` is the *best possible*
uniform margin, not merely a lower bound.

## Leakage / critical-amplitude theorems

The older sufficient bound

```
worstCaseLeakageGapDrop M α = 2 |α| |M|,
criticalLeakageAmplitude γ M = γ / (2 |M|),
strictMargin_of_lt_criticalLeakageAmplitude :
  α < criticalLeakageAmplitude γ M → HasStrictMargin (PerturbedLogit base err)
```

is retained, but it is now explicitly the conservative triangle-inequality
corollary.  The sharp statement uses the exact single-tone envelope

```
lemma abs_cos_add_sub_cos_le (θ φ) :
  |cos (θ + φ) - cos φ| ≤ 2 |sin (θ/2)|,
lemma exists_cos_add_sub_cos_eq_two_abs_sin (θ) :
  ∃ φ, cos (θ + φ) - cos φ = 2 |sin (θ/2)|.
```

The leakage model is `leakageLogit p M α φ`: an additive sum
`α Σ_{k∈M} cos (freqAngle p k * offset + φ k)` depending only on the candidate
offset.  The exact survival theorem is

```
hasStrictMargin_of_exactLeakageBound :
  (∀ d ∈ Icc 1 (p-1),
     |α| * Σ_{k∈M} 2 |sin (freqAngle p k * d / 2)| < marginLossForOffset p K d)
  → HasStrictMargin (PerturbedLogit (fourierLogit p K) (leakageLogit p M α φ)).
```

The proof bounds the leakage gap by `abs_leakageLogit_gap_le`, which is the
absolute-value version of the envelope summed over `M`.  The bound
`exactLeakageBound_le_worstCase` shows this envelope is at most
`worstCaseLeakageGapDrop M α`, so the old threshold follows.

### Tightness of `criticalLeakageAmplitude`

`criticalLeakageAmplitude_tight` shows the old threshold is sharp on the
`p = 4` instance:

* `K = {1}`, so `exactMargin 4 {1} = 1`;
* `M = {2}`, so `criticalLeakageAmplitude 1 {2} = 1/2`;
* with `α = 1/2` and phase `φ = π`, the perturbed logit is **not** strictly
  correct (the true and wrong scores tie at offset `d = 1`).

This is exactly the case where the triangle bound `2|α||M|` is attained: for
`k = 2`, `freqAngle 4 2 = π`, so `2 |sin(π d / 2)| = 2` at `d = 1`, and the
cosine can be pushed to both extremes simultaneously.  In general the triangle
bound is not tight because distinct frequencies cannot all hit `±1` at the same
offset; the exact envelope above is the correct replacement for (5).

Compile issues found in the new block (fixed):

* `criticalLeakageAmplitude` performs real division outside the earlier
  `noncomputable section`, so it had to be marked `noncomputable def`.
* there was an extra bare `end` before `end ModAddFourierLean.Tier3`, which Lean
  rejected because the remaining scope is the named namespace `Tier3`.
* the first scratch attempt at `abs_cos_add_sub_cos_le` used `gcongr` without
  discharging `|sin| ≤ 1`, and `Real.sin_neg` did not match `sin (-π/2)`
  syntactically; both were fixed by an explicit `Real.abs_sin_le_one` and a
  `ring` rewrite of `-π/2`.
* in the tightness computation, `linarith` could not combine the base and
  leakage gap equalities directly.  Rewriting each gap separately
  (`fourierLogit ... (1+0) = fourierLogit ... 0 + 1` and similarly `-1` for the
  leakage) and then `norm_num` closed the contradiction.
