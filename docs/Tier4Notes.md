# Tier 4 Notes

## Deduplication: the signed logit is Tier 2's weighted logit

`Tier4.signedWeightedLogit` is now a thin `abbrev` for
`Tier2.weightedLogit`, and `unequal_positive_weights_hasStrictMargin` is proved by
delegating directly to `Tier2.weightedLogit_hasStrictMargin`.  No separate
implementation or proof is maintained.  The three trigonometric helpers formerly
private to this file

* `cos_freqAngle_mul_eq_one`,
* `cos_freqAngle_mul_eq_one_of_dvd`,
* `cos_freqAngle_lt_one` (formerly `cos_freqAngle_lt_one_of_coprime`),

now live once in `ModAddFourierLean/Common.lean` and are used by Tier 1, Tier 2a,
Tier 3, and Tier 4.  The private copies in Tier 1, Tier 2a, Tier 3, and Tier 4 were
deleted.

The main proof still rewrites the true-sum logit to `∑ w k`, then compares
termwise: every term is `≤ w k` because `w k > 0` and `cos ≤ 1`, and at least one
term is strictly smaller at a coprime index.  `Finset.sum_lt_sum` finishes.


## Counterexample: mixed signs really break strict margin

`exists_mixed_sign_counterexample` is witnessed by

* `p = 4`, `K = {1, 3}` (both frequencies are coprime to `4`),
* `w 1 = 1`, `w 3 = -1`.

For *every* input and candidate the logit is `0`:

```
cos (freqAngle 4 3 * D) = cos (3π/2 · D) = cos (π/2 · D) = cos (freqAngle 4 1 * D)
```

because the two arguments differ by `D · 2π` (`D` is an integer offset), so the
two weighted terms `1 · cos` and `(-1) · cos` cancel exactly.  Hence the true sum
and any other candidate tie, and `HasStrictMargin` fails.  The general phenomenon:
frequencies `k` and `p - k` have the same cosine at every integer offset, so
putting opposite weights on such a pair annihilates the logit.  Coprimality of
`K` to `p` does **not** prevent this.

A second (equally valid) family is `p = 3`, `K = {1, 2}`, weights `(1, -1)`,
again identically zero because `cos (4πD/3) = cos (2πD/3)`.


## Negative weights are harmless only on constant terms

`MixedSignAdmissible p K w` is the *sufficient* condition

```
(∀ k ∈ K, p ∣ k ∨ (Nat.Coprime k p ∧ 0 < w k)) ∧
(∃ k ∈ K, Nat.Coprime k p ∧ 0 < w k)
```

i.e. every index that is not a multiple of `p` must be coprime to `p` and carry
a strictly positive weight, and at least one such index must exist.  Negative
weights are therefore allowed only on multiples of `p`.  This is sound because
`p ∣ k` makes `cos (freqAngle p k * D) = 1` for all integer offsets; such terms
contribute `w k` to *both* the true-sum logit and every competing candidate, so
they cancel in every gap regardless of the sign of `w k`.

The honest statement is therefore: **negative weights are harmless only on
constant terms**.  This predicate does *not* cover negative weights on the
informative (coprime) frequencies — that is exactly the interesting case, and it
is where `exists_mixed_sign_counterexample` lives.

Genuine mixed-sign admissible instance: `p = 4`, `K = {1, 4}`, weights
`(1, -1)`.  The negative weight sits on `4`, a multiple of `p`; the theorem
applies and yields `HasStrictMargin`.

## Exact characterization of signed weights

The per-offset gap is proved in `signedWeightedLogit_gap_eq_sum`:

```
signedWeightedLogit p K w a b (a+b) - signedWeightedLogit p K w a b c
  = ∑ k ∈ K, w k * (1 - cos (freqAngle p k * (a+b-c).val)).
```

This yields the exact finite/orbit-level characterization

```
signedWeightedLogit_hasStrictMargin_iff :
  HasStrictMargin (signedWeightedLogit p K w) ↔
    ∀ d ∈ Icc 1 (p-1),
      0 < ∑ k ∈ K, w k * (1 - cos (freqAngle p k * d)).
```

* Forward: take the attaining residue `d`, choose `a = d`, `b = c = 0`, and use
  the gap formula plus strictness at that wrong candidate.
* Backward: for any wrong `c`, the residue `d = (a+b-c).val` is nonzero and
  `< p`, so the hypothesis applies directly to the gap formula.

This is a genuine signed-weight characterization, not a sufficiency condition.
It also explains the counterexamples: `p = 4`, `K = {1,3}`, `w = (1,-1)` gives
`w 1 (1 - cos(π d/2)) + w 3 (1 - cos(3π d/2)) = 0` for every `d`, so the
per-offset sum can never be positive.

What remains open is not the truth of the characterization but a *structural*
simplification of it: grouping frequencies into orbits under `k ↦ p - k` (where
`cos` is equal at every integer offset) and finding checkable arithmetic
conditions on the orbit-aggregated weights.  The `MixedSignAdmissible` predicate
is the simple structural family currently available; the exact per-offset
dominance above is the correct fallback and is fully formalized.