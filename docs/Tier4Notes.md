# Tier 4 Notes

## Positive weights: `unequal_positive_weights_hasStrictMargin`

Three private helpers do the trigonometric work:

* `cos_freqAngle_mul_eq_one` — if `D ≡ 0 [ZMOD p]`, every frequency term has
  cosine `1` (the true sum `a + b` case).
* `cos_freqAngle_lt_one_of_coprime` — if `k` is coprime to `p` and the offset is
  a nonzero residue `r` with `0 < r < p`, then `cos (freqAngle p k * D) < 1`.
  Proof: `cos = 1` forces `cos_eq_one_iff`, hence `k * D ≡ 0 (mod p)`; since
  `k` is a unit modulo `p`, `D ≡ 0`, contradicting `r ≠ 0`.
* `cos_freqAngle_mul_eq_one_of_dvd` — if `p ∣ k`, the phase is an integer
  multiple of `2π`, so the cosine is identically `1` for every offset.

The main proof rewrites the true-sum logit to `∑ w k`, then compares termwise:
every term is `≤ w k` because `w k > 0` and `cos ≤ 1`, and at least one term is
strictly smaller at a coprime index.  `Finset.sum_lt_sum` finishes.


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


## The admissible predicate

`MixedSignAdmissible p K w` is defined as the *sufficient* condition

```
(∀ k ∈ K, p ∣ k ∨ (Nat.Coprime k p ∧ 0 < w k)) ∧
(∃ k ∈ K, Nat.Coprime k p ∧ 0 < w k)
```

i.e. every index that is not a multiple of `p` must be coprime to `p` and carry
a strictly positive weight, and at least one such index must exist.  Negative
weights are therefore allowed only on multiples of `p`.  This is sound because
`p ∣ k` makes `cos (freqAngle p k * D) = 1` for all integer offsets; such terms
add the same amount to *both* the true-sum logit and every competing candidate,
so they cannot reduce the margin.  The remaining coprime positive terms give the
strict inequality exactly as in the positive-weight theorem.

Genuine mixed-sign admissible instance: `p = 4`, `K = {1, 4}`, weights
`(1, -1)`.  The negative weight sits on `4`, a multiple of `p`; the theorem
applies and yields `HasStrictMargin` (checked in a scratch file).

This condition is sufficient but **not necessary**.  In particular no condition
that only bounds the magnitudes of the negative weights can be necessary: the
drop `1 - cos (2π k D / p)` can be arbitrarily small as `p` grows, so a negative
weight can be outweighed or not depending on the arithmetic of the specific
offset `D`.  A true characterization is essentially `HasStrictMargin` itself
(per-offset dominance of the positive part over the negative part); the predicate
above is the clean structural family that is provable from the cosine lemmas
without additional number theory.