# Project Goals: Formalizing Modular Addition Fourier Circuits in Lean 4

## Overview
This repository formalizes the discrete Fourier / trigonometric circuit mechanism for modular addition $(a + b) \bmod p$ (motivated by Nanda et al., *Progress Measures for Grokking via Mechanistic Interpretability*, ICLR 2023) in **Lean 4** with `Mathlib`.

The project is organized into progressive tiers so that core algebraic/trigonometric lemmas stay reusable and fast to compile while modeling realism increases step by step.

---

## Core Principles
1. **Zero `sorry` on completed milestones:** Track work-in-progress placeholders clearly and maintain a `sorry`-free, standard-axiom-verified theorem set for each finished tier.
2. **Statement auditability:** Explicitly document every hypothesis, domain assumption, and edge case so formal statements match their intended mathematical/interpretability meaning.
3. **Clean module boundaries:** Keep shared definitions in `ModAddFourierLean/Common.lean` and avoid pulling heavy Tier 3 dependencies into Tier 1 or Tier 2 builds, ect.
4. **AI as assistant, Lean as verifier:** Use LLMs to propose tactics, locate `Mathlib` lemmas, and draft helper subgoals, while verifying every step with `lake build` and `#print axioms`.

---

## Tiered Goals

### Tier 1: Idealized Trigonometric / Fourier Margin Proof (`ModAddFourierLean/Tier1.lean`, `ModAddFourierLean/FeatureBridge.lean`)
- **Goal:** Formalize the idealized Fourier logit construction over `ZMod p` and `ℝ` using `Mathlib` trigonometric identities and finite sums, including the feature-combination bridge from sinusoidal features to the cosine-difference logit.
- **Deliverables:**
  - Define key frequencies $\omega_k$ and trigonometric basis terms over `ZMod p`.
  - Formalize the feature-combination identity chain from `a` and `b` cosine/sine features to `a + b` features and candidate `c` readout ($\cos(\omega(a+b-c))$).
  - Prove constructive interference identities showing that the logit score for $c \equiv a + b \pmod p$ strictly exceeds competing candidate classes $c' \not\equiv a + b \pmod p$ under stated frequency/weight conditions.
  - Verify zero `sorry`s and standard axioms only on main Tier 1 theorems.

### Tier 2: Nonlinearity / MLP Layer + Bounded Perturbation (`ModAddFourierLean/Tier2a.lean`, `ModAddFourierLean/Tier2b.lean`, `ModAddFourierLean/Tier2c.lean`)
- **Goal:** Bridge the idealized Fourier margin from Tier 1 to structured circuit perturbations and bounded approximation errors (weighting, sub-basis ablation, and phase-shifted leakage).
- **Deliverables:**
  - Reuse Tier 1 margin lemmas as subgoals inside perturbation and margin-preservation models.
  - Formalize bounded error terms $\epsilon$ and prove margin-preservation bounds and failure counterexamples across frequency weighting, ablation, and leakage.
  - Document any simplifying assumptions required to make the proof tractable in Lean 4.

### Tier 3: Exact Margin Characterization, Explicit Formula & Leakage Curves (`ModAddFourierLean/Tier3.lean`)
- **Goal:** Upgrade baseline margin reasoning from sufficient conditions and existential bounds to an exact `iff` characterization, a closed-form margin expression, and worst-case leakage curves over `ZMod p` and `Finset ℕ`.
- **Deliverables:**
  - Define the joint greatest common divisor over modulus `p` and active frequency set `K` (`jointGcd p K`), and prove the necessary-and-sufficient characterization `HasStrictMargin (fourierLogit p K) ↔ jointGcd p K = 1` (for `0 < p` and `K.Nonempty`) using Bézout's identity in one direction and a residue-offset witness `p / g` in the other.
  - Formalize the explicit worst-case margin formula $\gamma(p, K) = \min_{1 \le d \le p-1} \sum_{k \in K} \left(1 - \cos\!\left(\frac{2\pi k d}{p}\right)\right)$, along with the $K = \{1\}$ specialization, $1 - \cos(2\pi/p) \approx 2\pi^2/p^2$ asymptotic behavior, and critical leakage amplitude curves across `p` and `K`.
  - Maintain zero `sorry`s and standard Lean axioms across all new theorems.

### Tier 4: Frequency Selection Under Unequal & Mixed-Sign Weights (`ModAddFourierLean/Tier4_SignedWeights.lean`)
- **Goal:** Characterize strict margin and failure modes for active frequency sets `K` under heterogeneous real weights—both unequal positive weights and mixed-sign weights—over prime and composite moduli `p`.
- **Deliverables:**
  - Prove strict margin preservation for unequal positive weights on nonempty coprime `K`.
  - Formalize mixed-sign counterexample witnesses and admissibility/selection conditions over composite moduli `p`.
  - Maintain zero `sorry`s and standard Lean axioms on completed theorems.

---

## Engineering & Research Milestones
- [x] Initialize `mod-add-fourier-lean` and verify `lake exe cache get` and `lake build`.
- [x] Add `scripts/check_axioms.lean` and a CI/build check to audit `#print axioms` and `sorry` usage.
- [x] Complete Tier 1 proofs and record lessons learned on `ZMod` / `ℝ` coercions and `Mathlib` trig tactics.
- [x] Complete Tier 2 bounded-perturbation margin proofs.
- [x] Complete Tier 3 exact `iff` margin characterization, explicit $\gamma(p, K)$ formula/asymptotic, and worst-case leakage curves.
- [x] Complete Tier 4 unequal and mixed-sign weight frequency-selection results.
- [x] Synthesize findings, edge cases, and formalization insights into a concise technical write-up or workshop paper draft. 