# mod-add-fourier-lean

This project aims to formalize and investigate the Fourier modular-addition circuit (Nanda et al., 2023) in **Lean** using `Mathlib`.

## Structure
- `ModAddFourierLean/Common.lean` — Shared definitions (`freqAngle`, `fourierLogit`, margin and perturbation predicates).
- `ModAddFourierLean/Tier1.lean` — Cosine-difference reformulation, constructive interference at `a + b`, and strict/quantitative margin theorems under coprimality.
- `scripts/check_axioms.lean` — Axiom and `sorry` verification script.

## Verification
```bash
lake exe cache get
lake build
lake env lean scripts/check_axioms.lean