# Kontsevich and Zagier's (2001) Problem 1 Solved: All Algebraic Relations Among Periods Are Decidable

Paper and companion Lean 4 (`v4.35.0`) formalizations by Dave Goel.

## Contents

- **`paper/`**: Frozen manuscript (`v1.18`, 36 pages, PDF and standalone LaTeX source):
  *Kontsevich and Zagier's (2001) Problem 1 Solved: All Algebraic Relations Among Periods Are Decidable*.
- **`lean/`**: Pure-Mathlib Lean 4 (`v4.35.0`, `module` mode) formalization (`22` locked declarations `c01`–`c22` in `lean/Challenge.lean`, proved in `lean/KZDec/Paper/Statements.lean` and `lean/KZDec/Proofs/C01_*`–`C22_*`), independently checked with `lake comparator` using `nanoda 0.4.32`.
- **`lean_tauceti/`**: Portable `TauCeti` companion package (`KZDecDeep`, 5 modules, `4,177` Lean lines, `59` named companion declarations, pinned to `TauCetiProject/TauCeti` rev `040e460d13a512f97280ca701265d75f71114490`, strictly `[propext, Classical.choice, Quot.sound]`).

## Scope of the Lean 4 Formalizations

### Pure-Mathlib core (`lean/`, `22` locked declarations)

- **Zero custom postulates:** Every solution declaration in `Solution` (`lean/KZDec/Paper/Statements.lean`) depends strictly on Lean's three standard axioms (`propext`, `Classical.choice`, `Quot.sound`), with zero placeholders in solution modules and zero solution compiler warnings (`Challenge.lean` intentionally contains the 22 open Comparator stubs).
- **Unconditional pure-Mathlib core (`17` declarations):** Hypograph Tonelli reduction (`c01`), exact orthant monomial integrability criterion (`c02`), exact real sum-of-squares polar removal (`c03`), circle-collapse Jacobian rank, boundary dimension `<= n + c - 2`, and cleared alternating-form extension (`c04`), circle-fiber integral and signed Tate normalization (`c05`), ordered Čech stage shift, commuting idempotent projector, and affine-space bundle fiber (`c06`), subquotient closure calculus (`c07`), order bound for `GL_N(ℤ/4ℤ)` (`<= 4^{N^2}`) and polarized orthogonal complement isomorphism (`c08`), joint generator level and Hodge-index interval (`c09`), König's lemma for binary trees and exact polynomial ideal contraction (`c12`), monomial-count and scalar pullback-expression inequalities (`c13`), injective disjoint-support complex-to-real expansion and scalar `2 C_real` exponent inequality (`c15`), scalar Northcott–Landau inequalities (`c16`), rational moat screening and ideal assembly (`c17`), certified rational-difference strict ordering and interval sign refinement (`c19`), prime ideal, algebraicity over algebraically closed fields, subtuple algebraic independence, and rational field membership (`c20`), plus simultaneous non-vacuity witnesses (`c22`).
- **Scoped interfaces and relative reductions (`5` declarations, on supplied inputs):** Nilpotent matrix sum and boundary-logarithm bounds (`c10`), coordinate pinning and torsor-orbit dimension (`c11`), finite-stratum format-uniform exponent maximization (`c14`), filtered ideal recovery (`c18`), and relative Boolean truth reduction for quantifier-free real formulas (`c21`). See `lean/CLAIM_MAP.tsv` and `lean/WHAT_TO_READ.md` for the exact per-declaration breakdown.

### Portable TauCeti companion (`lean_tauceti/`, `59` named companion declarations)

Five modules (`TauCetiFirstOrderQE`, `TauCetiNullstellensatzNorthcott`, `TauCetiMixedHodgeCech`, `TauCetiTannakaTorsor`, `TauCetiIntegerQE`) covering uniform parameter-free `ℤ`-coefficient Tarski–Seidenberg quantifier elimination over `ℝ` and real closed fields, Northcott finiteness, Hilbert's Nullstellensatz, mixed Hodge strictness, and Tannakian Hodge-tensor stabilizer and comparison-torsor cutting, all proved from Lean's three standard axioms alone (`0` errors, `0` warnings). See `lean_tauceti/README.md` for full build and verification instructions.

### Outside Lean

The headline end-to-end decision algorithms from raw integrals, global embedded resolution, Hodge-theoretic period realizations, and cited external results remain outside Lean or enter as explicit hypothesis interfaces.

## Quick Verification

```bash
cd lean
./scripts/check.sh
```

For the `TauCeti` companion:

```bash
cd lean_tauceti
lake build KZDecDeep
```

## License

- **Manuscript (`paper/`):** Copyright (C) Dave Goel 2026--now. All rights reserved.
- **Lean 4 code (`lean/` and `lean_tauceti/`):** Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see `LICENSE`.
