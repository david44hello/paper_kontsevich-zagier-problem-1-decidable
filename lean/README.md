# `KZDec` — Lean 4.35.0 Pure-Mathlib Formalization (`palomar/v2.01`)

Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.

Pure-Mathlib Lean `v4.35.0` (`module` mode) code release pairing:
- **Standalone Palomar challenge & solution (`RegistryChallenge.lean` / `RegistrySolution.lean`):** `RegistryChallenge.lean` imports only upstream Mathlib (`v4.35.0`, zero local imports) and specifies two unconditional algebraic theorems (`KZDecRegistry.complex_to_real_disjoint_support_expansion` and `KZDecRegistry.relation_ideal_algebraicity_indep_and_field_mem`) matched by `lake comparator` against `RegistrySolution.lean` (which privately imports `KZDec.Deep.ComplexToRealDegreeBound` and `KZDec.Proofs.C20_AlgebraicityFieldMem`) strictly on Lean's three standard axioms (`propext`, `Classical.choice`, `Quot.sound`).
- **Companion pure-Mathlib library (`KZDec/`):** `KZDec/Deep/ComplexToRealDegreeBound.lean` plus `22` proof modules in `KZDec/Proofs/` feeding `KZDec/Paper/Statements.lean` (`17` unconditional declarations including the `c22` non-vacuity witness plus `5` interface/relative deductions `c10`, `c11`, `c14`, `c18`, `c21`; zero custom Lean axioms, zero open proofs in library or solution modules; see `CLAIM_MAP.tsv`).

These verified algebraic, measure-theoretic, and combinatorial engines are distinct from the paper's decidability resolution of Kontsevich–Zagier Problem 1, format-uniform transcendence measures, and Hodge-theoretic period equality, which rely on geometric, analytic, Hodge-theoretic, algorithmic, and cited external theorems.

## How to Verify

Run from `lean/`:

```bash
bash scripts/check.sh
```

Expected success tail:
```text
Verified 24 named axiom reports, including all 2 compared declarations.
```

All proof library and solution modules (`KZDec.lean`, `KZDec/**`, `RegistrySolution.lean`, `PrintAxioms.lean`) build with `0` warnings and `0` open proofs; `RegistryChallenge.lean` intentionally holds `2` statement-side placeholders for `lake comparator` (checksum-pinned alongside `comparator.json` in `FROZEN_STATEMENTS_SHA256SUMS`).

Full independent multi-checker kernel replay and Comparator checks:

```bash
bash scripts/kernel_replay.sh
lake comparator
lake comparator --paranoid
```
