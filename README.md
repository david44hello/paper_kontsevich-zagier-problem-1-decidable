# Kontsevich and Zagier's (2001) Problem 1 Solved: All Algebraic Relations Among Periods Are Decidable

**Author:** Dave Goel (ORCID: [0009-0008-7568-1943](https://orcid.org/0009-0008-7568-1943))  
**Version:** v3  
**Permanent record:** https://mathpreprints.org/CNKEK.EBICL  
**Preprint (Zenodo, v3):** https://doi.org/10.5281/zenodo.25582445  
**Preprint (Zenodo, all versions):** https://doi.org/10.5281/zenodo.25163027  
**Preprint (Hexagon):** https://hexagonmath.org/2612.01785  

## Contents

- **`paper/`**: Frozen manuscript (`v3`, 38 pages, PDF and standalone LaTeX source):
  *Kontsevich and Zagier's (2001) Problem 1 Solved: All Algebraic Relations Among Periods Are Decidable*.
- **`lean/`**: Pure-Mathlib Lean 4 (`v4.35.0`, `module` mode) formalization (`22` locked declarations `c01`–`c22` in `lean/Challenge.lean`, proved in `lean/KZDec/Paper/Statements.lean` and `lean/KZDec/Proofs/C01_*`–`C22_*`), independently checked with `lake comparator` using `nanoda 0.4.32`.
- **`lean_tauceti/`**: Portable `TauCeti` companion package (`KZDecDeep`, 5 modules, `4,177` Lean lines, `59` named companion declarations, pinned to `TauCetiProject/TauCeti` rev `040e460d13a512f97280ca701265d75f71114490`, strictly `[propext, Classical.choice, Quot.sound]`).

## Lean 4 Verification

Lean 4 source: https://github.com/david44hello/paper_kontsevich-zagier-problem-1-decidable/tree/v2.04/lean (checked with `lake comparator` using `nanoda` 0.4.32; registered on Palomar at https://palomar-registry.org/entry?id=PALOMAR-2026-12-18-000016&version=1 ). The one checked statement (bounded relation-ideal recovery supplementing Sections 7.2–7.3 and an unbounded-delay witness over the rationals in two variables) is proved from degree and Mahler-measure bounds on individual reduced rows, the exact relation-ideal height, and rational coordinate samples with certified error at most one over n plus one, passed as theorem inputs (not formalized in Lean, and not custom Lean axioms). Theorems 1.1–1.5, the decision algorithms from raw Kontsevich–Zagier integrals, embedded resolution, Hodge-theoretic period realizations, and the remaining numbered propositions and lemmas of Sections 2–9 are not formalized as stated.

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

<!-- TIMESTAMP_PROOFS_START -->
## Cryptographic Timestamp Proofs

Independent RFC 3161 and OpenTimestamps (Bitcoin blockchain) cryptographic timestamp proofs for each public release:

- **`v2`** — [`timestamps/v2/TIMESTAMP_PROOF.md`](timestamps/v2/TIMESTAMP_PROOF.md) | signed manifest [`timestamps/v2/SHA256SUMS.txt`](timestamps/v2/SHA256SUMS.txt) (3 files: PDF, TeX source, source archive) | RFC 3161 (DigiCert): `2026-12-23 05:27:11 UTC` (verified) | Bitcoin (OpenTimestamps): **Confirmed in Bitcoin block #981282** (`2026-12-23 07:00:14 UTC`)
- **`v3`** — [`timestamps/v3/TIMESTAMP_PROOF.md`](timestamps/v3/TIMESTAMP_PROOF.md) | signed manifest [`timestamps/v3/SHA256SUMS.txt`](timestamps/v3/SHA256SUMS.txt) (3 files: PDF, TeX source, source archive) | RFC 3161 (DigiCert): `2026-12-23 22:16:14 UTC` (verified) | Bitcoin (OpenTimestamps): **Confirmed in Bitcoin block #981359** (`2026-12-23 23:27:11 UTC`)

Each proof certifies its own signed `timestamps/<version>/SHA256SUMS.txt` manifest (distinct from any repository root `SHA256SUMS` file), listing the exact files covered by that release timestamp.

*Verify independently:* drag any `.ots` file together with its certified file onto [opentimestamps.org](https://opentimestamps.org), or verify any `.tsr` file with `openssl ts -verify`.
<!-- TIMESTAMP_PROOFS_END -->
