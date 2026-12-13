# Recovering relation ideals at known height without a separation bound

[Paper and repository](https://github.com/david44hello/paper_kontsevich-zagier-problem-1-decidable) · [Proof guide](WHAT_TO_READ.md) · [Statement](RegistryChallenge.lean)

The sole comparison is `KZDecRegistry.bounded_relation_recovery`, a supplement
to §§7.2–7.3. Given arithmetic bounds on individual reduced rows, the exact
height of the relation ideal and rational samples in shrinking coordinate
enclosures, Lean proves a uniform bound on the candidate count, soundness
of a height test, eventual success and unique reduced basis recovery.
It also proves arbitrarily long delay at fixed bounds using distinct kernels
with identical finite sample prefixes. The filters are specified noncomputably.
The construction of the inputs from period integrals is outside this comparison.

## How to verify

Install Lean via elan, Git and Python 3, with Bash, ripgrep and GNU coreutils. Use a Linux environment with bubblewrap and user namespaces for Comparator. The toolchain and Mathlib manifest are pinned. In this directory on a fresh checkout, run

```bash
bash scripts/check.sh
```

This checks the two statement-side hashes, scans the proofs, builds the library and both registry modules, then checks the named axiom reports. The last line on success is

```text
Verified 24 named axiom reports, including the single compared declaration.
```

The single warning for the intentional proof hole in `RegistryChallenge.lean` is expected. The solution and library have no open proofs. For direct comparison and full replay, use the following commands after the build. Replay also requires GNU time.

```bash
lake comparator
lake comparator --paranoid
bash scripts/kernel_replay.sh
```

Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0. See [LICENSE](../LICENSE).
