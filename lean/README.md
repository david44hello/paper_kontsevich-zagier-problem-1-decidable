# Reduced Gröbner basis recovery from certified approximations

[Paper and repository](https://github.com/david44hello/paper_kontsevich-zagier-problem-1-decidable) · [Proof guide](WHAT_TO_READ.md) · [Formal statements](RegistryChallenge.lean)

The sole comparison is `KZDecRegistry.recover_period_relation_basis`, a conditional
version of the basis recovery step of Theorems 1.2 and 7.3. Given individual row
bounds, a covering monic pool, numerical separation and rational complex samples,
the proof derives existence and uniqueness of the reduced Gröbner basis returned
by two finite filters. The definition of the filters is noncomputable in Lean.

The paper establishes convergence and constructs the inputs from period integrals.
These steps are outside this comparison. The audit also includes the 22 named
companion statements and a [separate supporting deduction](KZDec/Proofs/PeriodTheory.lean)
on coded first-order truth.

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
