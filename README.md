# Recovering a period relation ideal from separated samples

Dave Goel · [Paper, v1.18](https://github.com/david44hello/paper_kontsevich-zagier-problem-1-decidable/tree/v1.18/paper) · [Zenodo](https://doi.org/10.5281/zenodo.25163027) · Lean 4.35.0 and Mathlib

**One conditional theorem is compared.** Given bounds on individual reduced relations,
a covering monic pool, a gap for its nonzero evaluations and accurate rational complex
samples, two finite filters recover the unique reduced Gröbner basis of the entire
relation ideal. No generating set is supplied.

This adapts the basis recovery step of Theorems 1.2 and 7.3. The paper treats
convergence and the construction of the bounds and samples from raw period integrals.
The Lean definition of the filters is noncomputable. Its proof establishes the
mathematical correctness of the two tests.

## Read or check the proof

[RegistryChallenge.lean](lean/RegistryChallenge.lean) states the result using only
Mathlib imports. [RegistrySolution.lean](lean/RegistrySolution.lean) proves it.
The [guide](lean/WHAT_TO_READ.md) explains the algorithm and its assumptions.
The [verification instructions](lean/README.md) cover the build and comparison.

The [library](lean/KZDec/) includes 22 [companion statements](lean/KZDec/Paper/Statements.lean)
and a separate [truth test on codes](lean/KZDec/Proofs/PeriodTheory.lean).
All 23 are supporting material outside the comparison. The [TauCeti development](https://github.com/david44hello/paper_kontsevich-zagier-problem-1-decidable/tree/v1.18/lean_tauceti)
and manuscript remain on the paper tag. This snapshot has no TauCeti dependency.

Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0. See [LICENSE](LICENSE).
