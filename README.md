# Recovering reduced Gröbner bases and deciding real period theory from separation bounds

Dave Goel · [Paper, v1.18](https://github.com/david44hello/paper_kontsevich-zagier-problem-1-decidable/tree/v1.18/paper) · [Zenodo](https://doi.org/10.5281/zenodo.25163027) · Lean 4.35.0 and Mathlib

Two conditional theorems address the obstruction that numerical approximations alone cannot certify an exact zero.

* **Full relation ideal (Theorems 1.2 and 7.3).** Given degree and finite coefficient bounds on individual reduced relations, a covering monic pool, a gap for its nonzero evaluations and sufficiently accurate rational samples, two finite filters recover the unique reduced Gröbner basis. The proof needs no supplied generators. The Lean definition specifies the filters noncomputably.
* **First-order truth (Theorems 1.4(4) and 7.4).** For real tuples of fixed arity, a computable separation budget, computable scaled samples and a computable quantifier elimination map correct at every real valuation give a single computable decision procedure on pairs of input and formula codes.

The paper treats the construction of the data from raw period integrals. The formal results begin after that construction. They leave convergence, the derivation of the geometric and arithmetic bounds and the full Hodge-theoretic theorem outside the comparison.

## Read or check the proofs

[RegistryChallenge.lean](lean/RegistryChallenge.lean) states both results using only Mathlib imports. [RegistrySolution.lean](lean/RegistrySolution.lean) proves them. The [proof guide](lean/WHAT_TO_READ.md) explains the alternative algorithms and the [verification instructions](lean/README.md) cover the checks.

The [companion library](lean/KZDec/) contains 17 unconditional supporting results and five deductions with explicit inputs in its [22 named statements](lean/KZDec/Paper/Statements.lean). Only the two new theorems are selected in [comparator.json](lean/comparator.json). The [separate TauCeti development](https://github.com/david44hello/paper_kontsevich-zagier-problem-1-decidable/tree/v1.18/lean_tauceti) and the manuscript remain on the paper tag. This code snapshot has no TauCeti dependency.

Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
