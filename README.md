# Recovering relation ideals at known height without a separation bound

Dave Goel · [Paper, v1.18](https://github.com/david44hello/paper_kontsevich-zagier-problem-1-decidable/tree/v1.18/paper) · [Zenodo](https://doi.org/10.5281/zenodo.25163027) · Lean 4.35.0 and Mathlib

**The search has a uniform size bound, but its stopping stage does not.**
This Lean theorem supplements the basis recovery argument of §§7.2–7.3.
It treats general complex tuples with a known relation-ideal height, degree
and Mahler-measure certificates for the coefficients of bounded-degree
reduced rows, and rational complex coordinate samples of error at most
1/(n+1) at stage n.

The proof constructs a finite candidate set before the tuple is chosen.
At each stage it screens candidates by point evaluation and tests the
height of the ideal they generate. Every successful stage gives the unique
reduced Gröbner basis of the full relation ideal. All sufficiently late
stages succeed. A pair of examples shows why the given bounds alone cannot
specify when to stop, even in two variables over the rationals.

[Statement](lean/RegistryChallenge.lean) · [Proof](lean/RegistrySolution.lean) · [Guide](lean/WHAT_TO_READ.md) · [Build instructions](lean/README.md)

The result is a mathematical criterion. The filters are noncomputable Lean
definitions. The paper gives the separate argument from raw period integrals
using a transcendence measure. The [supporting library](lean/KZDec/) includes
23 other audited statements outside the comparison.

Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0. See [LICENSE](LICENSE).
