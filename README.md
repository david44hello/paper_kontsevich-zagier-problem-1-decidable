# Lean 4.35.0 Pure-Mathlib Formalization for *Kontsevich and Zagier's (2001) Problem 1 Solved* (`palomar/v2.01`)

Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.

This branch (`palomar/v2.01`) is a pure Apache-2.0, pure-Mathlib `v4.35.0` code release accompanying *Kontsevich and Zagier's (2001) Problem 1 Solved: All Algebraic Relations Among Periods Are Decidable* (Dave Goel, Concept DOI [`10.5281/zenodo.25163027`](https://doi.org/10.5281/zenodo.25163027), `v1.18` paper tag [`v1.18`](https://github.com/david44hello/paper_kontsevich-zagier-problem-1-decidable/tree/v1.18)). Manuscript files (`paper/`) and the separate `lean_tauceti/` companion on tag `v1.18` are omitted here so this snapshot builds standalone against upstream Mathlib `v4.35.0` alone under Apache-2.0.

## Compared Standalone Targets (`lean/RegistryChallenge.lean`)

`lean/RegistryChallenge.lean` imports only upstream Mathlib (`v4.35.0`, zero local imports) and specifies two unconditional algebraic theorems matched by `lake comparator` against zero-placeholder proofs in `lean/RegistrySolution.lean` and `lean/KZDec/`:

1. **`KZDecRegistry.complex_to_real_disjoint_support_expansion`** (§8.1) — for the `ℂ`-algebra substitution `T_j ↦ U_j + i V_j` (`complexToRealMap m : MvPolynomial (Fin m) ℂ →ₐ[ℂ] MvPolynomial (Fin m ⊕ Fin m) ℂ`), proves injectivity, evaluation compatibility at `a + i b`, the exact disjoint-support binomial coefficient formula on `(α, β)` exponents, exact total-degree preservation (`totalDegree`), and the complex coefficient-norm bound `‖(complexToRealMap m P).coeff (α ⊕ β)‖ ≤ 2^{totalDegree P} * ‖P.coeff (α + β)‖` (`2^{totalDegree P}` times the corresponding source coefficient norm; without formalizing algebraic-number Weil height or number-field degree transfer).
2. **`KZDecRegistry.relation_ideal_algebraicity_indep_and_field_mem`** (§8.2(3)–(5)) — for the evaluation kernel `I = RingHom.ker (MvPolynomial.aeval p)` of an arbitrary tuple `p : Fin m → L` over a field extension `L / K`, proves jointly that `I` is prime, that when `K` is algebraically closed (`IsAlgClosed K`, restricted to part (2)) `p j` is algebraic over `K` iff `X j - C α ∈ I` for some `α : K`, that any subtuple `(p i)_{i ∈ S}` is algebraically independent over `K` iff no nonzero `P ∈ MvPolynomial S K` maps into `I`, and that `p j ∈ K(p_S)` iff there exist `h₀, h₁ ∈ MvPolynomial S K` with `rename Subtype.val h₁ ∉ I` and `rename Subtype.val h₁ * X j - rename Subtype.val h₀ ∈ I` (taking the evaluation kernel directly rather than a computed Gröbner basis or decision algorithm).

These two unconditional pure-Mathlib algebraic engines are distinct from the paper's decidability resolution of Kontsevich–Zagier Problem 1, format-uniform transcendence measures, and Hodge-theoretic period equality (which rely on geometric, analytic, Hodge-theoretic, algorithmic, and cited external theorems). See `lean/README.md`, `lean/WHAT_TO_READ.md`, and `lean/formalization.yaml` for the full companion library inventory (`17` unconditional rows including the `c22` non-vacuity witness plus `5` interface/relative deductions) and exact trust boundary.

## Quick Verification

```bash
cd lean
bash scripts/check.sh
```
