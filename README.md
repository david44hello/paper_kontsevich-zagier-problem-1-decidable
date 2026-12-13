# Formal Verification of Supporting Results for Decidability of Kontsevich–Zagier Periods

Lean 4 (`v4.35.0`, `module` mode) formalization of supporting measure-theoretic,
algebraic, linear-algebraic, group-theoretic, combinatorial, logical, and real-analytic
theorems and relative reductions for *Kontsevich and Zagier's (2001) Problem 1 Is Solved:
All Algebraic Relations Among Periods Are Decidable*.

## Scope

This is a **partial-scope formalization** (`22` locked declarations `c01`–`c22` in
`lean/Challenge.lean`, proved in `lean/KZDec/Paper/Statements.lean` and
`lean/KZDec/Proofs/C01_*`–`C22_*`):

- **Zero custom postulates:** Every solution declaration in `Solution`
  (`KZDec/Paper/Statements.lean`) depends strictly on Lean's three standard axioms
  (`propext`, `Classical.choice`, `Quot.sound`), with zero placeholders in solution
  modules and zero solution compiler warnings (`Challenge.lean` intentionally contains
  the 22 open Comparator stubs).
- **Unconditional pure-Mathlib core (`17` declarations):** Hypograph Tonelli reduction
  (`c01`), exact orthant monomial integrability criterion (`c02`), exact real
  sum-of-squares polar removal (`c03`), circle-collapse Jacobian rank, boundary
  dimension `≤ n + c - 2` (hence codimension `≥ 2`, given the stratum bounds), and
  cleared alternating-form extension (`c04`), circle-fiber integral and signed Tate
  normalization (`c05`), ordered Čech stage shift, commuting idempotent projector, and
  affine-space bundle fiber (`c06`), subquotient closure calculus (`c07`), order bound
  for `GL_N(ℤ/4ℤ)` (`≤ 4^{N^2}`) and polarized orthogonal complement isomorphism (`c08`),
  joint generator level and Hodge-index interval (`c09`), König's lemma for binary trees
  and exact polynomial ideal contraction into a supplied ideal (`c12`), monomial-count
  and scalar pullback-expression inequalities (`c13`), injective disjoint-support
  complex-to-real expansion and scalar `2 C_real` exponent inequality (`c15`), scalar
  Northcott–Landau inequalities (`c16`), rational moat screening and ideal assembly
  (`c17`), certified rational-difference strict ordering and interval sign refinement
  (`c19`), prime ideal, algebraicity over algebraically closed fields, subtuple algebraic
  independence, and rational field membership (`c20`), plus simultaneous non-vacuity
  witnesses (`c22`).
- **Scoped interfaces and relative reductions (`5` declarations, on supplied inputs):**
  Commuting nilpotent matrix sum plus quantitative boundary-logarithm and truncated
  exponential bounds on supplied `LogChartModeratenessData` (`c10`), coordinate pinning,
  point-level torsor coset, local-dimension equality on supplied `TorsorDimensionData`,
  and surjective coset image (`c11`), finite-stratum format-uniform exponent maximization
  with integer size bounds on supplied `FormatUniformData` (`c14`), filtered ideal
  recovery over any field `K` with `[Algebra K ℂ]` assuming a generating subset,
  separation, and approximation (`c18`), and relative Boolean truth reduction for
  quantifier-free real formulas on supplied `FirstOrderPeriodData` (`c21`).
- **Outside Lean:** Full scheme-theoretic embedded resolution (`[Hir64]`), semialgebraic
  triangulation and integration pairing (`[Hub22]`), Hardt triviality (`[Cos26]`), mixed
  Hodge complex realizations (`[Del74]`, `[HMS17]`, `[HL85]`), path-geometric finite-precision
  comparison and nonstandard proof search (`[OAI-ZP]`), identifying `I(T_x)` with the
  period kernel, Weil-height and field-degree propagation, effective Buchberger
  interreduction to a unique reduced basis (`[Buc65]`), Northcott polynomial enumeration
  (`[Nor49]`), effective Nash-simplex numerical integration, and Turing-machine encodings
  of Tarski–Collins quantifier elimination (`[Tar51]`, `[Col75]`, `[BPR06]`) remain
  outside this Lean formalization. See `lean/CLAIM_MAP.tsv` and `lean/WHAT_TO_READ.md`
  for the exact per-declaration breakdown.

## Quick Verification

```bash
cd lean
./scripts/check.sh
```

Note: `./scripts/check.sh` reuses existing `.lake/build` artifacts unless run on a fresh
checkout.

## License

Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see `LICENSE`.
