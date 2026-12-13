# `KZDec` Lean 4 Verification Package

Lean 4 (`v4.35.0`, `module` mode) formalization of 22 supporting theorems and relative
deductions (`KZDec.c01_*`–`KZDec.c22_*`) for *Kontsevich and Zagier's (2001) Problem 1
Is Solved: All Algebraic Relations Among Periods Are Decidable*.

## Layout

- `Challenge.lean`: Locked signatures (22 open Comparator stubs) of all 22 target
  declarations (`c01`–`c22`).
- `Solution.lean` / `KZDec/Paper/Statements.lean`: Complete proofs matching `Challenge.lean`
  definitionally with zero placeholders and zero custom postulates.
- `KZDec/Defs/Basic.lean`: Shared mathematical definitions and transparent interface
  structures.
- `KZDec/Proofs/C01_*`–`C22_*`: Modular proof files, one per locked declaration.
- `PrintAxioms.lean`: Module-mode axiom audit for all 22 solution declarations.
- `comparator.json`: Offline `lake comparator` specification (`Challenge` vs `Solution`,
  permitted axioms `["propext", "Classical.choice", "Quot.sound"]`).
- `CLAIM_MAP.tsv`: Per-declaration mapping to paper sections, cited prior results, and
  explicitly scoped unformalized geometric/analytic/algorithmic steps.
- `FROZEN_STATEMENTS_SHA256SUMS`: SHA-256 lock checked automatically by `scripts/check.sh`.
- `scripts/check.sh`: Verification script (hash lock, banned-word scan, `lake build`, and
  automated axiom-report verification; reuses existing `.lake/build` artifacts unless run
  on a fresh checkout).

## Scope Notes

- `c10`, `c11`, and `c21` combine unconditional algebraic/logical cores with deductions on
  supplied interface inputs (`LogChartModeratenessData`, `TorsorDimensionData`,
  `FirstOrderPeriodData`).
- `c14` formalizes finite-stratum exponent maximization with integer size bounds
  (`B0`, `Bjoint : ℕ`) across an abstract input and polynomial domain; constructing the
  stratification and extracting per-stratum exponents via proof search (`[OAI-ZP, Lemma 7.1]`)
  remains outside Lean.
- `c18` works over any field `K` equipped with `[Algebra K ℂ]` and a finite candidate
  `Finset`, assuming a generating subset `trueBasis ⊆ superset`, transcendence separation,
  and certified approximations; it proves `12 ≤ Bsep`, exact vanishing-subset recovery,
  and ideal generation `Ideal.span S = ker(aeval p)`. Buchberger interreduction from `S`
  to the unique reduced Gröbner basis over its minimal field remains outside Lean.
- `c21` formalizes a relative Boolean truth reduction for quantifier-free formulas given
  supplied exact zero and nonzero-positivity oracles; Turing computability of
  Tarski–Collins quantifier elimination and numerical oracles remains outside Lean.
- `c22` exhibits concrete witnesses for every interface structure in `KZDec/Defs/Basic.lean`,
  including a nontrivial `GroebnerAlgorithmData ℚ 1` instance retaining a nonzero vanishing
  polynomial (`X 0 - 1`) and rejecting a non-vanishing polynomial (`X 0`) at `p 0 = 1`.

## Build and Audit

```bash
./scripts/check.sh
```
