# What to Read

A concise guide to auditing the `KZDec` Lean 4 (`v4.35.0`, `module` mode) formalization
against the paper *Kontsevich and Zagier's (2001) Problem 1 Is Solved: All Algebraic
Relations Among Periods Are Decidable*.

## Recommended Reading Order

1. **`KZDec/Defs/Basic.lean`** — All shared mathematical definitions (`periodTheta`,
   `posHypograph`, `negHypograph`, `orthantBox`, `orthantMonomial`, `sosNormSq`,
   `sosPolarRemovalPoly`, `circleCollapseJacRow`, `suspensionProjector`, `IsSubquotient`,
   `bilinOrth`, `IsPrefixClosed`, `HasInfiniteBranch`, `elimIdeal`, `complexToRealMap`,
   `QuantFreeFormula`, `evalFormula`, `decideFormula`) and the 7 explicit interface
   structures (`OrderedCechStageData`, `JointPGGeneratorSpec`, `LogChartModeratenessData`,
   `TorsorDimensionData`, `FormatUniformData`, `GroebnerAlgorithmData`, `FirstOrderPeriodData`).
2. **`Challenge.lean`** — Exact locked signatures (22 open Comparator stubs) of `c01`–`c22`.
3. **`CLAIM_MAP.tsv`** — Row-by-row correspondence with paper sections, cited prior work
   (`[OAI-ZP]`, `[Hir64]`, `[Del74]`, `[HMS17]`, `[HL85]`, `[Hub22]`, `[Cos26]`, `[Tar51]`,
   `[Col75]`, `[BPR06]`, `[Buc65]`, `[Nor49]`, `[KW88]`), and paper-specific steps left
   outside Lean.
4. **`KZDec/Paper/Statements.lean`** — Links all 22 locked signatures to `KZDec/Proofs/C01_*`
   through `C22_*` (zero placeholders, zero custom postulates).
5. **`scripts/check.sh` and `PrintAxioms.lean`** — Hash-lock verification, banned-word scan,
   build, and axiom audit for all 22 solution declarations (`scripts/check.sh` reuses
   existing `.lake/build` artifacts unless run on a fresh checkout).

## Declaration Summary (`c01`–`c22`)

| ID | Paper Section | Core Proved Content | Scope Boundary |
|---|---|---|---|
| `c01` | §2.1, Prop. 8.1(2)–(3) | Unconditional Lebesgue hypograph Tonelli volume and integral identity | Real QE for quantifier-free `G±` outside Lean |
| `c02` | §2.1, Eq. (2.1) | Unconditional positive orthant box integrability `↔ ∀ j, 0 ≤ a j` | Global SNC resolution to local orthants outside Lean |
| `c03` | §2.1 | Unconditional homogeneity (`2M`), real zero-locus equivalence, and `ℝ`-algebra inclusion of SoS `F` | Global scheme smoothness of `X = Z ∩ D_+(F)` outside Lean |
| `c04` | §2.2, Eq. (2.2) | Unconditional Jacobian row linear independence, boundary dimension `≤ n+c-2` (hence codimension `≥ 2`, given stratum bounds), and cleared alternating-form identity `ω ![ds, du] = u * ω ![dv, du]` | Global geometric integrality and triangulation of `C` outside Lean |
| `c05` | §2.2, Eq. (2.3), Thm. 1.1 | Unconditional circle-fiber `intervalIntegral` (`θ`, `θ^c`) and signed Tate normalization | Global SNC suspension and `[Hub22, Thm. 7.5]` pairing outside Lean |
| `c06` | §3 | Unconditional Čech stage-shift arithmetic, commuting idempotent projector `e`, and affine-space bundle fiber `∑ b_j g_j = 1` | Mixed Hodge complex realizations and Betti stalk homotopies outside Lean |
| `c07` | §3, Prop. 3.1, Thm. 1.5(1) | Unconditional `IsSubquotient` transitivity, finite product closure, and idempotent/injective composition | Realization compatibility (`[Del74]`, `[HMS17]`, `[HL85]`) outside Lean |
| `c08` | §4.2 Lem. 4.2(4), §4.3 | Unconditional order bound for `GL_N(ℤ/4ℤ)` (`≤ 4^{N^2}`) and polarized orthogonal complement `K_p ∩ I_p^⊥ ≃ₗ K_p / I_p` | Simplicial Poincaré pairing and Hard Lefschetz outside Lean |
| `c09` | §4.3, Prop. 4.3 | Unconditional mod-4 subgroup order `≤ 4^{N_tot^2}` and Hodge-index interval `[-1, maxDim]` | Coherent de Rham resolution, Hardt cells, setting `ℛ` outside Lean |
| `c10` | §5.1, Lem. 5.1 | Unconditional commuting nilpotent sum `(∑ c_j N_j)^{s(r-1)+1} = 0`, plus boundary-logarithm and truncated exponential bounds on supplied `LogChartModeratenessData` | Nonstandard scale calculus and canonical log frame outside Lean |
| `c11` | §5.2, Thm. 5.2, Thm. 1.5 | Coordinate pinning, point-level torsor coset `c · M_x`, local-dimension equality `dim Z_c = dim MT` on supplied `TorsorDimensionData`, and surjective coset image | Scheme-theoretic generation, Nullstellensatz descent, Tannakian functoriality outside Lean |
| `c12` | §5.3, Prop. 5.3 | Unconditional König's lemma for binary trees and ideal contraction `rename Sum.inr P ∈ elimIdeal I_T ψ ↔ bind₁ ψ P ∈ I_T` for a supplied ideal `I_T` | Identifying `I(T_x)` with the period kernel, `ACF_0` compactness, and Buchberger height propagation outside Lean |
| `c13` | §5.4 | Unconditional `C(D + m, m) ≤ (D + 1)^m` and explicit scalar pullback-expression bound | Weil heights, local-to-global summation, and nonstandard `o(1)` transfer outside Lean |
| `c14` | Prop. 2.1, Thm. 5.4, Thm. 1.3 | Universal finite-stratum exponent maximization `C = sup stratumExp` with integer size bounds on supplied `FormatUniformData` | Stratification of `A_Φ`, Hardt Betti finiteness, `[OAI-ZP, Lem. 7.1]` proof search outside Lean |
| `c15` | §8.1, Prop. 8.1, Thm. 1.3 | Unconditional injective disjoint-support coefficient identity for `T_j ↦ U_j + i V_j` and scalar `2 C_real` exponent inequality | Weil-height and field-degree passage, plus complex reduced-basis elimination (`Thm. 1.3(2)`) outside Lean |
| `c16` | §7.2, Lem. 7.2 | Unconditional scalar Northcott–Landau coefficient and height inequalities `H_1 = 2 d_0 H_0 + 2 d_0` | Effective polynomial enumeration, root isolation, and compositum degree test outside Lean |
| `c17` | §7.3, Thm. 7.3 Steps 3–5 | Unconditional rational moat `0 < 3^{-B_sep^C} < exp(-B_sep^C)`, triangle-inequality zero test, and ideal assembly | Turing-machine encoding outside Lean |
| `c18` | Prop. 7.1, Thm. 7.3, Thm. 1.2 | Filtered ideal recovery over any field `K` acting on `ℂ`, assuming a generating subset, separation, and approximation (`12 ≤ B_sep`, `trueBasis ⊆ S`, `Ideal.span S = ker(aeval p)`) | Nash-simplex integration, Northcott search, Buchberger interreduction to unique reduced basis outside Lean |
| `c19` | §7.4, §8.2(2) | Unconditional certified rational-difference strict ordering, precision-threshold sufficiency, and interval sign certification | Effective approximation loop calling Prop. 7.1 outside Lean |
| `c20` | §8.2(3)–(5), Thm. 1.4(2)–(3) | Unconditional primality of `I`, algebraicity over `IsAlgClosed K`, subtuple algebraic independence, and rational field membership | Effective Gröbner conversion and `L[T_j]` GCD outside Lean |
| `c21` | §7.4, §8.3, Thm. 7.4, Thm. 1.4 | Unconditional quantifier-free `decideFormula` soundness and relative Boolean truth reduction on supplied `FirstOrderPeriodData` | Turing computability of Tarski–Collins QE and oracles outside Lean |
| `c22` | Non-vacuity | Simultaneous concrete witnesses for all 7 interfaces, including nontrivial `GroebnerAlgorithmData ℚ 1` (`P₀ = X 0 - 1`, `P₁ = X 0` at `p 0 = 1`) | Pure Lean non-vacuity certificate |
