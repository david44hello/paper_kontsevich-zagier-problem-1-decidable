# What follows from a separation bound?

[RegistryChallenge.lean](RegistryChallenge.lean) is the specification. It imports six Mathlib modules and leaves two proofs open for Comparator. [RegistrySolution.lean](RegistrySolution.lean) proves the same statements, using polynomial division from Mathlib and the [rational threshold estimate](KZDec/Proofs/C17_RationalMoat.lean). The two arguments work independently.

## 1. From noisy samples to a canonical basis

[Theorems 1.2 and 7.3](https://github.com/david44hello/paper_kontsevich-zagier-problem-1-decidable/tree/v1.18/paper) concern all polynomial relations among a tuple of periods. Even a complete list of the relations in a search region can contain many redundant equations. Which equations belong to the unique reduced Gröbner basis of the full ideal?

`KZDecRegistry.recover_period_relation_basis` works for any field K acting on ℂ and any tuple p of m complex numbers. For the paper take the algebraic numbers with their fixed embedding. The ideal is the actual kernel of polynomial evaluation at p. Fix a monomial order. The order chooses each head, while componentwise comparison of exponent vectors tests divisibility.

**Inputs.** Fix integers B ≥ 2 and C ≥ 1. A finite alphabet in K must include the supported coefficients of every individual monic relation with minimal head under divisibility and with only standard monomials in the tail. A monomial is standard if no nonzero relation has a head dividing it. Each such row must have total degree at most C. These are bounds on individual polynomials. They give neither existence nor generation.

The finite pool contains all monic polynomials within those bounds, and may contain extra monic polynomials. Every nonzero evaluation in the pool must have modulus at least exp(−B^C). Each sample is a pair of rationals giving a complex approximation with error strictly below δ/4 for δ = 3^(−B^C).

**Two finite tests.**

1. Retain a candidate when the sum of the squares of the rational sample components is strictly below (δ/2)². The result consists exactly of the vanishing candidates.
2. Among these survivors, discard a polynomial if any surviving head properly divides its head or divides any of its tail monomials. The remaining set is the unique reduced Gröbner basis. Equal heads are allowed during this test.

**Why these tests suffice.** Every nonzero relation has a divisibility-minimal leading exponent below or equal to its own. Divide the monomial at that minimal exponent by all nonzero relations using Mathlib's `MonomialOrder.div_set`. Subtracting the remainder from the monomial gives a monic relation with that head and a standard tail. The bounds place this row among the survivors of step 1. Hence every forbidden divisor is detected by a finite test, even for a relation of arbitrarily high degree. Two such rows with the same head are equal because their difference would otherwise be a nonzero relation supported on standard monomials. A second division proves generation of the entire ideal. The converse identifies any reduced basis with these rows. This also gives the empty basis for the zero ideal.

For instance, with p = 0 in one variable, the pool {1, X, X+1, X²} and exact samples, X and X² pass the numerical test. Only X survives divisibility. Here B = 2, C = 1 and alphabet {1} suffice, with X² an extra candidate.

**Difference from §7.3.** The paper uses a common-field test during enumeration and then interreduces generators. The formal pool can require all combinations from a finite alphabet. B must cover the enlarged pool, including composita with the input field in the arithmetic application. The paper's particular numerical budget need not work unchanged. One can bound the joint field using all finitely many algebraic coefficients. For complex tuples C must suffice for both degree and separation. The proof replaces interreduction with step 2. The Lean definition `recover` is noncomputable. It specifies finite tests without formalizing Turing codes for field operations, effective orders, enumeration, isolating boxes or a minimal field of definition.

## 2. From quantitative separation to computable truth

`KZDecRegistry.computable_period_theory` gives a Mathlib `Computable` Boolean function on pairs of natural numbers. It answers whether an ordered-ring formula holds at the tuple indexed by the first number, using the formula code in the second. Arity m is fixed. The free variables stand for constants, including the real and imaginary components of complex periods. The interpretation uses the real field operations and order in `FirstOrder.Language.ring.sum FirstOrder.Language.order`.

**Inputs.** Every formula has a code. Uniform computable quantifier elimination translates a code to a list of clauses, each a list of sign conditions on numbered integer polynomials. Its equivalence must hold at every real valuation. An empty conjunction is true and an empty disjunction false. Labels 0, 1, 2 request negative, zero, positive respectively. Other labels never match. For every tuple index i and polynomial code j the natural budget N = B(i,j)^C(i) is computable, with B ≥ 2 and C ≥ 1. Nonzero evaluations v obey |v| ≥ exp(−N). At every natural precision t a computable pair of naturals encodes an integer difference within one unit of 3^t v.

**Decision.** Request precision N + 1. A nonzero scaled value has absolute value greater than three. A difference below −1 certifies negativity, one above 1 certifies positivity, and the intervening range certifies zero. This provides all signs without a zero oracle. Computable bounded recursion evaluates both levels of the lists. Correctness for all formulas follows from uniform elimination and surjectivity of the formula numbering. The same formula code works across the family.

This proof uses the separation estimate directly in place of normal forms and sign refinement in §7.4. It proves computability on supplied codes. Encoding syntax, building a quantifier elimination implementation, constructing budgets and computing samples from integrals remain outside the proof. The [TauCeti companion](https://github.com/david44hello/paper_kontsevich-zagier-problem-1-decidable/tree/v1.18/lean_tauceti) supplies a related semantic elimination result in different syntax. This snapshot neither imports it nor derives a computable coding from it.

## 3. Reading the scope and checks

* The [claim map](CLAIM_MAP.tsv) separates the two selected statements (r01, r02) from 22 [companion statements](KZDec/Paper/Statements.lean). Of the latter, 17 are unconditional supporting results and five (c10, c11, c14, c18, c21) have explicit interfaces. In particular c18 takes generators and c21 uses exact tests. The two compared deductions use neither of these interfaces.
* The paper treats convergence and affine realization (Theorem 1.1), format bounds (1.3), the Hodge-theoretic period statement (1.5), numerical integration (Proposition 7.1) and effective enumeration (Lemma 7.2). The comparison leaves the upstream geometric, cohomological, analytic and arithmetic constructions to the paper. The separate decisions in 1.4(1)–(3) are outside the comparison.
* [Verification instructions](README.md) reproduce the build and the checks. The named axiom reports for the solution and companion statements list only `propext`, `Classical.choice` and `Quot.sound`. The hypotheses in the statement file remain inputs regardless of that list.
* Comparator checks the two exported types and proofs. The standard and paranoid runs use the Lean 4.35.0 toolchain. A separate local run used NanoDa 0.4.32 via Comparator's `external_kernels` in a private copy of the configuration. The shipped configuration names no external binary.
* Native replay covers the solution and the library. The full export is checked by leanchecker, leanchecker-paranoid, lean4lean, NanoDa, con-leche and con-ron. Two compiler-generated recursion helpers are outside the safe-name export. In full-export replay NanoDa reported a diagnostic while printing axioms and no typechecking errors. The build checks Lean's own axiom reports separately.
