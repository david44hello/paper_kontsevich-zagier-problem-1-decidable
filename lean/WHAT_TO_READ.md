# Recovering the full relation ideal

[RegistryChallenge.lean](RegistryChallenge.lean) imports two Mathlib modules
and leaves one proof open for Comparator. [RegistrySolution.lean](RegistrySolution.lean)
proves this conditional theorem using polynomial division from Mathlib and
the [rational threshold estimate](KZDec/Proofs/C17_RationalMoat.lean).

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

## 2. Supporting results and scope

The [claim map](CLAIM_MAP.tsv) marks r01 as the only selected statement.
The [22 companion statements](KZDec/Paper/Statements.lean) include 17 unconditional
results and five deductions with explicit inputs. In particular, c18 assumes
generators. The compared proof constructs its own generators.

Row r02, [the truth theorem on codes](KZDec/Proofs/PeriodTheory.lean), is
supporting material. Its assumptions include effective elimination valid at
every valuation, computable separation budgets and scaled approximations.
It is independent of the basis proof and outside the comparison.

The comparison leaves convergence, the construction of the bounds and samples
and the Hodge-theoretic arguments to the paper. It covers the recovery step
of Theorems 1.2 and 7.3. The decisions of Theorem 1.4 are outside its scope.

## 3. Verification

The [build command](README.md) checks 24 named axiom reports, including the
single comparison target. The allowed axioms are `propext`, `Classical.choice`
and `Quot.sound`. The mathematical hypotheses remain inputs.

Comparator checks the one exported statement against its proof. Standard and
paranoid modes use Lean 4.35.0. Standalone NanoDa 0.4.32 can be run separately
through Comparator's `external_kernels` in a local copy of the configuration.
The shipped configuration names no external binary. The library and solution
also support native replay and full export checks with leanchecker,
leanchecker-paranoid, lean4lean, NanoDa, con-leche and con-ron.
