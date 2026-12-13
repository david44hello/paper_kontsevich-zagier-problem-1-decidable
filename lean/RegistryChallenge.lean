-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import Mathlib.RingTheory.MvPolynomial.MonomialOrder
public import Mathlib.Analysis.Complex.Exponential

/-!
# Recovering the reduced Gröbner basis of a period relation ideal

A conditional form of Theorems 1.2 and 7.3. Given bounds on individual
reduced rows, a covering monic pool, numerical separation and rational
complex samples, two finite filters recover the unique reduced Gröbner
basis of the full evaluation kernel. The filters are specified noncomputably.
The geometric and arithmetic bounds and the construction of these data
from raw period integrals remain outside the comparison.
-/

@[expose] public section

namespace KZDecRegistry

open MvPolynomial

section Relations
variable {m : ℕ} {K : Type} [Field K]

/-- An individual monic relation with divisibility-minimal leading exponent and
standard tail. All divisibility tests use componentwise order on exponents. -/
def reducedRow (o : MonomialOrder (Fin m)) (I : Ideal (MvPolynomial (Fin m) K))
    (g : MvPolynomial (Fin m) K) : Prop :=
  g ∈ I ∧ o.Monic g ∧
    (∀ f ∈ I, f ≠ 0 → ¬ o.degree f < o.degree g) ∧
    ∀ d ∈ g.support, d ≠ o.degree g → ∀ f ∈ I, f ≠ 0 → ¬ o.degree f ≤ d

/-- Monic generators covering every nonzero leading monomial. No monomial of a
generator is divisible by the leading monomial of another generator. -/
def reducedBasis (o : MonomialOrder (Fin m)) (I : Ideal (MvPolynomial (Fin m) K))
    (G : Finset (MvPolynomial (Fin m) K)) : Prop :=
  Ideal.span (G : Set (MvPolynomial (Fin m) K)) = I ∧
  (∀ f ∈ I, f ≠ 0 → ∃ g ∈ G, o.degree g ≤ o.degree f) ∧
  ∀ g ∈ G, o.Monic g ∧ ∀ h ∈ G, h ≠ g → ∀ d ∈ g.support, ¬ o.degree h ≤ d

/-- Squared rational norm test. The second filter uses only the first filter's
finite output. Equal heads are allowed here. Uniqueness follows by cancellation. -/
noncomputable def recover (o : MonomialOrder (Fin m))
    (pool : Finset (MvPolynomial (Fin m) K))
    (sample : MvPolynomial (Fin m) K → ℚ × ℚ) (δ : ℚ) :
    Finset (MvPolynomial (Fin m) K) :=
  open scoped Classical in
  let S := pool.filter fun f =>
    (sample f).1 ^ 2 + (sample f).2 ^ 2 < (δ / 2) ^ 2
  S.filter fun g => ∀ h ∈ S, ¬ o.degree h < o.degree g ∧
    ∀ d ∈ g.support, d ≠ o.degree g → ¬ o.degree h ≤ d

/-- Theorems 1.2 and 7.3, after convergence and the arithmetic bounds.
Fix a field acting on ℂ, a monomial order, a finite coefficient alphabet and a
finite monic pool covering every monic polynomial of degree at most C over that
alphabet. For every tuple with this bound on individual reduced rows, assume
exponential separation of nonzero pool evaluations and rational complex samples
within δ/4, where δ = 3^(-B^C), B ≥ 2, C ≥ 1. The two finite filters return the
unique reduced Gröbner basis of the entire evaluation kernel. This alternative to
interreduction does not construct the alphabet, isolating boxes or primitive field. -/
theorem recover_period_relation_basis [Algebra K ℂ]
    (o : MonomialOrder (Fin m)) (B C : ℕ) (hB : 2 ≤ B) (hC : 1 ≤ C)
    (alphabet : Finset K) (pool : Finset (MvPolynomial (Fin m) K))
    (hMonic : ∀ g ∈ pool, o.Monic g)
    (hCover : ∀ g : MvPolynomial (Fin m) K, o.Monic g → g.totalDegree ≤ C →
      (∀ d ∈ g.support, g.coeff d ∈ alphabet) → g ∈ pool)
    (p : Fin m → ℂ)
    (hBounds : ∀ g, reducedRow o (RingHom.ker (aeval p)) g →
      g.totalDegree ≤ C ∧ ∀ d ∈ g.support, g.coeff d ∈ alphabet)
    (hGap : ∀ g ∈ pool, aeval p g ≠ 0 → Real.exp (-((B : ℝ) ^ C)) ≤ ‖aeval p g‖)
    (sample : MvPolynomial (Fin m) K → ℚ × ℚ)
    (hSample : ∀ g ∈ pool,
      ‖((sample g).1 : ℂ) + ((sample g).2 : ℂ) * Complex.I - aeval p g‖ <
        ((3 : ℝ) ^ (B ^ C))⁻¹ / 4) :
    ∀ G : Finset (MvPolynomial (Fin m) K),
      reducedBasis o (RingHom.ker (aeval p)) G ↔
        G = recover o pool sample ((3 : ℚ) ^ (B ^ C))⁻¹ := by
  sorry

end Relations

end KZDecRegistry
