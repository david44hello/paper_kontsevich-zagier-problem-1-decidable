-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import Mathlib.RingTheory.MvPolynomial.MonomialOrder
public import Mathlib.Analysis.Complex.Exponential
public import Mathlib.Computability.Partrec
public import Mathlib.ModelTheory.Algebra.Ring.Basic
public import Mathlib.ModelTheory.Order
public import Mathlib.ModelTheory.Semantics

/-!
# From separation to period relations and ordered-field decisions

Conditional forms of Theorems 1.2 and 1.4(4). The first recovers the unique reduced
Gröbner basis from a finite search and rational samples. The second proves computability
of truth on codes of ordered-ring formulas for a family of real tuples. Separation,
bounds on individual reduced relations, numerical approximation and effective uniform
quantifier elimination enter explicitly. The geometric proof of these bounds and the
construction of the data from raw integrals are outside these comparisons.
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

open FirstOrder

noncomputable local instance realRing : Language.ring.Structure ℝ :=
  (FirstOrder.Ring.compatibleRingOfRing ℝ).toStructure

noncomputable local instance realOrder : Language.order.Structure ℝ :=
  FirstOrder.Language.orderStructure ℝ

/-- Theorems 1.4(4) and 7.4. Take any surjective formula numbering and a computable
uniform elimination into disjunctions of conjunctions of signed integer polynomials.
Signs 0, 1, 2 mean negative, zero, positive. For a family of real tuples indexed
by natural numbers, assume computable exponential separation budgets (at least two
in base B, with exponent C ≥ 1) and computable integer pairs approximating 3^t
times each atom value to within one, at every precision t. Truth on pairs of input
and formula codes is computable. No sign or zero oracle is given. The real tuple
can list the real and imaginary parts of the period parameters. -/
theorem computable_period_theory {m : ℕ} (p : ℕ → Fin m → ℝ)
    (formula : ℕ → (Language.ring.sum Language.order).Formula (Fin m)) (hAll : Function.Surjective formula)
    (poly : ℕ → MvPolynomial (Fin m) ℤ)
    (qe : ℕ → List (List (ℕ × ℕ))) (hCompQE : Computable qe)
    (hQE : ∀ n (x : Fin m → ℝ), (formula n).Realize x ↔
      ∃ clause ∈ qe n, ∀ a ∈ clause,
        a.2 = if aeval x (poly a.1) < 0 then 0 else if aeval x (poly a.1) = 0 then 1 else 2)
    (B : ℕ × ℕ → ℕ) (C : ℕ → ℕ) (hB : ∀ z, 2 ≤ B z) (hC : ∀ i, 1 ≤ C i)
    (hBudget : Computable fun z : ℕ × ℕ => B z ^ C z.1)
    (hGap : ∀ i j, aeval (p i) (poly j) ≠ 0 →
      Real.exp (-((B (i,j) : ℝ) ^ C i)) ≤ |aeval (p i) (poly j)|)
    (sample : (ℕ × ℕ) × ℕ → ℕ × ℕ) (hComp : Computable sample)
    (hApprox : ∀ i j (t : ℕ), let s := sample ((i,j), t)
      |((s.1 : ℝ) - (s.2 : ℝ)) - 3 ^ t * aeval (p i) (poly j)| ≤ 1) :
    ∃ test : ℕ × ℕ → Bool, Computable test ∧
      (∀ i n, test (i,n) = true ↔ (formula n).Realize (p i)) ∧
      ∀ φ : (Language.ring.sum Language.order).Formula (Fin m), ∃ n, formula n = φ ∧
        ∀ i, test (i,n) = true ↔ φ.Realize (p i) := by
  sorry

end KZDecRegistry
