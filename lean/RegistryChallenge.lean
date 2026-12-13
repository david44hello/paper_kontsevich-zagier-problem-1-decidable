-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import Mathlib.RingTheory.MvPolynomial.MonomialOrder
public import Mathlib.NumberTheory.MahlerMeasure
public import Mathlib.RingTheory.Ideal.Height
public import Mathlib.Analysis.Complex.Exponential
public import Mathlib.Analysis.Normed.Group.Constructions

/-!
# Bounded recovery of relation ideals without a separation oracle

A supplement to the basis recovery argument of §§7.2–7.3. Given arithmetic
bounds for individual reduced rows, construct a finite search with an explicit
size bound. For a tuple of known relation-ideal height, use successively tighter
coordinate enclosures and an ideal-height test. No lower bound on nonzero
polynomial evaluations is required. This is a mathematical stopping criterion.
-/

@[expose] public section

namespace KZDecRegistry

open MvPolynomial Filter Topology
open scoped NNReal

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


/-- An integer polynomial certificate of degree at most d and Mahler measure
at most M for a coefficient in the chosen embedding. -/
def certified [Algebra K ℂ] (d M : ℕ) (a : K) : Prop :=
  ∃ f : Polynomial ℤ, f ≠ 0 ∧ f.natDegree ≤ d ∧
    (f.map (Int.castRingHom ℂ)).mahlerMeasure ≤ (M : ℝ) ∧
    (f.map (Int.castRingHom ℂ)).IsRoot (algebraMap K ℂ a)

def alphabetBound (d M : ℕ) : ℕ :=
  d * ∏ i : Fin (d + 1), (2 * (d.choose (i : ℕ) * M) + 1)

def poolBound (m D d M : ℕ) : ℕ := (alphabetBound d M + 1) ^ ((D + 1) ^ m)

/-- No dependence on the unknown tuple or its relations. -/
def candidate [Algebra K ℂ] (o : MonomialOrder (Fin m)) (D d M : ℕ)
    (g : MvPolynomial (Fin m) K) : Prop :=
  o.Monic g ∧ g.totalDegree ≤ D ∧ ∀ e ∈ g.support, certified d M (g.coeff e)

def center (sample : Fin m → ℚ × ℚ) (i : Fin m) : ℂ :=
  ((sample i).1 : ℂ) + ((sample i).2 : ℂ) * Complex.I

/-- A bound for the variation per unit distance on the sup-norm ball
of radius R ≥ 1. The product is over all coordinates, including unused ones. -/
noncomputable def lip [Algebra K ℂ] (f : MvPolynomial (Fin m) K) (R : ℝ) : ℝ :=
  ∑ e ∈ f.support, ‖algebraMap K ℂ (f.coeff e)‖ *
    ((∑ i, (e i : ℝ)) * ∏ i, R ^ e i)

/-- A single point evaluation per polynomial at stage n. The first sample
fixes a radius containing all centers and the true tuple. -/
noncomputable def possible [Algebra K ℂ] (pool : Finset (MvPolynomial (Fin m) K))
    (x : ℕ → Fin m → ℚ × ℚ) (n : ℕ) : Finset (MvPolynomial (Fin m) K) :=
  open scoped Classical in
  pool.filter fun f =>
    ‖aeval (center (x n)) f‖ ≤ lip f (‖center (x 0)‖ + 2) * (1 / ((n : ℝ)+1))

/-- Keep exactly the minimal heads with standard tails among the survivors. -/
noncomputable def selectRows (o : MonomialOrder (Fin m))
    (S : Finset (MvPolynomial (Fin m) K)) : Finset (MvPolynomial (Fin m) K) :=
  open scoped Classical in
  S.filter fun g => ∀ h ∈ S, ¬ o.degree h < o.degree g ∧
    ∀ d ∈ g.support, d ≠ o.degree g → ¬ o.degree h ≤ d

noncomputable def generated (S : Finset (MvPolynomial (Fin m) K)) : Ideal (MvPolynomial (Fin m) K) :=
  Ideal.span (S : Set (MvPolynomial (Fin m) K))

/-- Input bounds on individual reduced rows and the exact codimension h. -/
def admissible (K : Type) [Field K] [Algebra K ℂ] (o : MonomialOrder (Fin m)) (D d M h : ℕ)
    (p : Fin m → ℂ) : Prop :=
  let I := RingHom.ker (aeval p : MvPolynomial (Fin m) K →ₐ[K] ℂ)
  I.height = h ∧ ∀ g, reducedRow o I g →
    g.totalDegree ≤ D ∧ ∀ e ∈ g.support, certified d M (g.coeff e)
end Relations

/-- Uniform finite search, sound stopping, eventual success and unbounded delay.
For any field acting on ℂ, assume bounds D, d, M on the degrees and coefficient
certificates of individual reduced rows, and the exact height h of the evaluation
kernel. At stage n a rational complex tuple approximates the unknown tuple within
1/(n+1) in the sup metric. A point evaluation with a variation bound selects the
survivors. The height test succeeds exactly when they generate the true kernel,
and then the finite divisibility filter returns its unique reduced Gröbner basis.
Even for two variables over ℚ and all four bounds equal to one, two different
kernels can have identical sample prefixes and arbitrarily late success. -/
theorem bounded_relation_recovery :
    (∀ (m : ℕ) (K : Type) [Field K] [Algebra K ℂ] (o : MonomialOrder (Fin m)) (D d M : ℕ),
      ∃ pool : Finset (MvPolynomial (Fin m) K),
        (∀ g, g ∈ pool ↔ candidate o D d M g) ∧ pool.card ≤ poolBound m D d M ∧
        ∀ (p : Fin m → ℂ) (h : ℕ), admissible K o D d M h p →
          ∀ x : ℕ → Fin m → ℚ × ℚ, (∀ n, dist p (center (x n)) ≤ 1 / ((n : ℝ)+1)) →
            let S := fun n => possible pool x n
            (∃ N : ℕ, ∀ n ≥ N, (generated (S n)).height ≤ h) ∧
            ∀ n : ℕ,
              ((generated (S n)).height ≤ h ↔ generated (S n) = RingHom.ker (aeval p)) ∧
              ((generated (S n)).height ≤ h →
                ∀ G : Finset (MvPolynomial (Fin m) K),
                  reducedBasis o (RingHom.ker (aeval p)) G ↔ G = selectRows o (S n))) ∧
    (∀ (o : MonomialOrder (Fin 2)) (N : ℕ),
      ∃ (p q : Fin 2 → ℂ) (x y : ℕ → Fin 2 → ℚ × ℚ),
        admissible ℚ o 1 1 1 1 p ∧ admissible ℚ o 1 1 1 1 q ∧
        RingHom.ker (aeval p : MvPolynomial (Fin 2) ℚ →ₐ[ℚ] ℂ) ≠ RingHom.ker (aeval q) ∧
        (∀ n, dist p (center (x n)) ≤ 1 / ((n : ℝ)+1)) ∧
        (∀ n, dist q (center (y n)) ≤ 1 / ((n : ℝ)+1)) ∧
        (∀ n ≤ N, x n = y n) ∧
        ∀ pool : Finset (MvPolynomial (Fin 2) ℚ), (∀ g, g ∈ pool ↔ candidate o 1 1 1 g) →
          ∀ n ≤ N, 1 < (generated (possible pool x n)).height ∧
                    1 < (generated (possible pool y n)).height) := by
  sorry

end KZDecRegistry
