-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import Mathlib.Algebra.BigOperators.Group.Finset.Defs
public import Mathlib.Algebra.MvPolynomial.Basic
public import Mathlib.Algebra.MvPolynomial.Degrees
public import Mathlib.Algebra.MvPolynomial.Eval
public import Mathlib.Algebra.MvPolynomial.Rename
public import Mathlib.Analysis.Complex.Norm
public import Mathlib.Data.Nat.Choose.Basic
public import Mathlib.FieldTheory.IntermediateField.Adjoin.Basic
public import Mathlib.FieldTheory.IsAlgClosed.Basic
public import Mathlib.RingTheory.Algebraic.Basic
public import Mathlib.RingTheory.AlgebraicIndependent.Basic

/-!
# Standalone Palomar Registry Challenge for *Kontsevich and Zagier's (2001) Problem 1 Solved* (Unconditional Pure-Mathlib Cores)

This standalone statement file imports only upstream Mathlib (`v4.35.0`, zero local imports)
and specifies two unconditional pure-Mathlib algebraic theorems proved inside the accompanying
library (`lean/KZDec/`):

1. `KZDecRegistry.complex_to_real_disjoint_support_expansion`: for the complex-to-real
   substitution `T_j ↦ U_j + i V_j` on `MvPolynomial (Fin m) ℂ` (§8.1), proves injectivity,
   evaluation compatibility at `a + i b`, the exact disjoint-support binomial coefficient
   formula on `(α, β)` exponents, exact total-degree preservation, and the complex
   coefficient-norm bound `‖(complexToRealMap m P).coeff (α ⊕ β)‖ ≤ 2^{totalDegree P} * ‖P.coeff (α + β)‖`
   (`2^{totalDegree P}` times the corresponding source coefficient norm, without formalizing
   algebraic-number Weil height or number-field degree transfer).
2. `KZDecRegistry.relation_ideal_algebraicity_indep_and_field_mem`: for the polynomial
   evaluation kernel `I = RingHom.ker (MvPolynomial.aeval p)` of an arbitrary tuple
   `p : Fin m → L` over a field extension `L / K` (§8.2(3)–(5)), proves primality of `I`,
   the linear algebraicity criterion when `K` is algebraically closed (`IsAlgClosed K`
   restricted to part (2)), elimination-ideal characterization of algebraic independence on
   arbitrary subtuples `S`, and rational field membership `p j ∈ K(p_S)` via a linear relation
   with denominator outside `I` (taking the evaluation kernel directly rather than a computed
   Gröbner basis or decision algorithm).

Disclosure: this statement file contains exactly two intentional statement placeholders
matched by `lake comparator` against zero-placeholder proofs in `RegistrySolution.lean` and
`lean/KZDec/`. These two unconditional algebraic theorems are distinct from the paper's
decidability resolution of Kontsevich–Zagier Problem 1, format-uniform transcendence measures,
and Hodge-theoretic period equality; geometric, analytic, Hodge-theoretic, and algorithmic
steps (and the separate `TauCeti` companion on tag `v1.18`) are outside this Mathlib-only
registry entry.
-/

@[expose] public section

open scoped BigOperators

namespace KZDecRegistry

/-- Ring homomorphism `T_j ↦ U_j + i V_j` expanding a complex polynomial in `m` variables into
a polynomial in `2m` real/imaginary variables (§8.1, Theorem 1.3 complex reduction). -/
noncomputable def complexToRealMap (m : ℕ) :
    MvPolynomial (Fin m) ℂ →ₐ[ℂ] MvPolynomial (Fin m ⊕ Fin m) ℂ :=
  MvPolynomial.aeval (fun j : Fin m =>
    MvPolynomial.X (Sum.inl j) + MvPolynomial.C Complex.I * MvPolynomial.X (Sum.inr j))

/-- **Target 1 (§8.1 Complex-to-Real Disjoint-Support Expansion, Degree Preservation, and
Complex Coefficient-Norm Bound):**
Under the `ℂ`-algebra homomorphism `complexToRealMap m` sending `T_j ↦ U_j + i V_j`:
(1) `complexToRealMap m` is injective;
(2) evaluating at `Sum.elim a b` (`a, b : Fin m → ℝ`) agrees with evaluating `P` at `a + i b`;
(3) every `(α, β)` coefficient equals `P.coeff (α + β) * i^{∑ β_j} * ∏_j C(α_j + β_j, β_j)`;
(4) total degree is preserved exactly: `(complexToRealMap m P).totalDegree = P.totalDegree`;
(5) every complex coefficient norm obeys
    `‖(complexToRealMap m P).coeff (α ⊕ β)‖ ≤ 2^{P.totalDegree} * ‖P.coeff (α + β)‖`.
Full algebraic-number Weil height and number-field degree transfer remain outside this
pure-Mathlib comparison. -/
theorem complex_to_real_disjoint_support_expansion (m : ℕ) :
    Function.Injective (complexToRealMap m) ∧
    (∀ (a b : Fin m → ℝ) (P : MvPolynomial (Fin m) ℂ),
      MvPolynomial.aeval (Sum.elim (fun j => (a j : ℂ)) (fun j => (b j : ℂ)))
        (complexToRealMap m P) =
      MvPolynomial.aeval (fun j => (a j : ℂ) + Complex.I * (b j : ℂ)) P) ∧
    (∀ (P : MvPolynomial (Fin m) ℂ) (α β : Fin m →₀ ℕ),
      (complexToRealMap m P).coeff (α.mapDomain Sum.inl + β.mapDomain Sum.inr) =
        P.coeff (α + β) * Complex.I ^ (∑ j : Fin m, β j) *
          ∏ j : Fin m, (Nat.choose (α j + β j) (β j) : ℂ)) ∧
    (∀ P : MvPolynomial (Fin m) ℂ,
      (complexToRealMap m P).totalDegree = P.totalDegree) ∧
    (∀ (P : MvPolynomial (Fin m) ℂ) (α β : Fin m →₀ ℕ),
      ‖(complexToRealMap m P).coeff (α.mapDomain Sum.inl + β.mapDomain Sum.inr)‖ ≤
        (2 : ℝ) ^ P.totalDegree * ‖P.coeff (α + β)‖) := by
  sorry

/-- **Target 2 (§8.2(3)–(5) Evaluation-Kernel Relation-Ideal Criteria for Arbitrary Subtuples):**
For any field extension `L / K` and tuple `p : Fin m → L` with evaluation kernel
`I = RingHom.ker (MvPolynomial.aeval p)`:
(1) `I` is a prime ideal;
(2) when `K` is algebraically closed (`IsAlgClosed K`), `p j` is algebraic over `K` if and
    only if `X j - C α ∈ I` for some `α : K`;
(3) for every subtuple `S : Set (Fin m)`, `(p i)_{i ∈ S}` is algebraically independent over
    `K` if and only if no nonzero `P ∈ MvPolynomial S K` maps into `I` under `rename Subtype.val`;
(4) for every subtuple `S : Set (Fin m)` and `j : Fin m`, `p j ∈ K(p_S)` if and only if there
    exist `h₀, h₁ ∈ MvPolynomial S K` with `rename Subtype.val h₁ ∉ I` and
    `rename Subtype.val h₁ * X j - rename Subtype.val h₀ ∈ I`.
This compares the exact evaluation-kernel criteria directly, not a computed Gröbner basis or
algorithmic decision procedure. -/
theorem relation_ideal_algebraicity_indep_and_field_mem
    (K L : Type*) [Field K] [Field L] [Algebra K L] (m : ℕ) (p : Fin m → L) :
    let I : Ideal (MvPolynomial (Fin m) K) := RingHom.ker (MvPolynomial.aeval p)
    I.IsPrime ∧
    (IsAlgClosed K → ∀ j : Fin m,
      IsAlgebraic K (p j) ↔ ∃ α : K, MvPolynomial.X j - MvPolynomial.C α ∈ I) ∧
    (∀ S : Set (Fin m),
      AlgebraicIndependent K (fun i : S => p i.1) ↔
        ∀ P : MvPolynomial S K, MvPolynomial.rename Subtype.val P ∈ I → P = 0) ∧
    (∀ (S : Set (Fin m)) (j : Fin m),
      p j ∈ IntermediateField.adjoin K (p '' S) ↔
        ∃ h₀ h₁ : MvPolynomial S K,
          MvPolynomial.rename Subtype.val h₁ ∉ I ∧
          MvPolynomial.rename Subtype.val h₁ * MvPolynomial.X j -
            MvPolynomial.rename Subtype.val h₀ ∈ I) := by
  sorry

end KZDecRegistry
