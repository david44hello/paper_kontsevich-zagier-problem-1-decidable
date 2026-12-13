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

import KZDec.Deep.ComplexToRealDegreeBound
import KZDec.Proofs.C20_AlgebraicityFieldMem

/-!
# Palomar Registry Solution Module (`RegistrySolution`)

Provides zero-placeholder proofs for both standalone pure-Mathlib targets declared in
`RegistryChallenge.lean` by privately importing `KZDec.Deep.ComplexToRealDegreeBound` and
`KZDec.Proofs.C20_AlgebraicityFieldMem` so that the public import interface matches
`RegistryChallenge.lean` identically.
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

/-- Proof of Target 1 (`complex_to_real_disjoint_support_expansion`) via
`KZDec.Deep.ComplexToReal.complex_to_real_disjoint_support_expansion`. -/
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
        (2 : ℝ) ^ P.totalDegree * ‖P.coeff (α + β)‖) :=
  KZDec.Deep.ComplexToReal.complex_to_real_disjoint_support_expansion m

/-- Proof of Target 2 (`relation_ideal_algebraicity_indep_and_field_mem`) via
`KZDec.Proofs.c20_proof`. -/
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
            MvPolynomial.rename Subtype.val h₀ ∈ I) :=
  KZDec.Proofs.c20_proof K L m p

end KZDecRegistry
