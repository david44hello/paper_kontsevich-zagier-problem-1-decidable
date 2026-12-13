-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import KZDec.Defs.Basic
import KZDec.Proofs.C17_RationalMoat

/-!
# C18: Filtered Ideal Recovery over Algebraic Coefficient Fields (Proposition 7.1, Theorem 7.3, Theorem 1.2)
-/

@[expose] public section

namespace KZDec.Proofs

theorem c18_proof :
    ∀ (K : Type*) [Field K] [Algebra K ℂ] (m : ℕ) (D : GroebnerAlgorithmData K m),
      let τ : ℝ := (3 : ℝ) ^ (-(D.Bsep ^ D.C : ℤ))
      let S : Set (MvPolynomial (Fin m) K) :=
        {P ∈ (D.superset : Set (MvPolynomial (Fin m) K)) | ‖D.approxEval P‖ < τ / 2}
      12 ≤ D.Bsep ∧
      S = {P ∈ (D.superset : Set (MvPolynomial (Fin m) K)) | MvPolynomial.aeval D.p P = 0} ∧
      (D.trueBasis : Set (MvPolynomial (Fin m) K)) ⊆ S ∧
      Ideal.span S = RingHom.ker (MvPolynomial.aeval D.p) := by
  intro K _ _ m D
  dsimp only
  set τ : ℝ := (3 : ℝ) ^ (-(D.Bsep ^ D.C : ℤ))
  set S : Set (MvPolynomial (Fin m) K) :=
    {P ∈ (D.superset : Set (MvPolynomial (Fin m) K)) | ‖D.approxEval P‖ < τ / 2}
  have hd0 : 2 ≤ D.d0 := by
    rw [D.h_d0]
    calc
      2 = 2 ^ 1 := by norm_num
      _ ≤ D.B0 ^ 1 := Nat.pow_le_pow_left D.h_B0 1
      _ ≤ D.B0 ^ D.C := Nat.pow_le_pow_right (by have := D.h_B0; omega) D.h_C
  have hH0 : 2 ≤ D.H0 := by rw [D.h_H0, ← D.h_d0]; exact hd0
  have hH1 : 12 ≤ D.H1 := by
    rw [D.h_H1]
    nlinarith
  have hBsep12 : 12 ≤ D.Bsep := by
    rw [D.h_Bsep]
    exact le_trans hH1 (le_trans (le_max_left _ _) (le_max_right _ _))
  have ⟨hτ_pos, hτ_lt⟩ := c17_proof.{0}.1 D.Bsep D.C (by omega) D.h_C
  have hSeq : S = {P ∈ (D.superset : Set (MvPolynomial (Fin m) K)) | MvPolynomial.aeval D.p P = 0} := by
    ext P
    simp only [S, Set.mem_ofPred_eq, Finset.mem_coe]
    constructor
    · rintro ⟨hP, hlt⟩
      refine ⟨hP, ?_⟩
      have hgap : MvPolynomial.aeval D.p P = 0 ∨ τ < ‖MvPolynomial.aeval D.p P‖ := by
        rcases D.h_transc_gap P hP with h0 | hge
        · exact Or.inl h0
        · exact Or.inr (lt_of_lt_of_le hτ_lt hge)
      exact ((c17_proof.{0}.2.1 τ (MvPolynomial.aeval D.p P)
        (D.approxEval P) hτ_pos hgap (D.h_approx_err P hP)).1).mpr hlt
    · rintro ⟨hP, h0⟩
      refine ⟨hP, ?_⟩
      exact ((c17_proof.{0}.2.1 τ (MvPolynomial.aeval D.p P)
        (D.approxEval P) hτ_pos (Or.inl h0) (D.h_approx_err P hP)).1).mp h0
  have hsub : (D.trueBasis : Set (MvPolynomial (Fin m) K)) ⊆ S := by
    rw [hSeq]
    intro P hP
    refine ⟨D.h_basis_subset hP, ?_⟩
    have hker : P ∈ RingHom.ker (MvPolynomial.aeval (R := K) D.p) := by
      rw [← D.h_basis_generates]
      exact Ideal.subset_span hP
    exact hker
  have hspan : Ideal.span S = RingHom.ker (MvPolynomial.aeval D.p) := by
    rw [hSeq]
    exact c17_proof.2.2 _ _
      (D.trueBasis : Set (MvPolynomial (Fin m) K))
      (D.superset : Set (MvPolynomial (Fin m) K))
      (Finset.coe_subset.mpr D.h_basis_subset)
      D.h_basis_generates
  exact ⟨hBsep12, hSeq, hsub, hspan⟩

end KZDec.Proofs
