-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import KZDec.Defs.Basic

/-!
# C14: Format-Uniform Exponent Across All Inputs and Polynomials (Theorem 5.4, Theorem 1.3)
-/

@[expose] public section

namespace KZDec.Proofs

theorem c14_proof :
    ∀ D : FormatUniformData,
      let C : ℕ := Finset.univ.sup D.stratumExp
      1 ≤ C ∧
      (∀ x : D.Input,
        D.basisDeg x ≤ C ∧
        D.basisFieldDeg x ≤ (D.B0 x) ^ C ∧
        D.basisHeight x ≤ ((D.B0 x : ℝ)) ^ C) ∧
      (∀ (x : D.Input) (P : D.Poly), D.evalVal x P ≠ 0 →
        Real.exp (-((D.Bjoint x P : ℝ) ^ C)) ≤ ‖D.evalVal x P‖) := by
  intro D
  dsimp only
  set C : ℕ := Finset.univ.sup D.stratumExp
  have hCpos : 1 ≤ C := by
    let i₀ : Fin D.numStrata := ⟨0, D.h_nonempty⟩
    exact (D.h_stratum_pos i₀).trans (Finset.le_sup (Finset.mem_univ i₀))
  refine ⟨hCpos, ?_, ?_⟩
  · intro x
    have hle : D.stratumExp (D.stratum x) ≤ C :=
      Finset.le_sup (Finset.mem_univ (D.stratum x))
    have hB0_1 : 1 ≤ D.B0 x := by have := D.h_B0 x; omega
    have hB0_real : (1 : ℝ) ≤ (D.B0 x : ℝ) := by exact_mod_cast hB0_1
    refine ⟨(D.h_stratum_deg x).trans hle,
      (D.h_stratum_field x).trans (Nat.pow_le_pow_right hB0_1 hle),
      (D.h_stratum_height x).trans (pow_le_pow_right₀ hB0_real hle)⟩
  · intro x P hne
    have hle : D.stratumExp (D.stratum x) ≤ C :=
      Finset.le_sup (Finset.mem_univ (D.stratum x))
    have hBj_1 : (1 : ℝ) ≤ (D.Bjoint x P : ℝ) := by
      have := D.h_Bjoint x P
      exact_mod_cast (show 1 ≤ D.Bjoint x P by omega)
    have hpow : (D.Bjoint x P : ℝ) ^ (D.stratumExp (D.stratum x)) ≤ (D.Bjoint x P : ℝ) ^ C :=
      pow_le_pow_right₀ hBj_1 hle
    exact (Real.exp_le_exp.mpr (neg_le_neg hpow)).trans (D.h_stratum_sep x P hne)

end KZDec.Proofs
