-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import KZDec.Defs.Basic
import Mathlib.Analysis.Calculus.Deriv.Linear
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

@[expose] public section

open scoped BigOperators

namespace KZDec.Proofs

private lemma circle_deriv_div_eq_I (r : ℝ) (hr : 0 < r) (φ : ℝ) :
    deriv (fun t : ℝ => (r : ℂ) * Complex.exp (Complex.I * (t : ℂ))) φ /
      ((r : ℂ) * Complex.exp (Complex.I * (φ : ℂ))) = Complex.I := by
  have h1 : HasDerivAt (fun t : ℝ => (t : ℂ)) (1 : ℂ) φ :=
    Complex.ofRealCLM.hasDerivAt
  have h2 : HasDerivAt (fun t : ℝ => Complex.I * (t : ℂ)) (Complex.I * 1) φ :=
    h1.const_mul Complex.I
  have h3 : HasDerivAt (fun t : ℝ => Complex.exp (Complex.I * (t : ℂ)))
      (Complex.exp (Complex.I * (φ : ℂ)) * (Complex.I * 1)) φ :=
    h2.cexp
  have h4 : HasDerivAt (fun t : ℝ => (r : ℂ) * Complex.exp (Complex.I * (t : ℂ)))
      ((r : ℂ) * (Complex.exp (Complex.I * (φ : ℂ)) * (Complex.I * 1))) φ :=
    h3.const_mul (r : ℂ)
  rw [h4.deriv, mul_one]
  have hr_ne : (r : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (ne_of_gt hr)
  have hexp_ne : Complex.exp (Complex.I * (φ : ℂ)) ≠ 0 := Complex.exp_ne_zero _
  have hprod_ne : (r : ℂ) * Complex.exp (Complex.I * (φ : ℂ)) ≠ 0 := mul_ne_zero hr_ne hexp_ne
  rw [← mul_assoc]
  exact mul_div_cancel_left₀ Complex.I hprod_ne

private lemma periodTheta_ne_zero : periodTheta ≠ 0 := by
  unfold periodTheta
  refine mul_ne_zero (mul_ne_zero two_ne_zero ?_) Complex.I_ne_zero
  exact Complex.ofReal_ne_zero.mpr Real.pi_ne_zero

theorem c05_proof :
    (∀ (r : ℝ) (c : ℕ), 0 < r →
      (∫ φ in (0 : ℝ)..(2 * Real.pi),
        deriv (fun t : ℝ => (r : ℂ) * Complex.exp (Complex.I * t)) φ /
          ((r : ℂ) * Complex.exp (Complex.I * φ))) = periodTheta ∧
      (∏ _ : Fin c,
        (∫ φ in (0 : ℝ)..(2 * Real.pi),
          deriv (fun t : ℝ => (r : ℂ) * Complex.exp (Complex.I * t)) φ /
            ((r : ℂ) * Complex.exp (Complex.I * φ)))) = periodTheta ^ c) ∧
    (∀ (k : ℕ) (sign : Fin k → ℤ) (divCount : Fin k → ℕ)
      (pieceVol : Fin k → ℝ) (cycleIntegral : Fin k → ℂ),
      (∀ ν, cycleIntegral ν = periodTheta ^ (divCount ν) * (pieceVol ν : ℂ)) →
      ((∑ ν : Fin k, (sign ν : ℝ) * pieceVol ν : ℝ) : ℂ) =
        ∑ ν : Fin k, (sign ν : ℂ) * periodTheta⁻¹ ^ (divCount ν) * cycleIntegral ν) := by
  refine ⟨?_, ?_⟩
  · intro r c hr
    have hint : (∫ φ in (0 : ℝ)..(2 * Real.pi),
        deriv (fun t : ℝ => (r : ℂ) * Complex.exp (Complex.I * t)) φ /
          ((r : ℂ) * Complex.exp (Complex.I * φ))) = periodTheta := by
      have hfun : (fun φ : ℝ =>
          deriv (fun t : ℝ => (r : ℂ) * Complex.exp (Complex.I * t)) φ /
            ((r : ℂ) * Complex.exp (Complex.I * φ))) = fun _ => Complex.I :=
        funext (circle_deriv_div_eq_I r hr)
      rw [hfun, intervalIntegral.integral_const, sub_zero, Complex.real_smul]
      simp [periodTheta]
    refine ⟨hint, ?_⟩
    rw [Finset.prod_const, Finset.card_fin, hint]
  · intro k sign divCount pieceVol cycleIntegral hpair
    push_cast
    refine Finset.sum_congr rfl (fun ν _ => ?_)
    rw [hpair ν]
    have hinv : periodTheta⁻¹ ^ (divCount ν) * periodTheta ^ (divCount ν) = 1 := by
      rw [← mul_pow, inv_mul_cancel₀ periodTheta_ne_zero, one_pow]
    calc
      (sign ν : ℂ) * (pieceVol ν : ℂ)
        = (sign ν : ℂ) * (1 * (pieceVol ν : ℂ)) := by rw [one_mul]
      _ = (sign ν : ℂ) * ((periodTheta⁻¹ ^ (divCount ν) * periodTheta ^ (divCount ν)) *
            (pieceVol ν : ℂ)) := by rw [hinv]
      _ = (sign ν : ℂ) * periodTheta⁻¹ ^ (divCount ν) *
            (periodTheta ^ (divCount ν) * (pieceVol ν : ℂ)) := by ring

end KZDec.Proofs
