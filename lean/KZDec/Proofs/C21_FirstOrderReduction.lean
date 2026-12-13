-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import KZDec.Defs.Basic

/-!
# C21: Relative Boolean Truth Reduction (§7.4, §8.3, Theorem 7.4, Theorem 1.4(4))
-/

@[expose] public section

namespace KZDec.Proofs.C21

private lemma decideFormula_iff {m : ℕ} (p : Fin m → ℝ)
    (isZero isPos : MvPolynomial (Fin m) ℤ → Bool)
    (h_zero : ∀ P, isZero P = true ↔ MvPolynomial.aeval p P = 0)
    (h_pos : ∀ P, MvPolynomial.aeval p P ≠ 0 → (isPos P = true ↔ 0 < MvPolynomial.aeval p P)) :
    ∀ φ : QuantFreeFormula m, decideFormula isZero isPos φ = true ↔ evalFormula p φ
  | .eq0 P => h_zero P
  | .gt0 P => by
    simp only [decideFormula, evalFormula]
    by_cases hz : isZero P = true
    · simp only [hz, ↓reduceIte, Bool.false_eq_true, false_iff, not_lt]
      have h0 : MvPolynomial.aeval p P = 0 := (h_zero P).mp hz
      rw [h0]
    · simp only [hz]
      have hne : MvPolynomial.aeval p P ≠ 0 := fun h0 => hz ((h_zero P).mpr h0)
      exact h_pos P hne
  | .not φ => by
    simp only [decideFormula, evalFormula, Bool.not_eq_true']
    rw [← decideFormula_iff p isZero isPos h_zero h_pos φ]
    cases decideFormula isZero isPos φ <;> simp
  | .and φ ψ => by
    simp only [decideFormula, evalFormula, Bool.and_eq_true]
    rw [decideFormula_iff p isZero isPos h_zero h_pos φ,
        decideFormula_iff p isZero isPos h_zero h_pos ψ]
  | .or φ ψ => by
    simp only [decideFormula, evalFormula, Bool.or_eq_true]
    rw [decideFormula_iff p isZero isPos h_zero h_pos φ,
        decideFormula_iff p isZero isPos h_zero h_pos ψ]

end KZDec.Proofs.C21

namespace KZDec.Proofs

theorem c21_proof :
    (∀ (m : ℕ) (p : Fin m → ℝ) (isZero isPos : MvPolynomial (Fin m) ℤ → Bool),
      (∀ P, isZero P = true ↔ MvPolynomial.aeval p P = 0) →
      (∀ P, MvPolynomial.aeval p P ≠ 0 → (isPos P = true ↔ 0 < MvPolynomial.aeval p P)) →
      ∀ φ : QuantFreeFormula m, decideFormula isZero isPos φ = true ↔ evalFormula p φ) ∧
    (∀ (m : ℕ) (D : FirstOrderPeriodData m) (s : D.Sentence),
      decideFormula D.isZero D.isPos (D.tarskiQE s) = true ↔ D.holds s) := by
  refine ⟨fun _ p isZero isPos hz hp φ =>
            KZDec.Proofs.C21.decideFormula_iff p isZero isPos hz hp φ, ?_⟩
  intro _ D s
  rw [KZDec.Proofs.C21.decideFormula_iff D.p D.isZero D.isPos D.h_zero_oracle D.h_pos_oracle]
  exact (D.h_qe_equiv s).symm

end KZDec.Proofs
