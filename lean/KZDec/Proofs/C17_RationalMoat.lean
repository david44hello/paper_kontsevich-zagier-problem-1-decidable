-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import KZDec.Defs.Basic
import Mathlib.Analysis.Complex.ExponentialBounds

/-!
# C17: Rational Moat, Triangle-Inequality Zero Test, and Ideal Assembly (§7.3, Theorem 7.3)
-/

@[expose] public section

namespace KZDec.Proofs.C17

private lemma exp_one_lt_three : Real.exp 1 < 3 := by
  have h := Real.exp_one_lt_d9
  linarith

private lemma rational_moat_lt_exp (Bsep C : ℕ) (hB : 2 ≤ Bsep) (hC : 1 ≤ C) :
    0 < (3 : ℝ) ^ (-(Bsep ^ C : ℤ)) ∧
    (3 : ℝ) ^ (-(Bsep ^ C : ℤ)) < Real.exp (-((Bsep : ℝ) ^ C)) := by
  have _ := hC
  refine ⟨zpow_pos (by norm_num) _, ?_⟩
  rw [← Int.natCast_pow, zpow_neg, zpow_natCast, Real.exp_neg]
  have hpow_pos : 0 < Bsep ^ C := pow_pos (by omega) C
  have hexp_eq : Real.exp ((Bsep : ℝ) ^ C) = (Real.exp 1) ^ (Bsep ^ C) := by
    rw [← Nat.cast_pow, ← Real.exp_nat_mul, mul_one]
  rw [inv_lt_inv₀ (by positivity) (Real.exp_pos _), hexp_eq]
  exact pow_lt_pow_left₀ exp_one_lt_three (Real.exp_pos 1).le (by omega)

private lemma triangle_zero_test (τ : ℝ) (v v_tilde : ℂ) (hτ : 0 < τ)
    (hgap : v = 0 ∨ τ < ‖v‖) (herr : ‖v_tilde - v‖ < τ / 4) :
    (v = 0 ↔ ‖v_tilde‖ < τ / 2) ∧ (‖v_tilde‖ < τ / 2 ↔ ‖v_tilde‖ ^ 2 < (τ / 2) ^ 2) := by
  constructor
  · constructor
    · intro hv
      subst hv
      rw [sub_zero] at herr
      linarith
    · intro hlt
      rcases hgap with rfl | hgt
      · rfl
      · exfalso
        have htri : ‖v‖ ≤ ‖v - v_tilde‖ + ‖v_tilde‖ := by
          have := norm_add_le (v - v_tilde) v_tilde
          simpa using this
        rw [norm_sub_rev] at htri
        linarith
  · constructor
    · intro hlt
      nlinarith [norm_nonneg v_tilde]
    · intro hsq
      nlinarith [norm_nonneg v_tilde]

private lemma ideal_span_filter {R : Type*} [CommRing R] (I : Ideal R) (G Cset : Set R)
    (hGC : G ⊆ Cset) (hspan : Ideal.span G = I) :
    Ideal.span {P ∈ Cset | P ∈ I} = I := by
  apply le_antisymm
  · exact Ideal.span_le.mpr fun _ hP => hP.2
  · rw [← hspan]
    exact Ideal.span_mono fun P hP => ⟨hGC hP, Ideal.subset_span hP⟩

end KZDec.Proofs.C17

namespace KZDec.Proofs

theorem c17_proof :
    (∀ (Bsep C : ℕ), 2 ≤ Bsep → 1 ≤ C →
      0 < (3 : ℝ) ^ (-(Bsep ^ C : ℤ)) ∧
      (3 : ℝ) ^ (-(Bsep ^ C : ℤ)) < Real.exp (-((Bsep : ℝ) ^ C))) ∧
    (∀ (τ : ℝ) (v v_tilde : ℂ), 0 < τ → (v = 0 ∨ τ < ‖v‖) → ‖v_tilde - v‖ < τ / 4 →
      (v = 0 ↔ ‖v_tilde‖ < τ / 2) ∧ (‖v_tilde‖ < τ / 2 ↔ ‖v_tilde‖ ^ 2 < (τ / 2) ^ 2)) ∧
    (∀ (R : Type*) [CommRing R] (I : Ideal R) (G Cset : Set R),
      G ⊆ Cset → Ideal.span G = I → Ideal.span {P ∈ Cset | P ∈ I} = I) :=
  ⟨KZDec.Proofs.C17.rational_moat_lt_exp,
   KZDec.Proofs.C17.triangle_zero_test,
   fun _ _ I G Cset hGC hspan => KZDec.Proofs.C17.ideal_span_filter I G Cset hGC hspan⟩

end KZDec.Proofs
