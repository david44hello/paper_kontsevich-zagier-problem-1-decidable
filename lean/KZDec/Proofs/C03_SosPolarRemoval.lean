-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import KZDec.Defs.Basic

@[expose] public section

open scoped BigOperators

namespace KZDec.Proofs

private lemma sosNormSq_isHomogeneous (N : ℕ) :
    (sosNormSq N).IsHomogeneous 2 := by
  unfold sosNormSq
  refine MvPolynomial.IsHomogeneous.sum Finset.univ _ 2 (fun ν _ => ?_)
  simpa using (MvPolynomial.isHomogeneous_X ℝ ν).pow 2

theorem c03_proof :
    ∀ (N k M : ℕ) (g : Fin k → MvPolynomial (Fin (N + 1)) ℝ) (d : Fin k → ℕ),
      (∀ a, (g a).IsHomogeneous (d a)) → (∀ a, d a ≤ M) →
      (sosPolarRemovalPoly g d M).IsHomogeneous (2 * M) ∧
      (∀ z : Fin (N + 1) → ℝ, z ≠ 0 →
        (MvPolynomial.eval z (sosPolarRemovalPoly g d M) = 0 ↔
          ∀ a, MvPolynomial.eval z (g a) = 0)) ∧
      (∀ (R : Type*) [CommRing R] [Algebra ℝ R] (z : Fin (N + 1) → R),
        (∀ a, MvPolynomial.aeval z (g a) = 0) →
          MvPolynomial.aeval z (sosPolarRemovalPoly g d M) = 0) := by
  intro N k M g d hhom hd
  refine ⟨?_, ?_, ?_⟩
  · unfold sosPolarRemovalPoly
    refine MvPolynomial.IsHomogeneous.sum Finset.univ _ (2 * M) (fun a _ => ?_)
    have h1 : ((g a) ^ 2).IsHomogeneous (d a * 2) := (hhom a).pow 2
    have h2 : ((sosNormSq N) ^ (M - d a)).IsHomogeneous (2 * (M - d a)) :=
      (sosNormSq_isHomogeneous N).pow (M - d a)
    have hdeg : d a * 2 + 2 * (M - d a) = 2 * M := by
      have := hd a
      omega
    rw [← hdeg]
    exact h1.mul h2
  · intro z hz
    have hnorm_pos : 0 < MvPolynomial.eval z (sosNormSq N) := by
      have hex : ∃ ν : Fin (N + 1), z ν ≠ 0 := by
        by_contra hall
        push Not at hall
        exact hz (funext hall)
      rcases hex with ⟨ν₀, hν₀⟩
      unfold sosNormSq
      rw [map_sum]
      refine Finset.sum_pos' (fun ν _ => ?_) ⟨ν₀, Finset.mem_univ _, ?_⟩
      · simp [sq_nonneg]
      · simp [sq_pos_iff, hν₀]
    unfold sosPolarRemovalPoly
    rw [map_sum]
    have hnonneg : ∀ a ∈ (Finset.univ : Finset (Fin k)),
        0 ≤ MvPolynomial.eval z ((g a) ^ 2 * (sosNormSq N) ^ (M - d a)) := by
      intro a _
      rw [map_mul, map_pow, map_pow]
      exact mul_nonneg (sq_nonneg _) (pow_nonneg (le_of_lt hnorm_pos) _)
    rw [Finset.sum_eq_zero_iff_of_nonneg hnonneg]
    constructor
    · intro h a
      have ha := h a (Finset.mem_univ a)
      rw [map_mul, map_pow, map_pow] at ha
      have hpow_ne : MvPolynomial.eval z (sosNormSq N) ^ (M - d a) ≠ 0 :=
        pow_ne_zero _ (ne_of_gt hnorm_pos)
      have hsq : (MvPolynomial.eval z (g a)) ^ 2 = 0 :=
        (mul_eq_zero.mp ha).resolve_right hpow_ne
      exact sq_eq_zero_iff.mp hsq
    · intro h a _
      rw [map_mul, map_pow, map_pow, h a]
      simp
  · intro R _ _ z hz
    unfold sosPolarRemovalPoly
    rw [map_sum]
    refine Finset.sum_eq_zero (fun a _ => ?_)
    rw [map_mul, map_pow, map_pow, hz a]
    simp

end KZDec.Proofs
