-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import KZDec.Defs.Basic
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Nat.Choose.Sum
import Mathlib.Analysis.Complex.ExponentialBounds

@[expose] public section

open scoped BigOperators

namespace KZDec.Proofs

private lemma commute_sum_right {A : Type*} [Ring A]
    {ι : Type*} (s : Finset ι) (a : A) (f : ι → A) (h : ∀ i ∈ s, Commute a (f i)) :
    Commute a (∑ i ∈ s, f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [Commute.zero_right]
  | insert x t hx ih =>
    rw [Finset.sum_insert hx]
    exact (h x (Finset.mem_insert_self x t)).add_right
      (ih (fun i hi => h i (Finset.mem_insert_of_mem hi)))

private lemma nilpotent_comm_sum_pow {K : Type*} [CommRing K] (r : ℕ) (hr : 1 ≤ r) :
    ∀ (s : ℕ) (N : Fin s → Matrix (Fin r) (Fin r) K) (c : Fin s → K),
      (∀ j, (N j) ^ r = 0) → (∀ i j, Commute (N i) (N j)) →
      (∑ j : Fin s, c j • N j) ^ (s * (r - 1) + 1) = 0 := by
  intro s
  induction s with
  | zero =>
    intro N c _ _
    simp
  | succ s ih =>
    intro N c hnil hcomm
    rw [Fin.sum_univ_succ]
    set A : Matrix (Fin r) (Fin r) K := c 0 • N 0
    set B : Matrix (Fin r) (Fin r) K := ∑ j : Fin s, c j.succ • N j.succ
    have hA : A ^ r = 0 := by
      dsimp [A]
      rw [smul_pow, hnil 0, smul_zero]
    have hB : B ^ (s * (r - 1) + 1) = 0 :=
      ih (fun j : Fin s => N j.succ) (fun j : Fin s => c j.succ) (fun j => hnil j.succ)
        (fun i j => hcomm i.succ j.succ)
    have hAB : Commute A B := by
      dsimp [A, B]
      refine Commute.smul_left ?_ (c 0)
      refine commute_sum_right Finset.univ (N 0) (fun j : Fin s => c j.succ • N j.succ) (fun j _ => ?_)
      exact (hcomm 0 j.succ).smul_right (c j.succ)
    rw [hAB.add_pow]
    refine Finset.sum_eq_zero (fun k hk => ?_)
    have hk_le : k ≤ (s + 1) * (r - 1) + 1 := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
    by_cases hkr : r ≤ k
    · have hAk : A ^ k = 0 := by
        rw [← Nat.add_sub_of_le hkr, pow_add, hA, zero_mul]
      rw [hAk, zero_mul, zero_mul]
    · have hBk : B ^ ((s + 1) * (r - 1) + 1 - k) = 0 := by
        have hge : s * (r - 1) + 1 ≤ (s + 1) * (r - 1) + 1 - k := by
          have : (s + 1) * (r - 1) = s * (r - 1) + (r - 1) := by ring
          omega
        rw [← Nat.add_sub_of_le hge, pow_add, hB, zero_mul]
      rw [hBk, mul_zero, zero_mul]

theorem c10_proof :
    (∀ (K : Type*) [CommRing K] (s r : ℕ) (N : Fin s → Matrix (Fin r) (Fin r) K) (c : Fin s → K),
      1 ≤ r → (∀ j, (N j) ^ r = 0) → (∀ i j, Commute (N i) (N j)) →
      (∑ j : Fin s, c j • N j) ^ (s * (r - 1) + 1) = 0) ∧
    (∀ (s : ℕ) (D : LogChartModeratenessData s) (j : Fin s),
      0 < ‖D.z j‖ ∧
      |Real.log ‖D.z j‖| ≤ max (D.d j * D.h j) (Real.log D.R0) ∧
      ‖(Real.log ‖D.z j‖ : ℂ) + Complex.I * (D.arg j : ℂ)‖ ≤
        max (D.d j * D.h j) (Real.log D.R0) + D.A0) ∧
    (∀ (D : ℕ) (M0 BL : ℝ), 1 ≤ M0 → 0 ≤ BL →
      Real.log (M0 * ∑ k ∈ Finset.range (D + 1), BL ^ k / (Nat.factorial k : ℝ)) ≤
        Real.log M0 + BL) := by
  refine ⟨?_, ?_, ?_⟩
  · intro K _ s r N c hr hnil hcomm
    exact nilpotent_comm_sum_pow r hr s N c hnil hcomm
  · intro s D j
    have hz_pos : 0 < ‖D.z j‖ := lt_of_lt_of_le (Real.exp_pos _) (D.h_prod_lower j)
    have hlog_lo : -(D.d j * D.h j) ≤ Real.log ‖D.z j‖ := by
      have := Real.log_le_log (Real.exp_pos _) (D.h_prod_lower j)
      rwa [Real.log_exp] at this
    have hlog_hi : Real.log ‖D.z j‖ ≤ Real.log D.R0 :=
      Real.log_le_log hz_pos (D.h_upper j)
    have hlog_abs : |Real.log ‖D.z j‖| ≤ max (D.d j * D.h j) (Real.log D.R0) := by
      rw [abs_le]
      refine ⟨?_, le_trans hlog_hi (le_max_right _ _)⟩
      have h1 : -(max (D.d j * D.h j) (Real.log D.R0)) ≤ -(D.d j * D.h j) :=
        neg_le_neg (le_max_left _ _)
      exact le_trans h1 hlog_lo
    have hcomplex : ‖(Real.log ‖D.z j‖ : ℂ) + Complex.I * (D.arg j : ℂ)‖ ≤
        max (D.d j * D.h j) (Real.log D.R0) + D.A0 := by
      calc
        ‖(Real.log ‖D.z j‖ : ℂ) + Complex.I * (D.arg j : ℂ)‖
          ≤ ‖(Real.log ‖D.z j‖ : ℂ)‖ + ‖Complex.I * (D.arg j : ℂ)‖ := norm_add_le _ _
        _ = |Real.log ‖D.z j‖| + |D.arg j| := by
          rw [Complex.norm_real, norm_mul, Complex.norm_I, one_mul, Complex.norm_real]
          rfl
        _ ≤ max (D.d j * D.h j) (Real.log D.R0) + D.A0 := add_le_add hlog_abs (D.h_arg j)
    exact ⟨hz_pos, hlog_abs, hcomplex⟩
  · intro D M0 BL hM0 hBL
    have hsum_pos : 0 < ∑ k ∈ Finset.range (D + 1), BL ^ k / (Nat.factorial k : ℝ) := by
      refine Finset.sum_pos' (fun k _ => div_nonneg (pow_nonneg hBL _) (Nat.cast_nonneg _))
        ⟨0, Finset.mem_range.mpr (Nat.succ_pos D), by simp⟩
    have hsum_le : ∑ k ∈ Finset.range (D + 1), BL ^ k / (Nat.factorial k : ℝ) ≤ Real.exp BL :=
      Real.sum_le_exp_of_nonneg hBL (D + 1)
    have hM0_pos : 0 < M0 := lt_of_lt_of_le zero_lt_one hM0
    calc
      Real.log (M0 * ∑ k ∈ Finset.range (D + 1), BL ^ k / (Nat.factorial k : ℝ))
        ≤ Real.log (M0 * Real.exp BL) :=
          Real.log_le_log (mul_pos hM0_pos hsum_pos) (mul_le_mul_of_nonneg_left hsum_le (le_of_lt hM0_pos))
      _ = Real.log M0 + BL := by
        rw [Real.log_mul (ne_of_gt hM0_pos) (ne_of_gt (Real.exp_pos BL)), Real.log_exp]

end KZDec.Proofs
