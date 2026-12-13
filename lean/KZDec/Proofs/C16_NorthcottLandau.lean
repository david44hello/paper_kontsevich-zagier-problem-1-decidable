-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import KZDec.Defs.Basic
import Mathlib.Analysis.Complex.ExponentialBounds

/-!
# C16: Effective Northcott–Landau Superset Inequalities (§7.2, Lemma 7.2)
-/

@[expose] public section

open scoped BigOperators

namespace KZDec.Proofs.C16

private lemma exp_one_lt_three : Real.exp 1 < 3 := by
  have h := Real.exp_one_lt_d9
  linarith

private lemma northcott_landau_bounds (d d0 H0 : ℕ) (hd : 1 ≤ d) (hdd0 : d ≤ d0) (hH0 : 1 ≤ H0) :
    (∀ j ≤ d,
      (Nat.choose d j : ℝ) * Real.exp ((d0 : ℝ) * (H0 : ℝ)) <
        (2 : ℝ) ^ d0 * (3 : ℝ) ^ (d0 * H0)) ∧
    (1 / (d : ℝ)) * Real.log (((d0 : ℝ) + 1) * (2 : ℝ) ^ d0 * (3 : ℝ) ^ (d0 * H0)) <
      (2 * d0 * H0 + 2 * d0 : ℝ) := by
  have hd0_pos : 1 ≤ d0 := le_trans hd hdd0
  have hd0H0_pos : 1 ≤ d0 * H0 := Nat.mul_pos hd0_pos hH0
  constructor
  · intro j hj
    have hch_nat : Nat.choose d j ≤ 2 ^ d0 := by
      calc
        Nat.choose d j ≤ ∑ i ∈ Finset.range (d + 1), Nat.choose d i :=
          Finset.single_le_sum (fun _ _ => Nat.zero_le _)
            (Finset.mem_range.mpr (Nat.lt_succ_of_le hj))
        _ = 2 ^ d := Nat.sum_range_choose d
        _ ≤ 2 ^ d0 := Nat.pow_le_pow_right (by norm_num) hdd0
    have hch : (Nat.choose d j : ℝ) ≤ (2 : ℝ) ^ d0 := by exact_mod_cast hch_nat
    have hexp_eq : Real.exp ((d0 : ℝ) * (H0 : ℝ)) = (Real.exp 1) ^ (d0 * H0) := by
      rw [← Nat.cast_mul, ← Real.exp_nat_mul, mul_one]
    have hexp_lt : Real.exp ((d0 : ℝ) * (H0 : ℝ)) < (3 : ℝ) ^ (d0 * H0) := by
      rw [hexp_eq]
      exact pow_lt_pow_left₀ exp_one_lt_three (Real.exp_pos 1).le (by omega)
    calc
      (Nat.choose d j : ℝ) * Real.exp ((d0 : ℝ) * (H0 : ℝ))
          ≤ (2 : ℝ) ^ d0 * Real.exp ((d0 : ℝ) * (H0 : ℝ)) :=
        mul_le_mul_of_nonneg_right hch (Real.exp_pos _).le
      _ < (2 : ℝ) ^ d0 * (3 : ℝ) ^ (d0 * H0) :=
        mul_lt_mul_of_pos_left hexp_lt (by positivity)
  · have hd_real : (1 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd
    have hd0_real : (0 : ℝ) < (d0 : ℝ) := by exact_mod_cast hd0_pos
    have hd0H0_real : (0 : ℝ) < ((d0 * H0 : ℕ) : ℝ) := by exact_mod_cast hd0H0_pos
    have harg_ge1 : (1 : ℝ) ≤ ((d0 : ℝ) + 1) * (2 : ℝ) ^ d0 * (3 : ℝ) ^ (d0 * H0) := by
      have h1 : (1 : ℝ) ≤ (d0 : ℝ) + 1 := by linarith
      have h2 : (1 : ℝ) ≤ (2 : ℝ) ^ d0 := one_le_pow₀ (by norm_num)
      have h3 : (1 : ℝ) ≤ (3 : ℝ) ^ (d0 * H0) := one_le_pow₀ (by norm_num)
      nlinarith [mul_le_mul h1 h2 (by norm_num) (by linarith)]
    have hlog_nonneg : 0 ≤ Real.log (((d0 : ℝ) + 1) * (2 : ℝ) ^ d0 * (3 : ℝ) ^ (d0 * H0)) :=
      Real.log_nonneg harg_ge1
    have hinv_le1 : 1 / (d : ℝ) ≤ 1 := by
      rw [div_le_one (by linarith)]
      exact hd_real
    have hlog_split :
        Real.log (((d0 : ℝ) + 1) * (2 : ℝ) ^ d0 * (3 : ℝ) ^ (d0 * H0)) =
          Real.log ((d0 : ℝ) + 1) + (d0 : ℝ) * Real.log 2 +
            ((d0 * H0 : ℕ) : ℝ) * Real.log 3 := by
      rw [Real.log_mul (by positivity) (by positivity),
          Real.log_mul (by positivity) (by positivity),
          Real.log_pow, Real.log_pow]
    have hlog_d0 : Real.log ((d0 : ℝ) + 1) ≤ (d0 : ℝ) := by
      have h := Real.log_le_sub_one_of_pos (by linarith : (0 : ℝ) < (d0 : ℝ) + 1)
      linarith
    have hlog2 : Real.log 2 < 1 := by
      rw [Real.log_lt_iff_lt_exp (by norm_num)]
      have h := Real.add_one_lt_exp (by norm_num : (1 : ℝ) ≠ 0)
      linarith
    have hlog3 : Real.log 3 < 2 := by
      rw [Real.log_lt_iff_lt_exp (by norm_num)]
      have h := Real.add_one_lt_exp (by norm_num : (2 : ℝ) ≠ 0)
      linarith
    have hbound :
        Real.log (((d0 : ℝ) + 1) * (2 : ℝ) ^ d0 * (3 : ℝ) ^ (d0 * H0)) <
          (2 * d0 * H0 + 2 * d0 : ℝ) := by
      rw [hlog_split]
      have h2' : (d0 : ℝ) * Real.log 2 < (d0 : ℝ) * 1 :=
        mul_lt_mul_of_pos_left hlog2 hd0_real
      have h3' : ((d0 * H0 : ℕ) : ℝ) * Real.log 3 < ((d0 * H0 : ℕ) : ℝ) * 2 :=
        mul_lt_mul_of_pos_left hlog3 hd0H0_real
      push_cast at h3' ⊢
      linarith
    calc
      (1 / (d : ℝ)) * Real.log (((d0 : ℝ) + 1) * (2 : ℝ) ^ d0 * (3 : ℝ) ^ (d0 * H0))
          ≤ 1 * Real.log (((d0 : ℝ) + 1) * (2 : ℝ) ^ d0 * (3 : ℝ) ^ (d0 * H0)) :=
        mul_le_mul_of_nonneg_right hinv_le1 hlog_nonneg
      _ = Real.log (((d0 : ℝ) + 1) * (2 : ℝ) ^ d0 * (3 : ℝ) ^ (d0 * H0)) := one_mul _
      _ < (2 * d0 * H0 + 2 * d0 : ℝ) := hbound

end KZDec.Proofs.C16

namespace KZDec.Proofs

theorem c16_proof :
    ∀ (d d0 H0 : ℕ), 1 ≤ d → d ≤ d0 → 1 ≤ H0 →
      (∀ j ≤ d,
        (Nat.choose d j : ℝ) * Real.exp ((d0 : ℝ) * (H0 : ℝ)) <
          (2 : ℝ) ^ d0 * (3 : ℝ) ^ (d0 * H0)) ∧
      (1 / (d : ℝ)) * Real.log (((d0 : ℝ) + 1) * (2 : ℝ) ^ d0 * (3 : ℝ) ^ (d0 * H0)) <
        (2 * d0 * H0 + 2 * d0 : ℝ) :=
  KZDec.Proofs.C16.northcott_landau_bounds

end KZDec.Proofs
