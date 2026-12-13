-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import KZDec.Defs.Basic

/-!
# C13: Monomial Count and Pulled-Back Polynomial Height Bound (§5.4)
-/

@[expose] public section

open scoped BigOperators

namespace KZDec.Proofs.C13

private lemma hockey_stick (m : ℕ) :
    ∀ D : ℕ, Nat.choose (D + m + 1) (m + 1) = ∑ k ∈ Finset.range (D + 1), Nat.choose (k + m) m
  | 0 => by simp
  | D + 1 => by
    rw [Finset.sum_range_succ, ← hockey_stick m D]
    have h1 : D + 1 + m + 1 = (D + m + 1) + 1 := by omega
    have h2 : D + 1 + m = D + m + 1 := by omega
    rw [h1, h2, Nat.choose_succ_succ, add_comm]

private lemma choose_add_le_pow : ∀ (m D : ℕ), Nat.choose (D + m) m ≤ (D + 1) ^ m
  | 0, D => by simp
  | m + 1, D => by
    have h1 : D + (m + 1) = D + m + 1 := by omega
    rw [h1, hockey_stick m D]
    calc
      ∑ k ∈ Finset.range (D + 1), Nat.choose (k + m) m
          ≤ ∑ _k ∈ Finset.range (D + 1), (D + 1) ^ m := by
            refine Finset.sum_le_sum fun k hk => ?_
            have hkD : k ≤ D := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
            exact (choose_add_le_pow m k).trans
              (Nat.pow_le_pow_left (Nat.add_le_add_right hkD 1) m)
      _ = (D + 1) * (D + 1) ^ m := by simp
      _ = (D + 1) ^ (m + 1) := by rw [pow_succ']

private lemma pullback_height_bound (m D L : ℕ) (B H s : ℝ)
    (hDB : (D : ℝ) ≤ B) (hL : 1 ≤ L) (hs1 : 1 ≤ s) (hsB : s ≤ (B + 1) ^ m) (hH : 0 ≤ H) :
    s * H + (D : ℝ) * (m : ℝ) * (L : ℝ) * H + Real.log s + (D : ℝ) * Real.log (L : ℝ) ≤
      (B + 1) ^ m * H + B * (m : ℝ) * (L : ℝ) * H + (m : ℝ) * (B + 1) + B * (L : ℝ) := by
  have hB0 : 0 ≤ B := le_trans (Nat.cast_nonneg D) hDB
  have hB1 : 0 < B + 1 := by linarith
  have hL1 : (1 : ℝ) ≤ (L : ℝ) := by exact_mod_cast hL
  have hLpos : (0 : ℝ) < (L : ℝ) := by linarith
  have h1 : s * H ≤ (B + 1) ^ m * H := mul_le_mul_of_nonneg_right hsB hH
  have h2 : (D : ℝ) * (m : ℝ) * (L : ℝ) * H ≤ B * (m : ℝ) * (L : ℝ) * H := by
    have hmlh : 0 ≤ (m : ℝ) * (L : ℝ) * H := by positivity
    nlinarith
  have h3 : Real.log s ≤ (m : ℝ) * (B + 1) := by
    have hlog_le : Real.log s ≤ Real.log ((B + 1) ^ m) :=
      Real.log_le_log (by linarith) hsB
    rw [Real.log_pow] at hlog_le
    have hlogB1 : Real.log (B + 1) ≤ B + 1 :=
      (Real.log_le_sub_one_of_pos hB1).trans (by linarith)
    exact hlog_le.trans (mul_le_mul_of_nonneg_left hlogB1 (Nat.cast_nonneg m))
  have h4 : (D : ℝ) * Real.log (L : ℝ) ≤ B * (L : ℝ) := by
    have hlogL0 : 0 ≤ Real.log (L : ℝ) := Real.log_nonneg hL1
    have hlogLL : Real.log (L : ℝ) ≤ (L : ℝ) :=
      (Real.log_le_sub_one_of_pos hLpos).trans (by linarith)
    calc
      (D : ℝ) * Real.log (L : ℝ) ≤ B * Real.log (L : ℝ) :=
        mul_le_mul_of_nonneg_right hDB hlogL0
      _ ≤ B * (L : ℝ) := mul_le_mul_of_nonneg_left hlogLL hB0
  linarith

end KZDec.Proofs.C13

namespace KZDec.Proofs

theorem c13_proof :
    (∀ D m : ℕ, Nat.choose (D + m) m ≤ (D + 1) ^ m) ∧
    (∀ (m D L : ℕ) (B H s : ℝ),
      (D : ℝ) ≤ B → 1 ≤ L → 1 ≤ s → s ≤ (B + 1) ^ m → 0 ≤ H →
      s * H + (D : ℝ) * (m : ℝ) * (L : ℝ) * H + Real.log s + (D : ℝ) * Real.log (L : ℝ) ≤
        (B + 1) ^ m * H + B * (m : ℝ) * (L : ℝ) * H + (m : ℝ) * (B + 1) + B * (L : ℝ)) :=
  ⟨fun D m => KZDec.Proofs.C13.choose_add_le_pow m D,
   KZDec.Proofs.C13.pullback_height_bound⟩

end KZDec.Proofs
