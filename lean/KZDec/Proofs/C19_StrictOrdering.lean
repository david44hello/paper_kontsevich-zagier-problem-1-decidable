-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import KZDec.Defs.Basic

/-!
# C19: Certified Rational Difference Test, Strict Ordering, and Sign Refinement (§7.4, §8.2(2))
-/

@[expose] public section

namespace KZDec.Proofs.C19

private lemma strict_order_from_gap (a b : ℝ) (a_tilde b_tilde : ℚ) (N : ℕ)
    (ha : |a - (a_tilde : ℝ)| < (2 : ℝ) ^ (-(N : ℤ)))
    (hb : |b - (b_tilde : ℝ)| < (2 : ℝ) ^ (-(N : ℤ)))
    (hgap : (2 : ℚ) ^ (1 - (N : ℤ)) < |a_tilde - b_tilde|) :
    (a < b ↔ a_tilde < b_tilde) ∧ (b < a ↔ b_tilde < a_tilde) ∧ a ≠ b := by
  have hgapR : (2 : ℝ) ^ (1 - (N : ℤ)) < |(a_tilde : ℝ) - (b_tilde : ℝ)| := by
    have h := (Rat.cast_lt (K := ℝ)).mpr hgap
    simpa only [Rat.cast_abs, Rat.cast_sub, Rat.cast_zpow, Rat.cast_ofNat] using h
  have hpow : (2 : ℝ) ^ (1 - (N : ℤ)) = 2 * (2 : ℝ) ^ (-(N : ℤ)) := by
    rw [sub_eq_add_neg, zpow_add₀ (by norm_num : (2 : ℝ) ≠ 0), zpow_one]
  rw [hpow] at hgapR
  have ha' := abs_lt.mp ha
  have hb' := abs_lt.mp hb
  have hne_tilde : a_tilde ≠ b_tilde := by
    intro heq
    subst heq
    rw [sub_self, abs_zero] at hgap
    exact not_lt.mpr (zpow_pos (by norm_num : (0 : ℚ) < 2) _).le hgap
  rcases lt_or_gt_of_ne hne_tilde with hlt | hgt
  · have hltR : (a_tilde : ℝ) < (b_tilde : ℝ) := Rat.cast_lt.mpr hlt
    rw [abs_of_neg (sub_neg.mpr hltR)] at hgapR
    have hab : a < b := by linarith
    refine ⟨⟨fun _ => hlt, fun _ => hab⟩,
      ⟨fun hba => (lt_asymm hab hba).elim, fun hba => (lt_asymm hlt hba).elim⟩,
      ne_of_lt hab⟩
  · have hgtR : (b_tilde : ℝ) < (a_tilde : ℝ) := Rat.cast_lt.mpr hgt
    rw [abs_of_pos (sub_pos.mpr hgtR)] at hgapR
    have hba : b < a := by linarith
    refine ⟨⟨fun hab => (lt_asymm hba hab).elim, fun hab => (lt_asymm hgt hab).elim⟩,
      ⟨fun _ => hgt, fun _ => hba⟩,
      ne_of_gt hba⟩

private lemma gap_from_distinct (a b : ℝ) (_hab : a ≠ b) (N : ℕ)
    (hN : (2 : ℝ) ^ (2 - (N : ℤ)) < |a - b|)
    (a_tilde b_tilde : ℚ)
    (ha : |a - (a_tilde : ℝ)| < (2 : ℝ) ^ (-(N : ℤ)))
    (hb : |b - (b_tilde : ℝ)| < (2 : ℝ) ^ (-(N : ℤ))) :
    (2 : ℚ) ^ (1 - (N : ℤ)) < |a_tilde - b_tilde| := by
  have hpow2 : (2 : ℝ) ^ (2 - (N : ℤ)) = 4 * (2 : ℝ) ^ (-(N : ℤ)) := by
    rw [sub_eq_add_neg, zpow_add₀ (by norm_num : (2 : ℝ) ≠ 0)]
    norm_num
  have hpow1 : (2 : ℝ) ^ (1 - (N : ℤ)) = 2 * (2 : ℝ) ^ (-(N : ℤ)) := by
    rw [sub_eq_add_neg, zpow_add₀ (by norm_num : (2 : ℝ) ≠ 0), zpow_one]
  have htri : |a - b| ≤ |a - (a_tilde : ℝ)| + |(a_tilde : ℝ) - (b_tilde : ℝ)| +
      |(b_tilde : ℝ) - b| := by
    calc
      |a - b| = |(a - (a_tilde : ℝ)) + ((a_tilde : ℝ) - (b_tilde : ℝ)) + ((b_tilde : ℝ) - b)| := by
        ring_nf
      _ ≤ |(a - (a_tilde : ℝ)) + ((a_tilde : ℝ) - (b_tilde : ℝ))| + |(b_tilde : ℝ) - b| :=
        abs_add_le _ _
      _ ≤ |a - (a_tilde : ℝ)| + |(a_tilde : ℝ) - (b_tilde : ℝ)| + |(b_tilde : ℝ) - b| := by
        linarith [abs_add_le (a - (a_tilde : ℝ)) ((a_tilde : ℝ) - (b_tilde : ℝ))]
  rw [abs_sub_comm (b_tilde : ℝ) b] at htri
  have hgapR : (2 : ℝ) ^ (1 - (N : ℤ)) < |(a_tilde : ℝ) - (b_tilde : ℝ)| := by
    linarith
  have hcast : (((2 : ℚ) ^ (1 - (N : ℤ)) : ℚ) : ℝ) < ((|a_tilde - b_tilde| : ℚ) : ℝ) := by
    simpa only [Rat.cast_abs, Rat.cast_sub, Rat.cast_zpow, Rat.cast_ofNat] using hgapR
  exact Rat.cast_lt.mp hcast

end KZDec.Proofs.C19

namespace KZDec.Proofs

theorem c19_proof :
    (∀ (a b : ℝ) (a_tilde b_tilde : ℚ) (N : ℕ),
      |a - (a_tilde : ℝ)| < (2 : ℝ) ^ (-(N : ℤ)) →
      |b - (b_tilde : ℝ)| < (2 : ℝ) ^ (-(N : ℤ)) →
      (2 : ℚ) ^ (1 - (N : ℤ)) < |a_tilde - b_tilde| →
      (a < b ↔ a_tilde < b_tilde) ∧ (b < a ↔ b_tilde < a_tilde) ∧ a ≠ b) ∧
    (∀ (a b : ℝ), a ≠ b → ∀ (N : ℕ), (2 : ℝ) ^ (2 - (N : ℤ)) < |a - b| →
      ∀ (a_tilde b_tilde : ℚ),
        |a - (a_tilde : ℝ)| < (2 : ℝ) ^ (-(N : ℤ)) →
        |b - (b_tilde : ℝ)| < (2 : ℝ) ^ (-(N : ℤ)) →
        (2 : ℚ) ^ (1 - (N : ℤ)) < |a_tilde - b_tilde|) ∧
    (∀ (v lo hi : ℝ), lo ≤ v → v ≤ hi →
      (0 < lo → 0 < v) ∧ (hi < 0 → v < 0) ∧ (v ≠ 0 → hi - lo < |v| → 0 < lo ∨ hi < 0)) := by
  refine ⟨KZDec.Proofs.C19.strict_order_from_gap,
          KZDec.Proofs.C19.gap_from_distinct, ?_⟩
  intro v lo hi hlo hhi
  refine ⟨fun h => lt_of_lt_of_le h hlo, fun h => lt_of_le_of_lt hhi h, ?_⟩
  intro hv hwidth
  rcases lt_or_gt_of_ne hv with hneg | hpos
  · rw [abs_of_neg hneg] at hwidth
    right; linarith
  · rw [abs_of_pos hpos] at hwidth
    left; linarith

end KZDec.Proofs
