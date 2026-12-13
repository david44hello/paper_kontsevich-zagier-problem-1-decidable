-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import KZDec.Defs.Basic

/-!
# C22: Simultaneous Non-Vacuity Witnesses for All Interface Structures in `KZDec.Defs.Basic`
-/

@[expose] public section

namespace KZDec.Proofs.C22

private lemma span_X_sub_one_eq_ker :
    Ideal.span ({MvPolynomial.X (0 : Fin 1) - 1} : Set (MvPolynomial (Fin 1) ℚ)) =
      RingHom.ker (MvPolynomial.aeval (fun _ : Fin 1 => (1 : ℂ))) := by
  apply le_antisymm
  · rw [Ideal.span_le]
    rintro _ rfl
    rw [SetLike.mem_coe, RingHom.mem_ker, map_sub, MvPolynomial.aeval_X, map_one, sub_self]
  · intro P hP
    rw [RingHom.mem_ker] at hP
    let toPoly : MvPolynomial (Fin 1) ℚ →ₐ[ℚ] Polynomial ℚ :=
      MvPolynomial.aeval (fun _ : Fin 1 => Polynomial.X)
    let fromPoly : Polynomial ℚ →ₐ[ℚ] MvPolynomial (Fin 1) ℚ :=
      Polynomial.aeval (MvPolynomial.X (0 : Fin 1))
    have hcomp : fromPoly.comp toPoly = AlgHom.id ℚ _ := by
      apply MvPolynomial.algHom_ext
      intro j
      fin_cases j
      simp [toPoly, fromPoly]
    have heval_comm :
        (Polynomial.aeval (1 : ℂ)).comp toPoly = MvPolynomial.aeval (fun _ : Fin 1 => (1 : ℂ)) := by
      apply MvPolynomial.algHom_ext
      intro j
      fin_cases j
      simp [toPoly]
    have hrootC : Polynomial.aeval (1 : ℂ) (toPoly P) = 0 := by
      have := congrArg (fun f => f P) heval_comm
      simpa [hP] using this
    have hrootQ : Polynomial.IsRoot (toPoly P) (1 : ℚ) := by
      rw [Polynomial.IsRoot.def]
      have hmap : algebraMap ℚ ℂ (Polynomial.eval 1 (toPoly P)) = 0 := by
        simpa [Polynomial.aeval_def, Polynomial.eval₂_at_apply] using hrootC
      exact (algebraMap ℚ ℂ).injective (by simpa using hmap)
    obtain ⟨r, hr⟩ := Polynomial.dvd_iff_isRoot.mpr hrootQ
    have hPeq : P = (MvPolynomial.X 0 - 1) * fromPoly r := by
      have h1 : fromPoly (toPoly P) = P := by
        simpa using congrArg (fun f => f P) hcomp
      rw [← h1, hr, map_mul, map_sub, Polynomial.aeval_X, map_one, map_one]
    rw [Ideal.mem_span_singleton]
    exact ⟨fromPoly r, hPeq⟩

private noncomputable def witnessGroebnerData : GroebnerAlgorithmData ℚ 1 where
  p := fun _ => (1 : ℂ)
  B0 := 2
  C := 1
  h_B0 := le_rfl
  h_C := le_rfl
  d0 := 2
  H0 := 2
  H1 := 12
  Bsep := 12
  h_d0 := by norm_num
  h_H0 := by norm_num
  h_H1 := by norm_num
  h_Bsep := by norm_num
  superset := {MvPolynomial.X 0 - 1, MvPolynomial.X 0}
  trueBasis := {MvPolynomial.X 0 - 1}
  approxEval := fun P => MvPolynomial.aeval (fun _ : Fin 1 => (1 : ℂ)) P
  h_basis_generates := by
    simpa only [Finset.coe_singleton] using span_X_sub_one_eq_ker
  h_basis_subset := by
    intro P hP
    simp only [Finset.mem_singleton] at hP
    subst hP
    simp
  h_transc_gap := by
    intro P hP
    simp only [Finset.mem_insert, Finset.mem_singleton] at hP
    rcases hP with rfl | rfl
    · left
      simp
    · right
      simp only [MvPolynomial.aeval_X, norm_one]
      rw [Real.exp_le_one_iff]
      norm_num
  h_approx_err := by
    intro P _
    rw [sub_self, norm_zero]
    have hpos : (0 : ℝ) < (3 : ℝ) ^ (-(12 ^ 1 : ℤ)) := zpow_pos (by norm_num) _
    linarith

end KZDec.Proofs.C22

namespace KZDec.Proofs

theorem c22_proof :
    Nonempty OrderedCechStageData ∧
    Nonempty (JointPGGeneratorSpec 1) ∧
    Nonempty (LogChartModeratenessData 1) ∧
    Nonempty TorsorDimensionData ∧
    Nonempty FormatUniformData ∧
    (∃ (D : GroebnerAlgorithmData ℚ 1) (P₀ P₁ : MvPolynomial (Fin 1) ℚ),
      P₀ ∈ D.superset ∧ P₁ ∈ D.superset ∧
      MvPolynomial.aeval D.p P₀ = 0 ∧ MvPolynomial.aeval D.p P₁ ≠ 0) ∧
    Nonempty (FirstOrderPeriodData 1) := by
  refine ⟨⟨⟨0, 0, 0, fun b j => b - j, fun _ _ => rfl⟩⟩,
          ⟨⟨fun _ => 0, fun _ => 0, ⊥⟩⟩,
          ⟨{ totalRank := 1
             h_rank_pos := le_rfl
             z := fun _ => 1
             d := fun _ => 0
             h := fun _ => 0
             arg := fun _ => 0
             R0 := 1
             A0 := 0
             M0 := 1
             h_d_nonneg := fun _ => le_rfl
             h_h_nonneg := fun _ => le_rfl
             h_R0 := le_rfl
             h_A0 := le_rfl
             h_M0 := le_rfl
             h_prod_lower := fun _ => by simp
             h_upper := fun _ => by simp
             h_arg := fun _ => by simp }⟩,
          ⟨⟨0, 0, 0, 0, 0, 0, 0, rfl, rfl, le_rfl, le_rfl, rfl, le_rfl, le_rfl⟩⟩,
          ⟨{ numStrata := 1
             h_nonempty := Nat.zero_lt_one
             Input := PUnit
             Poly := PUnit
             stratum := fun _ => 0
             stratumExp := fun _ => 1
             h_stratum_pos := fun _ => le_rfl
             B0 := fun _ => 2
             h_B0 := fun _ => le_rfl
             basisDeg := fun _ => 0
             basisFieldDeg := fun _ => 1
             basisHeight := fun _ => 0
             Bjoint := fun _ _ => 2
             h_Bjoint := fun _ _ => le_rfl
             evalVal := fun _ _ => 1
             h_stratum_deg := fun _ => Nat.zero_le 1
             h_stratum_field := fun _ => by norm_num
             h_stratum_height := fun _ => by norm_num
             h_stratum_sep := fun _ _ _ => by
               rw [norm_one, Real.exp_le_one_iff]
               norm_num }⟩,
          ⟨KZDec.Proofs.C22.witnessGroebnerData,
           MvPolynomial.X 0 - 1, MvPolynomial.X 0,
           by simp [KZDec.Proofs.C22.witnessGroebnerData],
           by simp [KZDec.Proofs.C22.witnessGroebnerData],
           by simp [KZDec.Proofs.C22.witnessGroebnerData],
           by simp [KZDec.Proofs.C22.witnessGroebnerData]⟩,
          ⟨{ p := fun _ => 0
             Sentence := Bool
             holds := fun b => b = true
             tarskiQE := fun b => if b then .eq0 0 else .gt0 0
             isZero := fun P =>
               letI := Classical.dec (MvPolynomial.aeval (fun _ : Fin 1 => (0 : ℝ)) P = 0)
               decide (MvPolynomial.aeval (fun _ : Fin 1 => (0 : ℝ)) P = 0)
             isPos := fun P =>
               letI := Classical.dec (0 < MvPolynomial.aeval (fun _ : Fin 1 => (0 : ℝ)) P)
               decide (0 < MvPolynomial.aeval (fun _ : Fin 1 => (0 : ℝ)) P)
             h_qe_equiv := fun b => by
               cases b <;> simp [evalFormula]
             h_zero_oracle := fun P => by
               simp only [decide_eq_true_eq]
             h_pos_oracle := fun P _ => by
               simp only [decide_eq_true_eq] }⟩⟩

end KZDec.Proofs
