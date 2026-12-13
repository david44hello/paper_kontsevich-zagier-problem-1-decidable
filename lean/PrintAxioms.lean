-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import RegistrySolution
public import KZDec
public import KZDec.Proofs.PeriodTheory

-- Compared theorem
#check @KZDecRegistry.recover_period_relation_basis
#print axioms KZDecRegistry.recover_period_relation_basis

-- Supporting results
#check @KZDecRegistry.computable_period_theory
#print axioms KZDecRegistry.computable_period_theory

#print axioms KZDec.c01_hypograph_tonelli_reduction
#print axioms KZDec.c02_orthant_convergence_criterion
#print axioms KZDec.c03_sos_polar_removal
#print axioms KZDec.c04_circle_collapse_jacobian_and_codim
#print axioms KZDec.c05_circle_fiber_integral_and_thm1_1
#print axioms KZDec.c06_cech_stage_splitting_and_idempotents
#print axioms KZDec.c07_prop3_1_general_pair_pg_presentation
#print axioms KZDec.c08_level_bound_and_hodge_orth_complement
#print axioms KZDec.c09_prop4_3_finite_record_and_setting_R
#print axioms KZDec.c10_nilpotent_log_exp_and_lem5_1
#print axioms KZDec.c11_torsor_translation_and_thm5_2_thm1_5
#print axioms KZDec.c12_konig_binary_tree_and_elim_ideal
#print axioms KZDec.c13_monomial_count_and_pullback_height
#print axioms KZDec.c14_thm5_4_thm1_3_format_uniform_bounds
#print axioms KZDec.c15_complex_to_real_expansion_and_2C
#print axioms KZDec.c16_northcott_landau_superset_bounds
#print axioms KZDec.c17_rational_moat_and_ideal_assembly
#print axioms KZDec.c18_thm7_3_thm1_2_groebner_algorithm
#print axioms KZDec.c19_strict_ordering_and_sign_refinement
#print axioms KZDec.c20_algebraicity_trdeg_and_field_membership
#print axioms KZDec.c21_thm7_4_thm1_4_first_order_decidability
#print axioms KZDec.c22_nonvacuity_all_packages
