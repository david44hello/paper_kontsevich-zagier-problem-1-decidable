-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import KZDec.Defs.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar

@[expose] public section

open scoped BigOperators
open MeasureTheory

namespace KZDec.Proofs

private lemma lintegral_Ioo_zpow_pos (δ : ℝ) (hδ : 0 < δ) (k : ℤ) :
    0 < ∫⁻ t in Set.Ioo (0 : ℝ) δ, ENNReal.ofReal (|t| ^ k) := by
  have hmeas : Measurable (fun t : ℝ => ENNReal.ofReal (|t| ^ k)) :=
    ENNReal.measurable_ofReal.comp (continuous_abs.measurable.pow_const k)
  rw [lintegral_pos_iff_support hmeas]
  have hsub : Set.Ioo (0 : ℝ) δ ⊆ Function.support (fun t : ℝ => ENNReal.ofReal (|t| ^ k)) := by
    intro t ht
    simp only [Function.mem_support, ne_eq, ENNReal.ofReal_eq_zero, not_le]
    exact zpow_pos (abs_pos.mpr (ne_of_gt ht.1)) k
  have hvol : 0 < (volume.restrict (Set.Ioo (0 : ℝ) δ)) (Set.Ioo (0 : ℝ) δ) := by
    rw [Measure.restrict_apply_self, Real.volume_Ioo, sub_zero]
    exact ENNReal.ofReal_pos.mpr hδ
  exact lt_of_lt_of_le hvol (measure_mono hsub)

private lemma lintegral_Ioo_zpow_lt_top_iff (δ : ℝ) (hδ : 0 < δ) (k : ℤ) :
    (∫⁻ t in Set.Ioo (0 : ℝ) δ, ENNReal.ofReal (|t| ^ k)) < ⊤ ↔ 0 ≤ k := by
  constructor
  · intro hlt
    by_contra hk
    push Not at hk
    have hk_le : k ≤ -1 := by omega
    set c : ℝ := min δ 1
    have hc_pos : 0 < c := lt_min hδ zero_lt_one
    have hc_le_δ : c ≤ δ := min_le_left δ 1
    have hc_le_one : c ≤ 1 := min_le_right δ 1
    have hinv_le : ∫⁻ t in Set.Ioo (0 : ℝ) c, ENNReal.ofReal t⁻¹ ≤
        ∫⁻ t in Set.Ioo (0 : ℝ) δ, ENNReal.ofReal (|t| ^ k) := by
      calc
        ∫⁻ t in Set.Ioo (0 : ℝ) c, ENNReal.ofReal t⁻¹
          ≤ ∫⁻ t in Set.Ioo (0 : ℝ) c, ENNReal.ofReal (|t| ^ k) := by
            refine setLIntegral_mono_ae
              (ENNReal.measurable_ofReal.comp (continuous_abs.measurable.pow_const k)).aemeasurable ?_
            exact Filter.Eventually.of_forall (fun t ht => by
              apply ENNReal.ofReal_le_ofReal
              have ht_pos : 0 < t := ht.1
              have ht_le_one : t ≤ 1 := le_trans (le_of_lt ht.2) hc_le_one
              rw [abs_of_pos ht_pos, ← zpow_neg_one t]
              exact zpow_le_zpow_right_of_le_one₀ ht_pos ht_le_one hk_le)
        _ ≤ ∫⁻ t in Set.Ioo (0 : ℝ) δ, ENNReal.ofReal (|t| ^ k) :=
            lintegral_mono_set (Set.Ioo_subset_Ioo_right hc_le_δ)
    have hinv_lt : ∫⁻ t in Set.Ioo (0 : ℝ) c, ENNReal.ofReal t⁻¹ < ⊤ :=
      lt_of_le_of_lt hinv_le hlt
    have hint_inv : IntervalIntegrable (fun t : ℝ => t⁻¹) volume 0 c := by
      rw [intervalIntegrable_iff_integrableOn_Ioo_of_le (le_of_lt hc_pos)]
      refine ⟨measurable_inv.aestronglyMeasurable, ?_⟩
      change ∫⁻ t in Set.Ioo (0 : ℝ) c, ‖t⁻¹‖ₑ < ⊤
      have hcongr : ∫⁻ t in Set.Ioo (0 : ℝ) c, ‖t⁻¹‖ₑ =
          ∫⁻ t in Set.Ioo (0 : ℝ) c, ENNReal.ofReal t⁻¹ := by
        refine setLIntegral_congr_fun measurableSet_Ioo (fun t ht => ?_)
        rw [Real.enorm_eq_ofReal_abs, abs_of_pos (inv_pos.mpr ht.1)]
      rw [hcongr]
      exact hinv_lt
    have hnot := (intervalIntegrable_inv_iff (a := (0 : ℝ)) (b := c)).mp hint_inv
    rcases hnot with h0c | hnot0
    · exact (ne_of_lt hc_pos) h0c
    · exact hnot0 (Set.left_mem_uIcc)
  · intro hk
    lift k to ℕ using hk
    have hcont : ContinuousOn (fun t : ℝ => t ^ k) (Set.Icc (0 : ℝ) δ) :=
      (continuous_pow k).continuousOn
    have hint : IntegrableOn (fun t : ℝ => t ^ k) (Set.Ioo (0 : ℝ) δ) volume :=
      (hcont.integrableOn_Icc).mono_set Set.Ioo_subset_Icc_self
    have hcongr : ∫⁻ t in Set.Ioo (0 : ℝ) δ, ENNReal.ofReal (|t| ^ (k : ℤ)) =
        ∫⁻ t in Set.Ioo (0 : ℝ) δ, ‖t ^ k‖ₑ := by
      refine setLIntegral_congr_fun measurableSet_Ioo (fun t ht => ?_)
      rw [abs_of_pos ht.1, zpow_natCast, Real.enorm_eq_ofReal (pow_nonneg (le_of_lt ht.1) k)]
    rw [hcongr]
    exact hint.hasFiniteIntegral

private lemma measurable_orthantMonomial {r : ℕ} (a : Fin r → ℤ) :
    Measurable (orthantMonomial a) := by
  unfold orthantMonomial
  refine Finset.measurable_prod Finset.univ (fun j _ => ?_)
  have hcoord : Measurable (fun x : Fin r → ℝ => x j) := measurable_pi_apply j
  exact (continuous_abs.measurable.comp hcoord).pow_const (a j)

private lemma lintegral_orthantBox_eq_prod :
    ∀ (r : ℕ) (ε : Fin r → ℝ) (a : Fin r → ℤ),
      (∫⁻ x in orthantBox ε, ENNReal.ofReal (orthantMonomial a x)) =
        ∏ j : Fin r, ∫⁻ t in Set.Ioo (0 : ℝ) (ε j), ENNReal.ofReal (|t| ^ (a j)) := by
  intro r
  induction r with
  | zero =>
    intro ε a
    have hbox : orthantBox ε = Set.univ := by ext x; simp [orthantBox]
    have hmon : orthantMonomial a = fun _ => 1 := by funext x; simp [orthantMonomial]
    rw [hbox, hmon]
    simp only [ENNReal.ofReal_one, lintegral_const, one_mul,
      Finset.univ_eq_empty, Finset.prod_empty, Measure.restrict_univ]
    have huniv : (Set.univ : Set (Fin 0 → ℝ)) = Set.pi Set.univ (fun _ => Set.univ) := by
      ext x; simp
    rw [huniv]
    change (Measure.pi (fun _ : Fin 0 => (volume : Measure ℝ))) (Set.pi Set.univ fun _ => Set.univ) = 1
    rw [Measure.pi_pi]
    simp
  | succ r ih =>
    intro ε a
    let e := MeasurableEquiv.piFinSuccAbove (fun _ : Fin (r + 1) => ℝ) 0
    have hmp : MeasurePreserving e volume volume :=
      volume_preserving_piFinSuccAbove (fun _ : Fin (r + 1) => ℝ) 0
    have hmeas_box : MeasurableSet (orthantBox ε) :=
      MeasurableSet.univ_pi (fun _ => measurableSet_Ioo)
    have hmeas_ind : Measurable
        ((orthantBox ε).indicator (fun x => ENNReal.ofReal (orthantMonomial a x))) :=
      (ENNReal.measurable_ofReal.comp (measurable_orthantMonomial a)).indicator hmeas_box
    have h1 : ∫⁻ x in orthantBox ε, ENNReal.ofReal (orthantMonomial a x) =
        ∫⁻ x, (orthantBox ε).indicator (fun x => ENNReal.ofReal (orthantMonomial a x)) x :=
      (lintegral_indicator hmeas_box _).symm
    rw [h1]
    have h2 := hmp.symm.lintegral_comp hmeas_ind
    rw [← h2]
    have hprod_eq : (fun p : ℝ × (Fin r → ℝ) =>
        (orthantBox ε).indicator (fun x => ENNReal.ofReal (orthantMonomial a x)) (e.symm p)) =
        fun p : ℝ × (Fin r → ℝ) =>
          (Set.Ioo (0 : ℝ) (ε 0)).indicator (fun t => ENNReal.ofReal (|t| ^ (a 0))) p.1 *
          (orthantBox (fun j : Fin r => ε j.succ)).indicator
            (fun y => ENNReal.ofReal (orthantMonomial (fun j : Fin r => a j.succ) y)) p.2 := by
      funext ⟨t, y⟩
      have hmem : e.symm (t, y) ∈ orthantBox ε ↔
          t ∈ Set.Ioo (0 : ℝ) (ε 0) ∧ y ∈ orthantBox (fun j : Fin r => ε j.succ) := by
        simp only [orthantBox, Set.mem_univ_pi, Fin.forall_fin_succ]
        constructor
        · intro ⟨h0, hs⟩
          refine ⟨by simpa [e] using h0, fun j => by simpa [e] using hs j⟩
        · intro ⟨h0, hs⟩
          refine ⟨by simpa [e] using h0, fun j => by simpa [e] using hs j⟩
      by_cases ht : t ∈ Set.Ioo (0 : ℝ) (ε 0)
      · by_cases hy : y ∈ orthantBox (fun j : Fin r => ε j.succ)
        · have hxy : e.symm (t, y) ∈ orthantBox ε := hmem.mpr ⟨ht, hy⟩
          rw [Set.indicator_of_mem hxy, Set.indicator_of_mem ht, Set.indicator_of_mem hy]
          unfold orthantMonomial
          rw [Fin.prod_univ_succ]
          have h0 : e.symm (t, y) 0 = t := by simp [e]
          have hs : ∀ j : Fin r, e.symm (t, y) j.succ = y j := fun j => by simp [e]
          simp_rw [h0, hs]
          rw [ENNReal.ofReal_mul (zpow_nonneg (abs_nonneg t) _)]
        · have hxy : e.symm (t, y) ∉ orthantBox ε := fun h => hy (hmem.mp h).2
          rw [Set.indicator_of_notMem hxy, Set.indicator_of_notMem hy, mul_zero]
      · have hxy : e.symm (t, y) ∉ orthantBox ε := fun h => ht (hmem.mp h).1
        rw [Set.indicator_of_notMem hxy, Set.indicator_of_notMem ht, zero_mul]
    rw [hprod_eq, Measure.volume_eq_prod]
    have hm1 : Measurable (fun t : ℝ =>
        (Set.Ioo (0 : ℝ) (ε 0)).indicator (fun t => ENNReal.ofReal (|t| ^ (a 0))) t) :=
      (ENNReal.measurable_ofReal.comp (continuous_abs.measurable.pow_const _)).indicator
        measurableSet_Ioo
    have hmeas_sub : MeasurableSet (orthantBox (fun j : Fin r => ε j.succ)) :=
      MeasurableSet.univ_pi (fun _ => measurableSet_Ioo)
    have hm2 : Measurable (fun y : Fin r → ℝ =>
        (orthantBox (fun j : Fin r => ε j.succ)).indicator
          (fun y => ENNReal.ofReal (orthantMonomial (fun j : Fin r => a j.succ) y)) y) :=
      (ENNReal.measurable_ofReal.comp (measurable_orthantMonomial (fun j : Fin r => a j.succ))).indicator
        hmeas_sub
    rw [lintegral_prod_mul hm1.aemeasurable hm2.aemeasurable,
      lintegral_indicator measurableSet_Ioo,
      lintegral_indicator hmeas_sub,
      ih (fun j => ε j.succ) (fun j => a j.succ), Fin.prod_univ_succ]

theorem c02_proof :
    ∀ (r : ℕ) (ε : Fin r → ℝ) (a : Fin r → ℤ),
      1 ≤ r → (∀ j, 0 < ε j) →
      0 < volume (orthantBox ε) ∧
      volume (orthantBox ε) < ⊤ ∧
      (IntegrableOn (orthantMonomial a) (orthantBox ε) volume ↔ ∀ j : Fin r, 0 ≤ a j) := by
  intro r ε a _ hε
  have hvol : volume (orthantBox ε) = ∏ j : Fin r, ENNReal.ofReal (ε j) := by
    unfold orthantBox
    rw [Real.volume_pi_Ioo]
    simp
  have hvol_pos : 0 < volume (orthantBox ε) := by
    rw [hvol, pos_iff_ne_zero]
    exact Finset.prod_ne_zero_iff.mpr (fun j _ => ne_of_gt (ENNReal.ofReal_pos.mpr (hε j)))
  have hvol_lt_top : volume (orthantBox ε) < ⊤ := by
    rw [hvol]
    exact ENNReal.prod_lt_top (fun j _ => ENNReal.ofReal_lt_top)
  refine ⟨hvol_pos, hvol_lt_top, ?_⟩
  have hmeas_mon : Measurable (orthantMonomial a) := measurable_orthantMonomial a
  have hint_iff : IntegrableOn (orthantMonomial a) (orthantBox ε) volume ↔
      (∫⁻ x in orthantBox ε, ENNReal.ofReal (orthantMonomial a x)) < ⊤ := by
    have hcongr : ∫⁻ x in orthantBox ε, ‖orthantMonomial a x‖ₑ =
        ∫⁻ x in orthantBox ε, ENNReal.ofReal (orthantMonomial a x) := by
      refine setLIntegral_congr_fun (MeasurableSet.univ_pi (fun _ => measurableSet_Ioo)) (fun x _ => ?_)
      rw [Real.enorm_eq_ofReal]
      exact Finset.prod_nonneg (fun j _ => zpow_nonneg (abs_nonneg _) _)
    constructor
    · intro hint
      rw [← hcongr]
      exact hint.hasFiniteIntegral
    · intro hfin
      refine ⟨hmeas_mon.aestronglyMeasurable, ?_⟩
      change ∫⁻ x in orthantBox ε, ‖orthantMonomial a x‖ₑ < ⊤
      rw [hcongr]
      exact hfin
  rw [hint_iff, lintegral_orthantBox_eq_prod]
  have hprod_lt_top :
      (∏ j : Fin r, ∫⁻ t in Set.Ioo (0 : ℝ) (ε j), ENNReal.ofReal (|t| ^ (a j))) < ⊤ ↔
      ∀ j : Fin r, (∫⁻ t in Set.Ioo (0 : ℝ) (ε j), ENNReal.ofReal (|t| ^ (a j))) < ⊤ := by
    constructor
    · intro hlt j
      by_contra htop
      rw [not_lt, top_le_iff] at htop
      have hne0 : ∀ i ∈ Finset.univ.erase j,
          (∫⁻ t in Set.Ioo (0 : ℝ) (ε i), ENNReal.ofReal (|t| ^ (a i))) ≠ 0 :=
        fun i _ => ne_of_gt (lintegral_Ioo_zpow_pos (ε i) (hε i) (a i))
      have hprod_erase_ne0 :
          (∏ i ∈ Finset.univ.erase j, ∫⁻ t in Set.Ioo (0 : ℝ) (ε i), ENNReal.ofReal (|t| ^ (a i))) ≠ 0 :=
        Finset.prod_ne_zero_iff.mpr hne0
      have htop_prod :
          (∏ i : Fin r, ∫⁻ t in Set.Ioo (0 : ℝ) (ε i), ENNReal.ofReal (|t| ^ (a i))) = ⊤ := by
        rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ j), htop,
          ENNReal.top_mul hprod_erase_ne0]
      exact (ne_of_lt hlt) htop_prod
    · intro hall
      exact ENNReal.prod_lt_top (fun j _ => hall j)
  rw [hprod_lt_top]
  exact forall_congr' (fun j => lintegral_Ioo_zpow_lt_top_iff (ε j) (hε j) (a j))

end KZDec.Proofs
