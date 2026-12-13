-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import KZDec.Defs.Basic
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar

@[expose] public section

open MeasureTheory

namespace KZDec.Proofs

private lemma posHypograph_volume {n : ℕ} (G : Set (Fin n → ℝ)) (f : (Fin n → ℝ) → ℝ)
    (hG : MeasurableSet G) (hf : Measurable f) :
    volume (posHypograph G f) = ∫⁻ x in G, ENNReal.ofReal (max (f x) 0) := by
  have hmeas : MeasurableSet (posHypograph G f) := by
    change MeasurableSet {p : (Fin n → ℝ) × ℝ | p.1 ∈ G ∧ 0 < p.2 ∧ p.2 < f p.1}
    exact (hG.preimage measurable_fst).inter
      ((measurableSet_lt measurable_const measurable_snd).inter
        (measurableSet_lt measurable_snd (hf.comp measurable_fst)))
  rw [Measure.volume_eq_prod, Measure.prod_apply hmeas]
  have hslice : (fun x => volume (Prod.mk x ⁻¹' posHypograph G f)) =
      G.indicator (fun x => ENNReal.ofReal (max (f x) 0)) := by
    funext x
    by_cases hx : x ∈ G
    · rw [Set.indicator_of_mem hx]
      have hpre : Prod.mk x ⁻¹' posHypograph G f = Set.Ioo (0 : ℝ) (f x) := by
        ext y
        simp [posHypograph, hx, Set.mem_Ioo]
      rw [hpre, Real.volume_Ioo, sub_zero, ENNReal.ofReal_max]
      simp
    · rw [Set.indicator_of_notMem hx]
      have hpre : Prod.mk x ⁻¹' posHypograph G f = ∅ := by
        ext y
        simp [posHypograph, hx]
      rw [hpre, measure_empty]
  rw [hslice, lintegral_indicator hG]

private lemma negHypograph_volume {n : ℕ} (G : Set (Fin n → ℝ)) (f : (Fin n → ℝ) → ℝ)
    (hG : MeasurableSet G) (hf : Measurable f) :
    volume (negHypograph G f) = ∫⁻ x in G, ENNReal.ofReal (max (-f x) 0) := by
  have hmeas : MeasurableSet (negHypograph G f) := by
    change MeasurableSet {p : (Fin n → ℝ) × ℝ | p.1 ∈ G ∧ f p.1 < p.2 ∧ p.2 < 0}
    exact (hG.preimage measurable_fst).inter
      ((measurableSet_lt (hf.comp measurable_fst) measurable_snd).inter
        (measurableSet_lt measurable_snd measurable_const))
  rw [Measure.volume_eq_prod, Measure.prod_apply hmeas]
  have hslice : (fun x => volume (Prod.mk x ⁻¹' negHypograph G f)) =
      G.indicator (fun x => ENNReal.ofReal (max (-f x) 0)) := by
    funext x
    by_cases hx : x ∈ G
    · rw [Set.indicator_of_mem hx]
      have hpre : Prod.mk x ⁻¹' negHypograph G f = Set.Ioo (f x) (0 : ℝ) := by
        ext y
        simp [negHypograph, hx, Set.mem_Ioo]
      rw [hpre, Real.volume_Ioo, zero_sub, ENNReal.ofReal_max]
      simp
    · rw [Set.indicator_of_notMem hx]
      have hpre : Prod.mk x ⁻¹' negHypograph G f = ∅ := by
        ext y
        simp [negHypograph, hx]
      rw [hpre, measure_empty]
  rw [hslice, lintegral_indicator hG]

private lemma enorm_real_eq_pos_add_neg (t : ℝ) :
    ‖t‖ₑ = ENNReal.ofReal (max t 0) + ENNReal.ofReal (max (-t) 0) := by
  rw [Real.enorm_eq_ofReal_abs, ← ENNReal.ofReal_add (le_max_right _ _) (le_max_right _ _)]
  congr 1
  rcases le_total 0 t with ht | ht
  · rw [abs_of_nonneg ht, max_eq_left ht, max_eq_right (neg_nonpos.mpr ht), add_zero]
  · rw [abs_of_nonpos ht, max_eq_right ht, max_eq_left (neg_nonneg.mpr ht), zero_add]

theorem c01_proof :
    ∀ (n : ℕ) (G : Set (Fin n → ℝ)) (f : (Fin n → ℝ) → ℝ),
      MeasurableSet G → Measurable f →
      volume (posHypograph G f) = ∫⁻ x in G, ENNReal.ofReal (max (f x) 0) ∧
      volume (negHypograph G f) = ∫⁻ x in G, ENNReal.ofReal (max (-f x) 0) ∧
      (IntegrableOn f G volume ↔
        volume (posHypograph G f) < ⊤ ∧ volume (negHypograph G f) < ⊤) ∧
      (IntegrableOn f G volume →
        ∫ x in G, f x =
          (volume (posHypograph G f)).toReal - (volume (negHypograph G f)).toReal) := by
  intro n G f hG hf
  have hpos := posHypograph_volume G f hG hf
  have hneg := negHypograph_volume G f hG hf
  refine ⟨hpos, hneg, ?_, ?_⟩
  · have hlint : ∫⁻ x in G, ‖f x‖ₑ = volume (posHypograph G f) + volume (negHypograph G f) := by
      have h1 : (fun x => ‖f x‖ₑ) =
          fun x => ENNReal.ofReal (max (f x) 0) + ENNReal.ofReal (max (-f x) 0) :=
        funext (fun x => enorm_real_eq_pos_add_neg (f x))
      have hm : Measurable (fun x => ENNReal.ofReal (max (f x) 0)) :=
        ENNReal.measurable_ofReal.comp (hf.max measurable_const)
      rw [h1, lintegral_add_left hm, ← hpos, ← hneg]
    constructor
    · intro hint
      have hfin : ∫⁻ x in G, ‖f x‖ₑ < ⊤ := hint.hasFiniteIntegral
      rw [hlint] at hfin
      exact ENNReal.add_lt_top.mp hfin
    · rintro ⟨hp, hn⟩
      refine ⟨hf.aestronglyMeasurable, ?_⟩
      change ∫⁻ x in G, ‖f x‖ₑ < ⊤
      rw [hlint]
      exact ENNReal.add_lt_top.mpr ⟨hp, hn⟩
  · intro hint
    rw [MeasureTheory.integral_eq_lintegral_pos_part_sub_lintegral_neg_part hint, hpos, hneg]
    have hpos_eq : (fun x => ENNReal.ofReal (f x)) = fun x => ENNReal.ofReal (max (f x) 0) := by
      funext x; rw [ENNReal.ofReal_max]; simp
    have hneg_eq : (fun x => ENNReal.ofReal (-f x)) = fun x => ENNReal.ofReal (max (-f x) 0) := by
      funext x; rw [ENNReal.ofReal_max]; simp
    rw [hpos_eq, hneg_eq]

end KZDec.Proofs
