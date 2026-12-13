-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import KZDec.Defs.Basic

@[expose] public section

open scoped BigOperators

namespace KZDec.Proofs

theorem c04_proof :
    (∀ (K : Type*) [Field K] (n c : ℕ) (ds : Fin c → (Fin n → K)) (u v : Fin c → K),
      LinearIndependent K (fun j : {j : Fin c // u j = 0 ∧ v j = 0} => ds j.1) →
      LinearIndependent K (circleCollapseJacRow ds u v)) ∧
    (∀ n c r : ℕ, 1 ≤ r → r ≤ n → r ≤ c → (n - r) + (c - r) ≤ n + c - 2) ∧
    (∀ (K : Type*) [Field K] (M : Type*) [AddCommGroup M] [Module K M]
      (ω : M [⋀^Fin 2]→ₗ[K] K) (u v : K) (du dv ds : M),
      ds = v • du + u • dv →
      ω ![ds, du] = u * ω ![dv, du] ∧
      (u ≠ 0 → ω ![ds, u⁻¹ • du] = ω ![dv, du])) := by
  refine ⟨?_, ?_, ?_⟩
  · intro K _ n c ds u v hds
    classical
    rw [Fintype.linearIndependent_iff]
    intro coeff hsum
    have hzero_uv : ∀ j : Fin c, (u j ≠ 0 ∨ v j ≠ 0) → coeff j = 0 := by
      intro j huv
      rcases huv with hu | hv
      · have hval := congr_fun hsum (Sum.inr (Sum.inr j))
        simp [circleCollapseJacRow, Finset.sum_apply, smul_eq_mul] at hval
        exact hval.resolve_right hu
      · have hval := congr_fun hsum (Sum.inr (Sum.inl j))
        simp [circleCollapseJacRow, Finset.sum_apply, smul_eq_mul] at hval
        exact hval.resolve_right hv
    have hcoeff_zero_outside : ∀ j : Fin c, ¬ (u j = 0 ∧ v j = 0) → coeff j = 0 := by
      intro j hnot
      apply hzero_uv j
      by_cases hu : u j = 0
      · right
        intro hv
        exact hnot ⟨hu, hv⟩
      · left; exact hu
    have hsub : ∑ j : {j : Fin c // u j = 0 ∧ v j = 0}, coeff j.1 • ds j.1 = 0 := by
      funext i
      have hval := congr_fun hsum (Sum.inl i)
      simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply,
        circleCollapseJacRow, mul_neg, Finset.sum_neg_distrib, neg_eq_zero] at hval ⊢
      have hfilt : ∑ j : Fin c, coeff j * ds j i =
          ∑ j ∈ Finset.univ.filter (fun j : Fin c => u j = 0 ∧ v j = 0), coeff j * ds j i := by
        symm
        refine Finset.sum_subset (Finset.filter_subset _ _) (fun j _ hj => ?_)
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj
        rw [hcoeff_zero_outside j hj, zero_mul]
      have hbij : ∑ x : {j : Fin c // u j = 0 ∧ v j = 0}, coeff x.1 * ds x.1 i =
          ∑ j ∈ Finset.univ.filter (fun j : Fin c => u j = 0 ∧ v j = 0), coeff j * ds j i :=
        Finset.sum_bij (fun (x : {j : Fin c // u j = 0 ∧ v j = 0}) _ => x.1)
          (fun x _ => Finset.mem_filter.mpr ⟨Finset.mem_univ _, x.2⟩)
          (fun _ _ _ _ h => Subtype.ext h)
          (fun j hj => ⟨⟨j, (Finset.mem_filter.mp hj).2⟩, Finset.mem_univ _, rfl⟩)
          (fun _ _ => rfl)
      rw [hbij, ← hfilt, hval]
    have hsub_zero := (Fintype.linearIndependent_iff.mp hds) (fun j => coeff j.1) hsub
    intro j
    by_cases hj : u j = 0 ∧ v j = 0
    · exact hsub_zero ⟨j, hj⟩
    · exact hcoeff_zero_outside j hj
  · intro n c r hr1 hrn hrc
    omega
  · intro K _ M _ _ ω u v du dv ds hds
    have hcleared : ω ![ds, du] = u * ω ![dv, du] := by
      rw [hds]
      have hupd : ![v • du + u • dv, du] = Function.update ![du, du] 0 (v • du + u • dv) := by
        ext i; fin_cases i <;> simp
      have hupd1 : Function.update ![du, du] 0 du = ![du, du] := by
        ext i; fin_cases i <;> simp
      have hupd2 : Function.update ![du, du] 0 dv = ![dv, du] := by
        ext i; fin_cases i <;> simp
      have hzero : ω ![du, du] = 0 :=
        ω.map_eq_zero_of_eq ![du, du] (i := (0 : Fin 2)) (j := (1 : Fin 2)) rfl (by decide)
      rw [hupd, ω.map_update_add, ω.map_update_smul, ω.map_update_smul, hupd1, hupd2, hzero]
      simp [smul_eq_mul]
    refine ⟨hcleared, fun hu => ?_⟩
    have hupd : ![ds, u⁻¹ • du] = Function.update ![ds, du] 1 (u⁻¹ • du) := by
      ext i; fin_cases i <;> simp
    have hupd0 : Function.update ![ds, du] 1 du = ![ds, du] := by
      ext i; fin_cases i <;> simp
    rw [hupd, ω.map_update_smul, hupd0, hcleared, smul_eq_mul, inv_mul_cancel_left₀ hu]

end KZDec.Proofs
