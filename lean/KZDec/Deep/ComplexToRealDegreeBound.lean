-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import KZDec.Defs.Basic
import KZDec.Proofs.C15_ComplexToReal
import Mathlib.Algebra.MvPolynomial.Degrees
import Mathlib.Analysis.Complex.Norm

/-!
# Complex-to-Real Disjoint-Support Total-Degree Preservation & Coefficient-Norm Bound

Strengthens `KZDec.Proofs.c15_proof` (§8.1, Theorem 1.3 complex-to-real reduction) with:
1. Exact total-degree preservation: `(complexToRealMap m P).totalDegree = P.totalDegree`.
2. Exact complex coefficient-norm bound under `T_j ↦ U_j + i V_j` (`2^{totalDegree P}` times
   the corresponding source coefficient norm):
   `‖(complexToRealMap m P).coeff (α.mapDomain Sum.inl + β.mapDomain Sum.inr)‖ ≤
     (2 : ℝ) ^ P.totalDegree * ‖P.coeff (α + β)‖`.
-/

@[expose] public section

open scoped BigOperators

namespace KZDec.Deep.ComplexToReal

private lemma mapDomain_apply_of_inj {ι κ : Type*} (f : ι → κ) (hf : Function.Injective f)
    (v : ι →₀ ℕ) (a : ι) : (v.mapDomain f) (f a) = v a := by
  classical
  induction v using Finsupp.induction with
  | zero => simp
  | single_add b n g _ _ ih =>
    rw [Finsupp.mapDomain_add, Finsupp.mapDomain_single, Finsupp.add_apply, Finsupp.add_apply,
      ih, Finsupp.single_apply, Finsupp.single_apply]
    simp [hf.eq_iff]

private lemma finsupp_split_sum {m : ℕ} (μ : Fin m ⊕ Fin m →₀ ℕ) :
    ∃ α β : Fin m →₀ ℕ,
      μ = α.mapDomain Sum.inl + β.mapDomain Sum.inr ∧
      μ.sum (fun _ n => n) = (α + β).sum (fun _ n => n) := by
  classical
  let α : Fin m →₀ ℕ := Finsupp.equivFunOnFinite.symm (fun j => μ (Sum.inl j))
  let β : Fin m →₀ ℕ := Finsupp.equivFunOnFinite.symm (fun j => μ (Sum.inr j))
  have hα : ∀ j, α j = μ (Sum.inl j) := fun _ => rfl
  have hβ : ∀ j, β j = μ (Sum.inr j) := fun _ => rfl
  have hmap_inl : ∀ (v : Fin m →₀ ℕ) (x : Fin m ⊕ Fin m),
      (v.mapDomain Sum.inl) x = match x with | Sum.inl j => v j | Sum.inr _ => 0 := by
    intro v x
    cases x with
    | inl j => exact mapDomain_apply_of_inj Sum.inl Sum.inl_injective v j
    | inr j =>
      rw [Finsupp.mapDomain_of_notMem_range]
      rintro ⟨k, hk⟩
      cases hk
  have hmap_inr : ∀ (v : Fin m →₀ ℕ) (x : Fin m ⊕ Fin m),
      (v.mapDomain Sum.inr) x = match x with | Sum.inl _ => 0 | Sum.inr j => v j := by
    intro v x
    cases x with
    | inl j =>
      rw [Finsupp.mapDomain_of_notMem_range]
      rintro ⟨k, hk⟩
      cases hk
    | inr j => exact mapDomain_apply_of_inj Sum.inr Sum.inr_injective v j
  refine ⟨α, β, ?_, ?_⟩
  · ext x
    rw [Finsupp.add_apply, hmap_inl, hmap_inr]
    cases x with
    | inl j => simp [hα]
    | inr j => simp [hβ]
  · rw [Finsupp.sum_fintype _ _ (fun _ => rfl), Finsupp.sum_fintype _ _ (fun _ => rfl),
      Fintype.sum_sum_type, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun j _ => ?_
    simp [Finsupp.add_apply, hα, hβ]

private lemma mapDomain_inl_sum {m : ℕ} (γ : Fin m →₀ ℕ) :
    (γ.mapDomain (Sum.inl : Fin m → Fin m ⊕ Fin m)).sum (fun _ n => n) =
      γ.sum (fun _ n => n) := by
  classical
  rw [Finsupp.sum_mapDomain_index (fun _ => rfl) (fun _ _ _ => rfl)]

theorem complexToRealMap_totalDegree (m : ℕ) (P : MvPolynomial (Fin m) ℂ) :
    (complexToRealMap m P).totalDegree = P.totalDegree := by
  have hcoeff := KZDec.Proofs.c15_proof.2.2.1 m P
  apply le_antisymm
  · rw [MvPolynomial.totalDegree, Finset.sup_le_iff]
    intro μ hμ
    obtain ⟨α, β, rfl, hsum⟩ := finsupp_split_sum μ
    have hne : (complexToRealMap m P).coeff (α.mapDomain Sum.inl + β.mapDomain Sum.inr) ≠ 0 :=
      MvPolynomial.mem_support_iff.mp hμ
    rw [hcoeff α β] at hne
    have hPne : P.coeff (α + β) ≠ 0 := by
      intro h0
      rw [h0, zero_mul, zero_mul] at hne
      exact hne rfl
    rw [hsum]
    exact Finset.le_sup (f := fun s : Fin m →₀ ℕ => s.sum fun _ e => e)
      (MvPolynomial.mem_support_iff.mpr hPne)
  · rw [MvPolynomial.totalDegree, Finset.sup_le_iff]
    intro γ hγ
    have hPne : P.coeff γ ≠ 0 := MvPolynomial.mem_support_iff.mp hγ
    have h0 : (complexToRealMap m P).coeff (γ.mapDomain Sum.inl) = P.coeff γ := by
      simpa using hcoeff γ 0
    have hne : (complexToRealMap m P).coeff (γ.mapDomain Sum.inl) ≠ 0 := by
      rw [h0]
      exact hPne
    rw [← mapDomain_inl_sum γ]
    exact Finset.le_sup (f := fun s : Fin m ⊕ Fin m →₀ ℕ => s.sum fun _ e => e)
      (MvPolynomial.mem_support_iff.mpr hne)

theorem complexToRealMap_coeff_norm_le (m : ℕ) (P : MvPolynomial (Fin m) ℂ) (α β : Fin m →₀ ℕ) :
    ‖(complexToRealMap m P).coeff (α.mapDomain Sum.inl + β.mapDomain Sum.inr)‖ ≤
      (2 : ℝ) ^ P.totalDegree * ‖P.coeff (α + β)‖ := by
  rw [KZDec.Proofs.c15_proof.2.2.1 m P α β]
  by_cases hP : P.coeff (α + β) = 0
  · simp [hP]
  · have hmem : α + β ∈ P.support := MvPolynomial.mem_support_iff.mpr hP
    have hdeg_le : (∑ j : Fin m, (α j + β j)) ≤ P.totalDegree := by
      have hsup : (α + β).sum (fun _ e => e) ≤ P.totalDegree :=
        Finset.le_sup (f := fun s : Fin m →₀ ℕ => s.sum fun _ e => e) hmem
      rwa [Finsupp.sum_fintype _ _ (fun _ => rfl)] at hsup
    have hprod_nat :
        (∏ j : Fin m, Nat.choose (α j + β j) (β j)) ≤ 2 ^ P.totalDegree := by
      calc
        ∏ j : Fin m, Nat.choose (α j + β j) (β j)
            ≤ ∏ j : Fin m, 2 ^ (α j + β j) := by
              refine Finset.prod_le_prod (fun j _ => ?_)
              calc
                Nat.choose (α j + β j) (β j)
                    ≤ ∑ k ∈ Finset.range (α j + β j + 1), Nat.choose (α j + β j) k :=
                  Finset.single_le_sum (fun _ _ => Nat.zero_le _)
                    (Finset.mem_range.mpr (by omega))
                _ = 2 ^ (α j + β j) := Nat.sum_range_choose (α j + β j)
        _ = 2 ^ (∑ j : Fin m, (α j + β j)) := by
              rw [Finset.prod_pow_eq_pow_sum]
        _ ≤ 2 ^ P.totalDegree :=
              Nat.pow_le_pow_right (by norm_num) hdeg_le
    have hprod_le :
        (∏ j : Fin m, (Nat.choose (α j + β j) (β j) : ℝ)) ≤ (2 : ℝ) ^ P.totalDegree := by
      exact_mod_cast hprod_nat
    rw [norm_mul, norm_mul, norm_pow, Complex.norm_I, one_pow, mul_one,
      norm_prod, mul_comm ‖P.coeff (α + β)‖]
    have hnorm_prod :
        ∏ j : Fin m, ‖(Nat.choose (α j + β j) (β j) : ℂ)‖ =
          ∏ j : Fin m, (Nat.choose (α j + β j) (β j) : ℝ) := by
      refine Finset.prod_congr rfl fun j _ => ?_
      exact Complex.norm_natCast _
    rw [hnorm_prod]
    exact mul_le_mul_of_nonneg_right hprod_le (norm_nonneg _)

theorem complex_to_real_disjoint_support_expansion (m : ℕ) :
    Function.Injective (complexToRealMap m) ∧
    (∀ (a b : Fin m → ℝ) (P : MvPolynomial (Fin m) ℂ),
      MvPolynomial.aeval (Sum.elim (fun j => (a j : ℂ)) (fun j => (b j : ℂ)))
        (complexToRealMap m P) =
      MvPolynomial.aeval (fun j => (a j : ℂ) + Complex.I * (b j : ℂ)) P) ∧
    (∀ (P : MvPolynomial (Fin m) ℂ) (α β : Fin m →₀ ℕ),
      (complexToRealMap m P).coeff (α.mapDomain Sum.inl + β.mapDomain Sum.inr) =
        P.coeff (α + β) * Complex.I ^ (∑ j : Fin m, β j) *
          ∏ j : Fin m, (Nat.choose (α j + β j) (β j) : ℂ)) ∧
    (∀ P : MvPolynomial (Fin m) ℂ,
      (complexToRealMap m P).totalDegree = P.totalDegree) ∧
    (∀ (P : MvPolynomial (Fin m) ℂ) (α β : Fin m →₀ ℕ),
      ‖(complexToRealMap m P).coeff (α.mapDomain Sum.inl + β.mapDomain Sum.inr)‖ ≤
        (2 : ℝ) ^ P.totalDegree * ‖P.coeff (α + β)‖) :=
  ⟨KZDec.Proofs.c15_proof.1 m,
   KZDec.Proofs.c15_proof.2.1 m,
   KZDec.Proofs.c15_proof.2.2.1 m,
   complexToRealMap_totalDegree m,
   complexToRealMap_coeff_norm_le m⟩

end KZDec.Deep.ComplexToReal
