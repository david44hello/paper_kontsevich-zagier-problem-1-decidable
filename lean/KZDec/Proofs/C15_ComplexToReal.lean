-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import KZDec.Defs.Basic

/-!
# C15: Complex-to-Real Disjoint-Support Expansion and `C_ℂ = 2 C_real` (§8.1, Theorem 1.3)
-/

@[expose] public section

open scoped BigOperators

namespace KZDec.Proofs.C15

private lemma complexToRealMap_injective (m : ℕ) :
    Function.Injective (complexToRealMap m) := by
  let ψ : MvPolynomial (Fin m ⊕ Fin m) ℂ →ₐ[ℂ] MvPolynomial (Fin m) ℂ :=
    MvPolynomial.aeval (Sum.elim MvPolynomial.X (fun _ => 0))
  have hcomp : ψ.comp (complexToRealMap m) = AlgHom.id ℂ _ := by
    apply MvPolynomial.algHom_ext
    intro j
    simp [ψ, complexToRealMap]
  intro P Q hPQ
  have h : (ψ.comp (complexToRealMap m)) P = (ψ.comp (complexToRealMap m)) Q :=
    congrArg ψ hPQ
  simpa [hcomp] using h

private lemma complexToRealMap_aeval (m : ℕ) (a b : Fin m → ℝ) (P : MvPolynomial (Fin m) ℂ) :
    MvPolynomial.aeval (Sum.elim (fun j => (a j : ℂ)) (fun j => (b j : ℂ)))
      (complexToRealMap m P) =
    MvPolynomial.aeval (fun j => (a j : ℂ) + Complex.I * (b j : ℂ)) P := by
  change (MvPolynomial.aeval (Sum.elim (fun j => (a j : ℂ)) (fun j => (b j : ℂ)))).comp
      (complexToRealMap m) P =
    MvPolynomial.aeval (fun j => (a j : ℂ) + Complex.I * (b j : ℂ)) P
  congr 1
  apply MvPolynomial.algHom_ext
  intro j
  simp [complexToRealMap]

private lemma mapDomain_apply_of_inj {ι κ : Type*} (f : ι → κ) (hf : Function.Injective f)
    (v : ι →₀ ℕ) (a : ι) : (v.mapDomain f) (f a) = v a := by
  classical
  induction v using Finsupp.induction with
  | zero => simp
  | single_add b n g _ _ ih =>
    rw [Finsupp.mapDomain_add, Finsupp.mapDomain_single, Finsupp.add_apply, Finsupp.add_apply,
        ih, Finsupp.single_apply, Finsupp.single_apply]
    simp [hf.eq_iff]

private lemma mapDomain_inl_add_inr_apply_inl {m : ℕ} (α β : Fin m →₀ ℕ) (j : Fin m) :
    ((α.mapDomain (Sum.inl : Fin m → Fin m ⊕ Fin m) +
      β.mapDomain (Sum.inr : Fin m → Fin m ⊕ Fin m)) : Fin m ⊕ Fin m →₀ ℕ) (Sum.inl j) = α j := by
  rw [Finsupp.add_apply, mapDomain_apply_of_inj Sum.inl Sum.inl_injective,
      Finsupp.mapDomain_of_notMem_range]
  · simp
  · rintro ⟨k, hk⟩
    cases hk

private lemma mapDomain_inl_add_inr_apply_inr {m : ℕ} (α β : Fin m →₀ ℕ) (j : Fin m) :
    ((α.mapDomain (Sum.inl : Fin m → Fin m ⊕ Fin m) +
      β.mapDomain (Sum.inr : Fin m → Fin m ⊕ Fin m)) : Fin m ⊕ Fin m →₀ ℕ) (Sum.inr j) = β j := by
  rw [Finsupp.add_apply, mapDomain_apply_of_inj Sum.inr Sum.inr_injective,
      Finsupp.mapDomain_of_notMem_range]
  · simp
  · rintro ⟨k, hk⟩
    cases hk

private lemma sum_single_inl_add_inr_eq_iff {m : ℕ} (a b : Fin m → ℕ) (α β : Fin m →₀ ℕ) :
    ((∑ j : Fin m, Finsupp.single (Sum.inl j : Fin m ⊕ Fin m) (a j)) +
      (∑ j : Fin m, Finsupp.single (Sum.inr j : Fin m ⊕ Fin m) (b j))) =
    (α.mapDomain (Sum.inl : Fin m → Fin m ⊕ Fin m) +
      β.mapDomain (Sum.inr : Fin m → Fin m ⊕ Fin m)) ↔
    (∀ j, a j = α j) ∧ (∀ j, b j = β j) := by
  constructor
  · intro heq
    constructor
    · intro j
      have hj := congrArg (fun f : Fin m ⊕ Fin m →₀ ℕ => f (Sum.inl j)) heq
      rw [mapDomain_inl_add_inr_apply_inl] at hj
      simpa [Finsupp.add_apply, Finset.sum_apply', Finsupp.single_apply] using hj
    · intro j
      have hj := congrArg (fun f : Fin m ⊕ Fin m →₀ ℕ => f (Sum.inr j)) heq
      rw [mapDomain_inl_add_inr_apply_inr] at hj
      simpa [Finsupp.add_apply, Finset.sum_apply', Finsupp.single_apply] using hj
  · rintro ⟨ha, hb⟩
    ext x
    cases x with
    | inl j =>
      rw [mapDomain_inl_add_inr_apply_inl]
      simpa [Finsupp.add_apply, Finset.sum_apply', Finsupp.single_apply] using ha j
    | inr j =>
      rw [mapDomain_inl_add_inr_apply_inr]
      simpa [Finsupp.add_apply, Finset.sum_apply', Finsupp.single_apply] using hb j

private lemma prod_monomial_fin {σ R : Type*} [CommSemiring R] {ι : Type*} [Fintype ι]
    (e : ι → σ →₀ ℕ) (c : ι → R) :
    ∏ i : ι, MvPolynomial.monomial (e i) (c i) =
      MvPolynomial.monomial (∑ i : ι, e i) (∏ i : ι, c i) := by
  classical
  refine Finset.induction_on (Finset.univ : Finset ι) ?_ ?_
  · simp [MvPolynomial.monomial_zero']
  · intro a s has ih
    rw [Finset.prod_insert has, Finset.sum_insert has, Finset.prod_insert has, ih,
        MvPolynomial.monomial_mul_monomial]

private lemma single_factor_expand {m : ℕ} (j : Fin m) (n : ℕ) :
    (MvPolynomial.X (Sum.inl j) + MvPolynomial.C Complex.I * MvPolynomial.X (Sum.inr j) :
      MvPolynomial (Fin m ⊕ Fin m) ℂ) ^ n =
      ∑ k : Fin (n + 1),
        MvPolynomial.monomial
          (Finsupp.single (Sum.inl j : Fin m ⊕ Fin m) (n - k.1) +
            Finsupp.single (Sum.inr j : Fin m ⊕ Fin m) k.1)
          (Complex.I ^ k.1 * (Nat.choose n k.1 : ℂ)) := by
  rw [add_comm, add_pow, ← Fin.sum_univ_eq_sum_range]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [mul_pow, ← map_pow, MvPolynomial.X_pow_eq_monomial, MvPolynomial.X_pow_eq_monomial,
      MvPolynomial.C_mul_monomial, MvPolynomial.monomial_mul_monomial,
      ← map_natCast MvPolynomial.C, mul_comm _ (MvPolynomial.C _),
      MvPolynomial.C_mul_monomial]
  simp only [mul_one]
  rw [add_comm (Finsupp.single (Sum.inr j : Fin m ⊕ Fin m) k.1),
      mul_comm ((Nat.choose n k.1 : ℂ)) (Complex.I ^ k.1)]

private lemma complexToRealMap_monomial (m : ℕ) (γ : Fin m →₀ ℕ) (c : ℂ) :
    complexToRealMap m (MvPolynomial.monomial γ c) =
      MvPolynomial.C c *
        ∏ j : Fin m,
          (MvPolynomial.X (Sum.inl j) +
            MvPolynomial.C Complex.I * MvPolynomial.X (Sum.inr j)) ^ (γ j) := by
  rw [MvPolynomial.monomial_eq, map_mul]
  have hC : complexToRealMap m (MvPolynomial.C c) = MvPolynomial.C c := by
    simp [complexToRealMap]
  rw [hC]
  congr 1
  rw [Finsupp.prod_of_support_subset γ (Finset.subset_univ γ.support) _ (by intro _ _; simp)]
  rw [map_prod]
  refine Finset.prod_congr rfl fun j _ => ?_
  rw [map_pow]
  simp [complexToRealMap]

private lemma complexToRealMap_coeff_monomial (m : ℕ) (γ : Fin m →₀ ℕ) (c : ℂ)
    (α β : Fin m →₀ ℕ) :
    (complexToRealMap m (MvPolynomial.monomial γ c)).coeff
        (α.mapDomain Sum.inl + β.mapDomain Sum.inr) =
      (MvPolynomial.monomial γ c).coeff (α + β) * Complex.I ^ (∑ j : Fin m, β j) *
        ∏ j : Fin m, (Nat.choose (α j + β j) (β j) : ℂ) := by
  rw [complexToRealMap_monomial]
  have hprod :
      ∏ j : Fin m,
        (MvPolynomial.X (Sum.inl j) +
          MvPolynomial.C Complex.I * MvPolynomial.X (Sum.inr j)) ^ (γ j) =
      ∑ k : (∀ j : Fin m, Fin (γ j + 1)),
        MvPolynomial.monomial
          ((∑ j : Fin m, Finsupp.single (Sum.inl j : Fin m ⊕ Fin m) (γ j - (k j).1)) +
            ∑ j : Fin m, Finsupp.single (Sum.inr j : Fin m ⊕ Fin m) (k j).1)
          (Complex.I ^ (∑ j : Fin m, (k j).1) * ∏ j : Fin m, (Nat.choose (γ j) (k j).1 : ℂ)) := by
    calc
      ∏ j : Fin m,
          (MvPolynomial.X (Sum.inl j) +
            MvPolynomial.C Complex.I * MvPolynomial.X (Sum.inr j)) ^ (γ j)
          = ∏ j : Fin m, ∑ k : Fin (γ j + 1),
              MvPolynomial.monomial
                (Finsupp.single (Sum.inl j : Fin m ⊕ Fin m) (γ j - k.1) +
                  Finsupp.single (Sum.inr j : Fin m ⊕ Fin m) k.1)
                (Complex.I ^ k.1 * (Nat.choose (γ j) k.1 : ℂ)) :=
            Finset.prod_congr rfl fun j _ => single_factor_expand j (γ j)
      _ = ∑ k : (∀ j : Fin m, Fin (γ j + 1)),
            ∏ j : Fin m,
              MvPolynomial.monomial
                (Finsupp.single (Sum.inl j : Fin m ⊕ Fin m) (γ j - (k j).1) +
                  Finsupp.single (Sum.inr j : Fin m ⊕ Fin m) (k j).1)
                (Complex.I ^ (k j).1 * (Nat.choose (γ j) (k j).1 : ℂ)) :=
            Fintype.prod_sum _
      _ = _ := by
            refine Finset.sum_congr rfl fun k _ => ?_
            rw [prod_monomial_fin, Finset.sum_add_distrib, Finset.prod_mul_distrib,
                Finset.prod_pow_eq_pow_sum]
  rw [hprod, MvPolynomial.coeff_C_mul, MvPolynomial.coeff_sum]
  by_cases hγ : γ = α + β
  · subst hγ
    rw [MvPolynomial.coeff_monomial]
    simp only [↓reduceIte]
    let k₀ : ∀ j : Fin m, Fin ((α + β) j + 1) :=
      fun j => ⟨β j, by rw [Finsupp.add_apply]; omega⟩
    rw [Finset.sum_eq_single k₀]
    · rw [MvPolynomial.coeff_monomial]
      have hmatch :
          ((∑ j : Fin m, Finsupp.single (Sum.inl j : Fin m ⊕ Fin m) ((α + β) j - (k₀ j).1)) +
            ∑ j : Fin m, Finsupp.single (Sum.inr j : Fin m ⊕ Fin m) (k₀ j).1) =
          α.mapDomain Sum.inl + β.mapDomain Sum.inr := by
        rw [sum_single_inl_add_inr_eq_iff]
        exact ⟨fun j => by simp [k₀, Finsupp.add_apply], fun j => rfl⟩
      rw [hmatch]
      simp only [↓reduceIte, k₀, Finsupp.add_apply]
      ring
    · intro k _ hne
      rw [MvPolynomial.coeff_monomial]
      have hne_exp :
          ((∑ j : Fin m, Finsupp.single (Sum.inl j : Fin m ⊕ Fin m) ((α + β) j - (k j).1)) +
            ∑ j : Fin m, Finsupp.single (Sum.inr j : Fin m ⊕ Fin m) (k j).1) ≠
          α.mapDomain Sum.inl + β.mapDomain Sum.inr := by
        intro heq
        rw [sum_single_inl_add_inr_eq_iff] at heq
        apply hne
        funext j
        exact Fin.ext (heq.2 j)
      simp only [hne_exp, ↓reduceIte]
    · intro hnot; exact (hnot (Finset.mem_univ k₀)).elim
  · rw [MvPolynomial.coeff_monomial]
    simp only [hγ, ↓reduceIte, zero_mul]
    have hsum0 :
        ∑ k : (∀ j : Fin m, Fin (γ j + 1)),
          (MvPolynomial.monomial
            ((∑ j : Fin m, Finsupp.single (Sum.inl j : Fin m ⊕ Fin m) (γ j - (k j).1)) +
              ∑ j : Fin m, Finsupp.single (Sum.inr j : Fin m ⊕ Fin m) (k j).1)
            (Complex.I ^ (∑ j : Fin m, (k j).1) * ∏ j : Fin m, (Nat.choose (γ j) (k j).1 : ℂ))).coeff
            (α.mapDomain Sum.inl + β.mapDomain Sum.inr) = 0 := by
      refine Finset.sum_eq_zero fun k _ => ?_
      rw [MvPolynomial.coeff_monomial]
      have hne_exp :
          ((∑ j : Fin m, Finsupp.single (Sum.inl j : Fin m ⊕ Fin m) (γ j - (k j).1)) +
            ∑ j : Fin m, Finsupp.single (Sum.inr j : Fin m ⊕ Fin m) (k j).1) ≠
          α.mapDomain Sum.inl + β.mapDomain Sum.inr := by
        intro heq
        rw [sum_single_inl_add_inr_eq_iff] at heq
        apply hγ
        ext j
        have hαj := heq.1 j
        have hβj := heq.2 j
        have hkle : (k j).1 ≤ γ j := Nat.lt_succ_iff.mp (k j).2
        rw [Finsupp.add_apply]
        omega
      simp only [hne_exp, ↓reduceIte]
    rw [hsum0, mul_zero]

private lemma complexToRealMap_coeff (m : ℕ) (P : MvPolynomial (Fin m) ℂ) (α β : Fin m →₀ ℕ) :
    (complexToRealMap m P).coeff (α.mapDomain Sum.inl + β.mapDomain Sum.inr) =
      P.coeff (α + β) * Complex.I ^ (∑ j : Fin m, β j) *
        ∏ j : Fin m, (Nat.choose (α j + β j) (β j) : ℂ) := by
  induction P using MvPolynomial.induction_on' with
  | monomial γ c => exact complexToRealMap_coeff_monomial m γ c α β
  | add P Q ihP ihQ =>
    rw [map_add (complexToRealMap m)]
    have hL : (complexToRealMap m P + complexToRealMap m Q).coeff
        (α.mapDomain Sum.inl + β.mapDomain Sum.inr) =
        (complexToRealMap m P).coeff (α.mapDomain Sum.inl + β.mapDomain Sum.inr) +
        (complexToRealMap m Q).coeff (α.mapDomain Sum.inl + β.mapDomain Sum.inr) := by
      simp
    have hR : (P + Q).coeff (α + β) = P.coeff (α + β) + Q.coeff (α + β) := by
      simp
    rw [hL, hR, ihP, ihQ]
    ring

private lemma complex_exponent_2C (B : ℝ) (C_real : ℕ) (hB : 2 ≤ B) (hC : 1 ≤ C_real) :
    B + B * Real.log 2 ≤ 2 * B ∧
    Real.exp (-(B ^ (2 * C_real))) ≤ Real.exp (-((2 * B) ^ C_real)) := by
  have _ := hC
  constructor
  · have hlog2 : Real.log 2 ≤ 1 := by
      have h := Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 2)
      linarith
    nlinarith
  · rw [Real.exp_le_exp, neg_le_neg_iff, pow_mul]
    exact pow_le_pow_left₀ (by linarith) (by nlinarith) C_real

end KZDec.Proofs.C15

namespace KZDec.Proofs

theorem c15_proof :
    (∀ m : ℕ, Function.Injective (complexToRealMap m)) ∧
    (∀ (m : ℕ) (a b : Fin m → ℝ) (P : MvPolynomial (Fin m) ℂ),
      MvPolynomial.aeval (Sum.elim (fun j => (a j : ℂ)) (fun j => (b j : ℂ)))
        (complexToRealMap m P) =
      MvPolynomial.aeval (fun j => (a j : ℂ) + Complex.I * (b j : ℂ)) P) ∧
    (∀ (m : ℕ) (P : MvPolynomial (Fin m) ℂ) (α β : Fin m →₀ ℕ),
      (complexToRealMap m P).coeff (α.mapDomain Sum.inl + β.mapDomain Sum.inr) =
        P.coeff (α + β) * Complex.I ^ (∑ j : Fin m, β j) *
          ∏ j : Fin m, (Nat.choose (α j + β j) (β j) : ℂ)) ∧
    (∀ (B : ℝ) (C_real : ℕ), 2 ≤ B → 1 ≤ C_real →
      B + B * Real.log 2 ≤ 2 * B ∧
      Real.exp (-(B ^ (2 * C_real))) ≤ Real.exp (-((2 * B) ^ C_real))) :=
  ⟨KZDec.Proofs.C15.complexToRealMap_injective,
   KZDec.Proofs.C15.complexToRealMap_aeval,
   KZDec.Proofs.C15.complexToRealMap_coeff,
   KZDec.Proofs.C15.complex_exponent_2C⟩

end KZDec.Proofs
