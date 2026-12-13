-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import KZDec.Defs.Basic

/-!
# C20: Primality, Algebraicity, Algebraic Independence, and Field Membership (§8.2(3)–(5), Theorem 1.4(2)–(3))
-/

@[expose] public section

namespace KZDec.Proofs.C20

private lemma algebraic_iff_linear_in_ker {K L : Type*} [Field K] [Field L] [Algebra K L]
    [IsAlgClosed K] {m : ℕ} (p : Fin m → L) (j : Fin m) :
    IsAlgebraic K (p j) ↔
      ∃ α : K, MvPolynomial.X j - MvPolynomial.C α ∈ RingHom.ker (MvPolynomial.aeval p) := by
  constructor
  · intro halg
    have hint : IsIntegral K (p j) := halg.isIntegral
    have hirr : Irreducible (minpoly K (p j)) := minpoly.irreducible hint
    have hdeg : (minpoly K (p j)).degree ≠ 0 := by
      have hpos : 0 < (minpoly K (p j)).natDegree := minpoly.natDegree_pos hint
      intro h0
      have : (minpoly K (p j)).natDegree = 0 :=
        Polynomial.natDegree_eq_zero_iff_degree_le_zero.mpr (by rw [h0])
      omega
    obtain ⟨α, hroot⟩ := IsAlgClosed.exists_root (minpoly K (p j)) hdeg
    have hdvd : Polynomial.X - Polynomial.C α ∣ minpoly K (p j) :=
      Polynomial.dvd_iff_isRoot.mpr hroot
    obtain ⟨r, hr⟩ := hdvd
    have hnotunit : ¬ IsUnit (Polynomial.X - Polynomial.C α) := by
      intro hu
      have h0 := Polynomial.natDegree_eq_zero_of_isUnit hu
      simp at h0
    have hrunit : IsUnit r := (hirr.isUnit_or_isUnit hr).resolve_left hnotunit
    obtain ⟨u, hu_unit, hu_eq⟩ := Polynomial.isUnit_iff.mp hrunit
    have heval : Polynomial.aeval (p j) (minpoly K (p j)) = 0 := minpoly.aeval K (p j)
    rw [hr, ← hu_eq, map_mul, map_sub, Polynomial.aeval_X, Polynomial.aeval_C,
        Polynomial.aeval_C] at heval
    have hu_ne : algebraMap K L u ≠ 0 := by
      intro h0
      exact hu_unit.ne_zero ((algebraMap K L).injective (by simpa using h0))
    have hpj : p j - algebraMap K L α = 0 := (mul_eq_zero.mp heval).resolve_right hu_ne
    refine ⟨α, ?_⟩
    rw [RingHom.mem_ker, map_sub, MvPolynomial.aeval_X, MvPolynomial.aeval_C]
    exact hpj
  · rintro ⟨α, hα⟩
    rw [RingHom.mem_ker, map_sub, MvPolynomial.aeval_X, MvPolynomial.aeval_C, sub_eq_zero] at hα
    rw [hα]
    exact isAlgebraic_algebraMap α

private lemma algebraicIndependent_iff_elim_zero {K L : Type*} [Field K] [Field L] [Algebra K L]
    {m : ℕ} (p : Fin m → L) (S : Set (Fin m)) :
    AlgebraicIndependent K (fun i : S => p i.1) ↔
      ∀ P : MvPolynomial S K,
        MvPolynomial.rename Subtype.val P ∈ RingHom.ker (MvPolynomial.aeval p) → P = 0 := by
  rw [algebraicIndependent_iff_injective_aeval, injective_iff_map_eq_zero]
  constructor
  · intro hinj P hP
    rw [RingHom.mem_ker, MvPolynomial.aeval_rename] at hP
    exact hinj P hP
  · intro h P hP
    apply h P
    rw [RingHom.mem_ker, MvPolynomial.aeval_rename]
    exact hP

private lemma aeval_mem_adjoin {K L : Type*} [Field K] [Field L] [Algebra K L]
    {m : ℕ} (p : Fin m → L) (S : Set (Fin m)) (h : MvPolynomial S K) :
    MvPolynomial.aeval (p ∘ Subtype.val) h ∈ IntermediateField.adjoin K (p '' S) := by
  induction h using MvPolynomial.induction_on with
  | C c =>
    rw [MvPolynomial.aeval_C]
    exact (IntermediateField.adjoin K (p '' S)).algebraMap_mem c
  | add f g ihf ihg =>
    rw [map_add]
    exact (IntermediateField.adjoin K (p '' S)).add_mem ihf ihg
  | mul_X f i ihf =>
    rw [map_mul, MvPolynomial.aeval_X]
    exact (IntermediateField.adjoin K (p '' S)).mul_mem ihf
      (IntermediateField.subset_adjoin K (p '' S) ⟨i.1, i.2, rfl⟩)

private noncomputable def rationalSubfield {K L : Type*} [Field K] [Field L] [Algebra K L]
    {m : ℕ} (p : Fin m → L) (S : Set (Fin m)) : IntermediateField K L where
  carrier := {x : L | ∃ h₀ h₁ : MvPolynomial S K,
    MvPolynomial.aeval (p ∘ Subtype.val) h₁ ≠ 0 ∧
    x = MvPolynomial.aeval (p ∘ Subtype.val) h₀ / MvPolynomial.aeval (p ∘ Subtype.val) h₁}
  algebraMap_mem' c := ⟨MvPolynomial.C c, 1, by simp, by simp⟩
  add_mem' := by
    rintro _ _ ⟨a₀, a₁, ha₁, rfl⟩ ⟨b₀, b₁, hb₁, rfl⟩
    refine ⟨a₀ * b₁ + b₀ * a₁, a₁ * b₁, ?_, ?_⟩
    · rw [map_mul]; exact mul_ne_zero ha₁ hb₁
    · rw [map_add, map_mul, map_mul, map_mul, div_add_div _ _ ha₁ hb₁]
      ring
  mul_mem' := by
    rintro _ _ ⟨a₀, a₁, ha₁, rfl⟩ ⟨b₀, b₁, hb₁, rfl⟩
    refine ⟨a₀ * b₀, a₁ * b₁, ?_, ?_⟩
    · rw [map_mul]; exact mul_ne_zero ha₁ hb₁
    · rw [map_mul, map_mul, div_mul_div_comm]
  inv_mem' := by
    rintro x ⟨a₀, a₁, ha₁, rfl⟩
    by_cases ha₀ : MvPolynomial.aeval (p ∘ Subtype.val) a₀ = 0
    · refine ⟨0, 1, by simp, ?_⟩
      simp [ha₀]
    · refine ⟨a₁, a₀, ha₀, ?_⟩
      rw [inv_div]

private lemma mem_adjoin_iff_rational_relation {K L : Type*} [Field K] [Field L] [Algebra K L]
    {m : ℕ} (p : Fin m → L) (S : Set (Fin m)) (j : Fin m) :
    p j ∈ IntermediateField.adjoin K (p '' S) ↔
      ∃ h₀ h₁ : MvPolynomial S K,
        MvPolynomial.rename Subtype.val h₁ ∉ RingHom.ker (MvPolynomial.aeval p) ∧
        MvPolynomial.rename Subtype.val h₁ * MvPolynomial.X j -
          MvPolynomial.rename Subtype.val h₀ ∈ RingHom.ker (MvPolynomial.aeval p) := by
  constructor
  · intro hmem
    have hle : IntermediateField.adjoin K (p '' S) ≤ rationalSubfield p S := by
      rw [IntermediateField.adjoin_le_iff]
      rintro _ ⟨i, hi, rfl⟩
      exact ⟨MvPolynomial.X ⟨i, hi⟩, 1, by simp, by simp⟩
    obtain ⟨h₀, h₁, hh₁, heq⟩ := hle hmem
    refine ⟨h₀, h₁, ?_, ?_⟩
    · rw [RingHom.mem_ker, MvPolynomial.aeval_rename]
      exact hh₁
    · rw [RingHom.mem_ker, map_sub, map_mul, MvPolynomial.aeval_rename, MvPolynomial.aeval_rename,
          MvPolynomial.aeval_X, heq, mul_div_cancel₀ _ hh₁, sub_self]
  · rintro ⟨h₀, h₁, hh₁, hrel⟩
    rw [RingHom.mem_ker, MvPolynomial.aeval_rename] at hh₁
    rw [RingHom.mem_ker, map_sub, map_mul, MvPolynomial.aeval_rename, MvPolynomial.aeval_rename,
        MvPolynomial.aeval_X, sub_eq_zero] at hrel
    have hpj : p j = MvPolynomial.aeval (p ∘ Subtype.val) h₀ /
        MvPolynomial.aeval (p ∘ Subtype.val) h₁ := by
      rw [eq_div_iff hh₁, mul_comm]
      exact hrel
    rw [hpj]
    exact (IntermediateField.adjoin K (p '' S)).div_mem
      (aeval_mem_adjoin p S h₀) (aeval_mem_adjoin p S h₁)

end KZDec.Proofs.C20

namespace KZDec.Proofs

theorem c20_proof :
    ∀ (K L : Type*) [Field K] [Field L] [Algebra K L] (m : ℕ) (p : Fin m → L),
      let I : Ideal (MvPolynomial (Fin m) K) := RingHom.ker (MvPolynomial.aeval p)
      I.IsPrime ∧
      (IsAlgClosed K → ∀ j : Fin m,
        IsAlgebraic K (p j) ↔ ∃ α : K, MvPolynomial.X j - MvPolynomial.C α ∈ I) ∧
      (∀ S : Set (Fin m),
        AlgebraicIndependent K (fun i : S => p i.1) ↔
          ∀ P : MvPolynomial S K, MvPolynomial.rename Subtype.val P ∈ I → P = 0) ∧
      (∀ (S : Set (Fin m)) (j : Fin m),
        p j ∈ IntermediateField.adjoin K (p '' S) ↔
          ∃ h₀ h₁ : MvPolynomial S K,
            MvPolynomial.rename Subtype.val h₁ ∉ I ∧
            MvPolynomial.rename Subtype.val h₁ * MvPolynomial.X j -
              MvPolynomial.rename Subtype.val h₀ ∈ I) := by
  intro K L _ _ _ m p
  dsimp only
  refine ⟨RingHom.ker_isPrime (MvPolynomial.aeval p).toRingHom,
          fun _ j => KZDec.Proofs.C20.algebraic_iff_linear_in_ker p j,
          fun S => KZDec.Proofs.C20.algebraicIndependent_iff_elim_zero p S,
          fun S j => KZDec.Proofs.C20.mem_adjoin_iff_rational_relation p S j⟩

end KZDec.Proofs
