-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import KZDec.Defs.Basic

/-!
# C12: König's Lemma for Binary Trees and Exact Elimination Ideal (§5.3, Proposition 5.3)
-/

@[expose] public section

namespace KZDec.Proofs.C12

private def HasUnboundedExt (T : Set (List Bool)) (w : List Bool) : Prop :=
  ∀ n : ℕ, ∃ u : List Bool, w ++ u ∈ T ∧ n ≤ u.length

private lemma mem_of_hasUnboundedExt {T : Set (List Bool)} (hT : IsPrefixClosed T)
    {w : List Bool} (hw : HasUnboundedExt T w) : w ∈ T := by
  obtain ⟨u, hu, _⟩ := hw 0
  exact hT w u hu

private lemma hasUnboundedExt_split {T : Set (List Bool)} {w : List Bool}
    (hw : HasUnboundedExt T w) :
    HasUnboundedExt T (w ++ [false]) ∨ HasUnboundedExt T (w ++ [true]) := by
  by_contra h
  push Not at h
  rcases h with ⟨hf, ht⟩
  unfold HasUnboundedExt at hf ht
  push Not at hf ht
  obtain ⟨n₀, hn₀⟩ := hf
  obtain ⟨n₁, hn₁⟩ := ht
  obtain ⟨u, huT, hulen⟩ := hw (max n₀ n₁ + 1)
  cases u with
  | nil => simp at hulen
  | cons b u' =>
    have hu'len : max n₀ n₁ ≤ u'.length := by
      simp only [List.length_cons] at hulen
      omega
    have hmem : w ++ [b] ++ u' ∈ T := by simpa [List.append_assoc] using huT
    cases b with
    | false =>
      have hlt := hn₀ u' hmem
      omega
    | true =>
      have hlt := hn₁ u' hmem
      omega

private noncomputable def konigWord (T : Set (List Bool)) : ℕ → List Bool
  | 0 => []
  | n + 1 =>
    let w := konigWord T n
    letI := Classical.dec (HasUnboundedExt T (w ++ [false]))
    if HasUnboundedExt T (w ++ [false]) then w ++ [false] else w ++ [true]

private noncomputable def konigBit (T : Set (List Bool)) (n : ℕ) : Bool :=
  letI := Classical.dec (HasUnboundedExt T (konigWord T n ++ [false]))
  if HasUnboundedExt T (konigWord T n ++ [false]) then false else true

private lemma konigWord_succ (T : Set (List Bool)) (n : ℕ) :
    konigWord T (n + 1) = konigWord T n ++ [konigBit T n] := by
  simp only [konigWord, konigBit]
  split_ifs <;> rfl

private lemma konigWord_eq_ofFn (T : Set (List Bool)) :
    ∀ n : ℕ, List.ofFn (fun i : Fin n => konigBit T i) = konigWord T n
  | 0 => by simp [konigWord]
  | n + 1 => by
    rw [List.ofFn_succ', List.concat_eq_append, konigWord_succ]
    simp only [Fin.val_castSucc, Fin.val_last]
    rw [konigWord_eq_ofFn T n]

private lemma konigWord_unbounded {T : Set (List Bool)}
    (h0 : HasUnboundedExt T []) :
    ∀ n : ℕ, HasUnboundedExt T (konigWord T n)
  | 0 => h0
  | n + 1 => by
    have ih := konigWord_unbounded h0 n
    simp only [konigWord]
    split_ifs with h
    · exact h
    · exact (hasUnboundedExt_split ih).resolve_left h

private lemma konig_depth_and_finite (T : Set (List Bool))
    (hclosed : IsPrefixClosed T) (hno : ¬ HasInfiniteBranch T) :
    (∃ D : ℕ, ∀ w ∈ T, w.length ≤ D) ∧ T.Finite := by
  have hbound : ∃ D : ℕ, ∀ w ∈ T, w.length ≤ D := by
    by_contra h
    push Not at h
    have h0 : HasUnboundedExt T [] := by
      intro n
      obtain ⟨w, hwT, hwlen⟩ := h n
      exact ⟨w, by simpa using hwT, Nat.le_of_lt hwlen⟩
    apply hno
    refine ⟨konigBit T, fun n => ?_⟩
    rw [konigWord_eq_ofFn]
    exact mem_of_hasUnboundedExt hclosed (konigWord_unbounded h0 n)
  refine ⟨hbound, ?_⟩
  obtain ⟨D, hD⟩ := hbound
  let enum : (Σ k : Fin (D + 1), Fin k.1 → Bool) → List Bool := fun p => List.ofFn p.2
  have hsub : T ⊆ Set.range enum := by
    intro w hw
    have hlt : w.length < D + 1 := Nat.lt_succ_of_le (hD w hw)
    refine ⟨⟨⟨w.length, hlt⟩, fun i => w.get i⟩, ?_⟩
    exact List.ofFn_get w
  exact (Set.finite_range enum).subset hsub

private noncomputable def elimEval {K : Type*} [CommRing K] {N m : ℕ}
    (ψ : Fin m → MvPolynomial (Fin N) K) :
    MvPolynomial (Fin N ⊕ Fin m) K →ₐ[K] MvPolynomial (Fin N) K :=
  MvPolynomial.aeval (Sum.elim MvPolynomial.X ψ)

private lemma elimEval_rename_inl {K : Type*} [CommRing K] {N m : ℕ}
    (ψ : Fin m → MvPolynomial (Fin N) K) (Q : MvPolynomial (Fin N) K) :
    elimEval ψ (MvPolynomial.rename Sum.inl Q) = Q := by
  change (elimEval ψ).comp (MvPolynomial.rename Sum.inl) Q = AlgHom.id K _ Q
  congr 1
  apply MvPolynomial.algHom_ext
  intro i
  simp [elimEval]

private lemma elimEval_rename_inr {K : Type*} [CommRing K] {N m : ℕ}
    (ψ : Fin m → MvPolynomial (Fin N) K) (P : MvPolynomial (Fin m) K) :
    elimEval ψ (MvPolynomial.rename Sum.inr P) = MvPolynomial.bind₁ ψ P := by
  change (elimEval ψ).comp (MvPolynomial.rename Sum.inr) P = MvPolynomial.bind₁ ψ P
  congr 1
  apply MvPolynomial.algHom_ext
  intro j
  simp [elimEval]

private lemma mem_elimIdeal_iff {K : Type*} [CommRing K] {N m : ℕ}
    (I_T : Ideal (MvPolynomial (Fin N) K)) (ψ : Fin m → MvPolynomial (Fin N) K)
    (P : MvPolynomial (Fin m) K) :
    MvPolynomial.rename Sum.inr P ∈ elimIdeal I_T ψ ↔ MvPolynomial.bind₁ ψ P ∈ I_T := by
  constructor
  · intro hP
    have hle : elimIdeal I_T ψ ≤ I_T.comap (elimEval ψ).toRingHom := by
      unfold elimIdeal
      refine sup_le ?_ ?_
      · rw [Ideal.map_le_iff_le_comap]
        intro Q hQ
        change elimEval ψ (MvPolynomial.rename Sum.inl Q) ∈ I_T
        rw [elimEval_rename_inl]
        exact hQ
      · rw [Ideal.span_le]
        rintro _ ⟨j, rfl⟩
        change elimEval ψ (MvPolynomial.X (Sum.inr j) - MvPolynomial.rename Sum.inl (ψ j)) ∈ I_T
        rw [map_sub, elimEval_rename_inl]
        simp [elimEval]
    have hmem := hle hP
    change elimEval ψ (MvPolynomial.rename Sum.inr P) ∈ I_T at hmem
    rwa [elimEval_rename_inr] at hmem
  · intro hP
    let J := elimIdeal I_T ψ
    let q : MvPolynomial (Fin N ⊕ Fin m) K →ₐ[K] MvPolynomial (Fin N ⊕ Fin m) K ⧸ J :=
      Ideal.Quotient.mkₐ K J
    have hagree :
        q.comp (MvPolynomial.rename Sum.inr) =
          (q.comp (MvPolynomial.rename Sum.inl)).comp (MvPolynomial.bind₁ ψ) := by
      apply MvPolynomial.algHom_ext
      intro j
      simp only [AlgHom.comp_apply, MvPolynomial.rename_X, MvPolynomial.bind₁_X_right, q]
      change Ideal.Quotient.mk J (MvPolynomial.X (Sum.inr j)) =
        Ideal.Quotient.mk J (MvPolynomial.rename Sum.inl (ψ j))
      rw [Ideal.Quotient.eq]
      exact Ideal.mem_sup_right (Ideal.subset_span ⟨j, rfl⟩)
    have hqeq :
        Ideal.Quotient.mk J (MvPolynomial.rename Sum.inr P) =
          Ideal.Quotient.mk J (MvPolynomial.rename Sum.inl (MvPolynomial.bind₁ ψ P)) := by
      simpa [q] using congrArg (fun f => f P) hagree
    have hinJ : MvPolynomial.rename Sum.inl (MvPolynomial.bind₁ ψ P) ∈ J :=
      Ideal.mem_sup_left (Ideal.mem_map_of_mem _ hP)
    rw [Ideal.Quotient.eq_zero_iff_mem.mpr hinJ] at hqeq
    exact Ideal.Quotient.eq_zero_iff_mem.mp hqeq

end KZDec.Proofs.C12

namespace KZDec.Proofs

theorem c12_proof :
    (∀ T : Set (List Bool), IsPrefixClosed T → ¬ HasInfiniteBranch T →
      (∃ D : ℕ, ∀ w ∈ T, w.length ≤ D) ∧ T.Finite) ∧
    (∀ (K : Type*) [CommRing K] (N m : ℕ)
      (I_T : Ideal (MvPolynomial (Fin N) K)) (ψ : Fin m → MvPolynomial (Fin N) K)
      (P : MvPolynomial (Fin m) K),
      MvPolynomial.rename Sum.inr P ∈ elimIdeal I_T ψ ↔ MvPolynomial.bind₁ ψ P ∈ I_T) :=
  ⟨KZDec.Proofs.C12.konig_depth_and_finite,
   fun _ _ _ _ I_T ψ P => KZDec.Proofs.C12.mem_elimIdeal_iff I_T ψ P⟩

end KZDec.Proofs
