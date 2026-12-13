-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import KZDec.Defs.Basic

@[expose] public section

open scoped BigOperators

namespace KZDec.Proofs

private lemma list_prod_comm_elem {R : Type*} [Ring R] {c : ℕ} (τ : Fin c → R)
    (hcomm : ∀ i j, τ i * τ j = τ j * τ i) (l : List (Fin c)) (i : Fin c) :
    (l.map (fun j => 1 - τ j)).prod * τ i = τ i * (l.map (fun j => 1 - τ j)).prod := by
  induction l with
  | nil => simp
  | cons a tl ih =>
    simp only [List.map_cons, List.prod_cons, mul_assoc, ih]
    have ha : (1 - τ a) * τ i = τ i * (1 - τ a) := by
      rw [sub_mul, mul_sub, one_mul, mul_one, hcomm a i]
    rw [← mul_assoc, ha, mul_assoc]

private lemma list_prod_comm_sub {R : Type*} [Ring R] {c : ℕ} (τ : Fin c → R)
    (hcomm : ∀ i j, τ i * τ j = τ j * τ i) (l : List (Fin c)) (i : Fin c) :
    (l.map (fun j => 1 - τ j)).prod * (1 - τ i) = (1 - τ i) * (l.map (fun j => 1 - τ j)).prod := by
  rw [mul_sub, sub_mul, mul_one, one_mul, list_prod_comm_elem τ hcomm l i]

private lemma list_prod_idem {R : Type*} [Ring R] {c : ℕ} (τ : Fin c → R)
    (hidem : ∀ j, τ j * τ j = τ j) (hcomm : ∀ i j, τ i * τ j = τ j * τ i) (l : List (Fin c)) :
    (l.map (fun j => 1 - τ j)).prod * (l.map (fun j => 1 - τ j)).prod =
      (l.map (fun j => 1 - τ j)).prod := by
  induction l with
  | nil => simp
  | cons a tl ih =>
    simp only [List.map_cons, List.prod_cons]
    have ha_idem : (1 - τ a) * (1 - τ a) = 1 - τ a := by
      rw [mul_sub, sub_mul, sub_mul, one_mul, mul_one, one_mul, hidem a]
      abel
    calc
      (1 - τ a) * (tl.map (fun j => 1 - τ j)).prod *
          ((1 - τ a) * (tl.map (fun j => 1 - τ j)).prod)
        = (1 - τ a) * ((tl.map (fun j => 1 - τ j)).prod * (1 - τ a)) *
            (tl.map (fun j => 1 - τ j)).prod := by simp [mul_assoc]
      _ = (1 - τ a) * ((1 - τ a) * (tl.map (fun j => 1 - τ j)).prod) *
            (tl.map (fun j => 1 - τ j)).prod := by rw [list_prod_comm_sub τ hcomm tl a]
      _ = ((1 - τ a) * (1 - τ a)) *
            ((tl.map (fun j => 1 - τ j)).prod * (tl.map (fun j => 1 - τ j)).prod) := by
            simp [mul_assoc]
      _ = (1 - τ a) * (tl.map (fun j => 1 - τ j)).prod := by rw [ha_idem, ih]

private lemma list_prod_mul_mem {R : Type*} [Ring R] {c : ℕ} (τ : Fin c → R)
    (hidem : ∀ j, τ j * τ j = τ j) (hcomm : ∀ i j, τ i * τ j = τ j * τ i)
    (l : List (Fin c)) {i : Fin c} (hi : i ∈ l) :
    (l.map (fun j => 1 - τ j)).prod * τ i = 0 := by
  induction l with
  | nil => cases hi
  | cons a tl ih =>
    simp only [List.map_cons, List.prod_cons]
    rcases List.mem_cons.mp hi with rfl | htl
    · rw [mul_assoc, list_prod_comm_elem τ hcomm tl i, ← mul_assoc]
      have h0 : (1 - τ i) * τ i = 0 := by rw [sub_mul, one_mul, hidem i, sub_self]
      rw [h0, zero_mul]
    · rw [mul_assoc, ih htl, mul_zero]

theorem c06_proof :
    (∀ D : OrderedCechStageData,
      D.filtIndex (D.stage - 1) (D.col - 1) = D.filtIndex D.stage D.col ∧
      D.filtIndex D.stage D.col + D.col = D.stage) ∧
    (∀ (R : Type*) [Ring R] (c : ℕ) (τ : Fin c → R),
      (∀ j, τ j * τ j = τ j) → (∀ i j, τ i * τ j = τ j * τ i) →
      suspensionProjector τ * suspensionProjector τ = suspensionProjector τ ∧
      (∀ i, suspensionProjector τ * τ i = 0) ∧
      (∀ i, τ i * suspensionProjector τ = 0)) ∧
    (∀ (K : Type*) [Field K] (s : ℕ) (g : Fin s → K),
      ((∃ b : Fin s → K, ∑ j, b j * g j = 1) ↔ ∃ j, g j ≠ 0) ∧
      (∀ b₀ : Fin s → K, (∑ j, b₀ j * g j = 1) →
        ∀ b : Fin s → K, (∑ j, b j * g j = 1) ↔ ∑ j, (b j - b₀ j) * g j = 0)) := by
  refine ⟨?_, ?_, ?_⟩
  · intro D
    rw [D.h_filt_def, D.h_filt_def]
    omega
  · intro R _ c τ hidem hcomm
    refine ⟨list_prod_idem τ hidem hcomm (List.finRange c), ?_, ?_⟩
    · intro i
      exact list_prod_mul_mem τ hidem hcomm (List.finRange c) (List.mem_finRange i)
    · intro i
      unfold suspensionProjector
      rw [← list_prod_comm_elem τ hcomm (List.finRange c) i]
      exact list_prod_mul_mem τ hidem hcomm (List.finRange c) (List.mem_finRange i)
  · intro K _ s g
    refine ⟨?_, ?_⟩
    · constructor
      · rintro ⟨b, hb⟩
        by_contra hall
        push Not at hall
        have h0 : ∑ j : Fin s, b j * g j = 0 :=
          Finset.sum_eq_zero (fun j _ => by rw [hall j, mul_zero])
        rw [h0] at hb
        exact zero_ne_one hb
      · rintro ⟨j₀, hj₀⟩
        classical
        refine ⟨fun j => if j = j₀ then (g j₀)⁻¹ else 0, ?_⟩
        simp [inv_mul_cancel₀ hj₀]
    · intro b₀ hb₀ b
      have hsub : ∑ j : Fin s, (b j - b₀ j) * g j = (∑ j : Fin s, b j * g j) - 1 := by
        simp_rw [sub_mul]
        rw [Finset.sum_sub_distrib, hb₀]
      rw [hsub, sub_eq_zero]

end KZDec.Proofs
