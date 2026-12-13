-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import Mathlib.RingTheory.MvPolynomial.MonomialOrder
public import Mathlib.Analysis.Complex.Exponential
public import Mathlib.Computability.Partrec
public import Mathlib.ModelTheory.Algebra.Ring.Basic
public import Mathlib.ModelTheory.Order
public import Mathlib.ModelTheory.Semantics

import KZDec.Proofs.C17_RationalMoat
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-!
# Supporting result on coded first-order truth

The calculation uses separate effective elimination and approximation
hypotheses. It is independent of the compared basis recovery theorem.
-/

@[expose] public section

namespace KZDecRegistry

open MvPolynomial
open FirstOrder

noncomputable local instance realRing : Language.ring.Structure ℝ :=
  (FirstOrder.Ring.compatibleRingOfRing ℝ).toStructure

noncomputable local instance realOrder : Language.order.Structure ℝ :=
  FirstOrder.Language.orderStructure ℝ

/-! The truth procedure operates entirely on natural numbers and finite lists.
At precision B^C + 1, nonzero values scale past three. The integer error is at
most one. Comparing the two sample components with a margin of one suffices. -/

private def classify (s : ℕ × ℕ) : ℕ :=
  if s.1 + 1 < s.2 then 0 else if s.2 + 1 < s.1 then 2 else 1

private theorem classify_computable : Computable classify := by
  have h : Primrec classify :=
    Primrec.ite (Primrec.nat_lt.comp (Primrec.succ.comp .fst) .snd)
      (Primrec.const 0)
      (Primrec.ite (Primrec.nat_lt.comp (Primrec.succ.comp .snd) .fst)
        (Primrec.const 2) (Primrec.const 1))
  exact h.to_comp

private theorem classify_correct {B C : ℕ} (hB : 2 ≤ B) (hC : 1 ≤ C)
    (v : ℝ) (s : ℕ × ℕ) (hGap : v ≠ 0 → Real.exp (-((B : ℝ) ^ C)) ≤ |v|)
    (herr : |((s.1 : ℝ) - (s.2 : ℝ)) - 3 ^ (B ^ C + 1) * v| ≤ 1) :
    classify s = if v < 0 then 0 else if v = 0 then 1 else 2 := by
  have big (hne : v ≠ 0) : 3 < (3 : ℝ) ^ (B ^ C + 1) * |v| := by
    have ht := (KZDec.Proofs.c17_proof.{0}.1 B C hB hC).2.trans_le (hGap hne)
    rw [← Int.natCast_pow, zpow_neg, zpow_natCast,
        inv_lt_iff_one_lt_mul₀ (by positivity)] at ht
    rw [pow_succ]
    nlinarith
  rw [abs_le] at herr
  unfold classify
  rcases lt_trichotomy v 0 with hn | he | hp
  · have h := big hn.ne
    rw [abs_of_neg hn, mul_neg] at h
    have hlt : (s.1 : ℝ) + 1 < s.2 := by linarith
    rw [ite_eq_left hn, ite_eq_left (show s.1 + 1 < s.2 by exact_mod_cast hlt)]
  · subst v
    rw [mul_zero, sub_zero] at herr
    have hle : (s.1 : ℝ) ≤ s.2 + 1 := by linarith
    have hge : (s.2 : ℝ) ≤ s.1 + 1 := by linarith
    simp [not_lt.mpr (show s.1 ≤ s.2 + 1 by exact_mod_cast hle),
      not_lt.mpr (show s.2 ≤ s.1 + 1 by exact_mod_cast hge)]
  · have h := big hp.ne'
    rw [abs_of_pos hp] at h
    have hgt : (s.2 : ℝ) + 1 < s.1 := by linarith
    have hlt : s.2 + 1 < s.1 := by exact_mod_cast hgt
    rw [ite_eq_right (not_lt.mpr hp.le), ite_eq_right hp.ne', ite_eq_right (show ¬ s.1 + 1 < s.2 by omega),
      ite_eq_left hlt]

open Computable in
private theorem computable_any {α β : Type} [Primcodable α] [Primcodable β]
    {xs : α → List β} {f : α → β → Bool} (hxs : Computable xs) (hf : Computable₂ f) :
    Computable fun a => (xs a).any (f a) := by
  let step (a : α) (s : ℕ × Bool) :=
    s.2 || (((xs a)[s.1]?).map (f a)).getD false
  have hc : Computable₂ step := by
    have hget : Computable fun p : α × (ℕ × Bool) => (xs p.1)[p.2.1]? :=
      list_getElem?.comp (hxs.comp fst) (fst.comp snd)
    exact (Primrec.or.to_comp.comp (snd.comp snd)
      (option_getD (option_map hget (hf.comp (fst.comp fst) snd).to₂) (const false))).to₂
  apply (nat_rec (list_length.comp hxs) (const false) hc).of_eq
  intro a
  have aux (n : ℕ) :
      Nat.rec (motive := fun _ => Bool) false (fun i b => step a (i,b)) n =
        ((xs a).take n).any (f a) := by
    induction n with
    | zero => rfl
    | succ n ih =>
      simp only [ih, List.take_add_one, List.any_append, step]
      cases (xs a)[n]? <;> simp
  exact (aux (xs a).length).trans (by rw [List.take_length])

open Computable in
private theorem computable_all {α β : Type} [Primcodable α] [Primcodable β]
    {xs : α → List β} {f : α → β → Bool} (hxs : Computable xs) (hf : Computable₂ f) :
    Computable fun a => (xs a).all (f a) := by
  have h := computable_any (f := fun a b => !(f a b)) hxs (Primrec.not.to_comp.comp₂ hf)
  apply (Primrec.not.to_comp.comp h).of_eq
  intro a
  induction xs a with
  | nil => rfl
  | cons x l ih => simp only [List.any_cons, List.all_cons, Bool.not_or, Bool.not_not, ih]

/-- Theorems 1.4(4) and 7.4. Take any surjective formula numbering and a computable
uniform elimination into disjunctions of conjunctions of signed integer polynomials.
Signs 0, 1, 2 mean negative, zero, positive. For a family of real tuples indexed
by natural numbers, assume computable exponential separation budgets (at least two
in base B, with exponent C ≥ 1) and computable integer pairs approximating 3^t
times each atom value to within one, at every precision t. Truth on pairs of input
and formula codes is computable. No sign or zero oracle is given. The real tuple
can list the real and imaginary parts of the period parameters. -/
theorem computable_period_theory {m : ℕ} (p : ℕ → Fin m → ℝ)
    (formula : ℕ → (Language.ring.sum Language.order).Formula (Fin m)) (hAll : Function.Surjective formula)
    (poly : ℕ → MvPolynomial (Fin m) ℤ)
    (qe : ℕ → List (List (ℕ × ℕ))) (hCompQE : Computable qe)
    (hQE : ∀ n (x : Fin m → ℝ), (formula n).Realize x ↔
      ∃ clause ∈ qe n, ∀ a ∈ clause,
        a.2 = if aeval x (poly a.1) < 0 then 0 else if aeval x (poly a.1) = 0 then 1 else 2)
    (B : ℕ × ℕ → ℕ) (C : ℕ → ℕ) (hB : ∀ z, 2 ≤ B z) (hC : ∀ i, 1 ≤ C i)
    (hBudget : Computable fun z : ℕ × ℕ => B z ^ C z.1)
    (hGap : ∀ i j, aeval (p i) (poly j) ≠ 0 →
      Real.exp (-((B (i,j) : ℝ) ^ C i)) ≤ |aeval (p i) (poly j)|)
    (sample : (ℕ × ℕ) × ℕ → ℕ × ℕ) (hComp : Computable sample)
    (hApprox : ∀ i j (t : ℕ), let s := sample ((i,j), t)
      |((s.1 : ℝ) - (s.2 : ℝ)) - 3 ^ t * aeval (p i) (poly j)| ≤ 1) :
    ∃ test : ℕ × ℕ → Bool, Computable test ∧
      (∀ i n, test (i,n) = true ↔ (formula n).Realize (p i)) ∧
      ∀ φ : (Language.ring.sum Language.order).Formula (Fin m), ∃ n, formula n = φ ∧
        ∀ i, test (i,n) = true ↔ φ.Realize (p i) := by
  let sign (z : ℕ × ℕ) := classify (sample (z, B z ^ C z.1 + 1))
  have hc : Computable sign :=
    classify_computable.comp (hComp.comp (Computable.id.pair (Computable.succ.comp hBudget)))
  have correct (i j : ℕ) : sign (i,j) =
      if aeval (p i) (poly j) < 0 then 0 else if aeval (p i) (poly j) = 0 then 1 else 2 :=
    classify_correct (hB (i,j)) (hC i) _ _ (hGap i j) (hApprox i j _)
  let valid (i : ℕ) (a : ℕ × ℕ) := a.2 == sign (i, a.1)
  let test (z : ℕ × ℕ) := (qe z.2).any fun clause => clause.all (valid z.1)
  have ht : Computable test := by
    apply computable_any (xs := fun z : ℕ × ℕ => qe z.2)
      (f := fun z clause => clause.all (valid z.1)) (hCompQE.comp .snd)
    apply Computable₂.mk
    apply computable_all (xs := Prod.snd) (f := fun z : (ℕ × ℕ) × List (ℕ × ℕ) => valid z.1.1) .snd
    apply Computable₂.mk
    exact Primrec.beq.to_comp.comp (Computable.snd.comp .snd)
      (hc.comp (((Computable.fst.comp .fst).comp .fst).pair (Computable.fst.comp .snd)))
  have truth (i n : ℕ) : test (i,n) = true ↔ (formula n).Realize (p i) := by
    rw [hQE]
    simp only [test, valid, List.any_eq_true, List.all_eq_true, beq_iff_eq, correct]
  refine ⟨test, ht, truth, fun φ => ?_⟩
  obtain ⟨n, rfl⟩ := hAll φ
  exact ⟨n, rfl, fun i => truth i n⟩

end KZDecRegistry
