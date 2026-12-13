-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import Mathlib.RingTheory.MvPolynomial.MonomialOrder
public import Mathlib.Analysis.Complex.Exponential
public import Mathlib.Computability.Partrec
public import Mathlib.ModelTheory.Algebra.Ring.Basic
public import Mathlib.ModelTheory.Order
public import Mathlib.ModelTheory.Semantics

import Mathlib.RingTheory.MvPolynomial.Groebner
import KZDec.Proofs.C17_RationalMoat
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
/-!
# From separation to period relations and ordered-field decisions

Conditional forms of Theorems 1.2 and 1.4(4). The first recovers the unique reduced
Gröbner basis from a finite search and rational samples. The second proves computability
of truth on codes of ordered-ring formulas for a family of real tuples. Separation,
bounds on individual reduced relations, numerical approximation and effective uniform
quantifier elimination enter explicitly. The geometric proof of these bounds and the
construction of the data from raw integrals are outside these comparisons.
-/

@[expose] public section

namespace KZDecRegistry

open MvPolynomial

section Relations
variable {m : ℕ} {K : Type} [Field K]

/-- An individual monic relation with divisibility-minimal leading exponent and
standard tail. All divisibility tests use componentwise order on exponents. -/
def reducedRow (o : MonomialOrder (Fin m)) (I : Ideal (MvPolynomial (Fin m) K))
    (g : MvPolynomial (Fin m) K) : Prop :=
  g ∈ I ∧ o.Monic g ∧
    (∀ f ∈ I, f ≠ 0 → ¬ o.degree f < o.degree g) ∧
    ∀ d ∈ g.support, d ≠ o.degree g → ∀ f ∈ I, f ≠ 0 → ¬ o.degree f ≤ d

/-- Monic generators covering every nonzero leading monomial. No monomial of a
generator is divisible by the leading monomial of another generator. -/
def reducedBasis (o : MonomialOrder (Fin m)) (I : Ideal (MvPolynomial (Fin m) K))
    (G : Finset (MvPolynomial (Fin m) K)) : Prop :=
  Ideal.span (G : Set (MvPolynomial (Fin m) K)) = I ∧
  (∀ f ∈ I, f ≠ 0 → ∃ g ∈ G, o.degree g ≤ o.degree f) ∧
  ∀ g ∈ G, o.Monic g ∧ ∀ h ∈ G, h ≠ g → ∀ d ∈ g.support, ¬ o.degree h ≤ d

/-- Squared rational norm test. The second filter uses only the first filter's
finite output. Equal heads are allowed here. Uniqueness follows by cancellation. -/
noncomputable def recover (o : MonomialOrder (Fin m))
    (pool : Finset (MvPolynomial (Fin m) K))
    (sample : MvPolynomial (Fin m) K → ℚ × ℚ) (δ : ℚ) :
    Finset (MvPolynomial (Fin m) K) :=
  open scoped Classical in
  let S := pool.filter fun f =>
    (sample f).1 ^ 2 + (sample f).2 ^ 2 < (δ / 2) ^ 2
  S.filter fun g => ∀ h ∈ S, ¬ o.degree h < o.degree g ∧
    ∀ d ∈ g.support, d ≠ o.degree g → ¬ o.degree h ≤ d

/-!
Divide a minimal leading monomial by the set of all nonzero relations.
The remainder has only standard monomials, so subtraction gives the required
row even before any coefficient bound or finite enumeration is used.
-/

private theorem row_divides {o : MonomialOrder (Fin m)} {I : Ideal (MvPolynomial (Fin m) K)}
    {f : MvPolynomial (Fin m) K} (hf : f ∈ I) (hne : f ≠ 0) :
    ∃ g, reducedRow o I g ∧ o.degree g ≤ o.degree f := by
  classical
  let D : Set (Fin m →₀ ℕ) :=
    {d | d ≤ o.degree f ∧ ∃ a ∈ I, a ≠ 0 ∧ o.degree a = d}
  obtain ⟨d, ⟨hd, a, ha, hna, had⟩, hmin⟩ :=
    wellFounded_lt.has_min D ⟨o.degree f, le_rfl, f, hf, hne, rfl⟩
  let T := {b : MvPolynomial (Fin m) K | b ∈ I ∧ b ≠ 0}
  have hu : ∀ b ∈ T, IsUnit (o.leadingCoeff b) :=
    fun _ hb => isUnit_iff_ne_zero.mpr (o.leadingCoeff_ne_zero_iff.mpr hb.2)
  obtain ⟨c, r, heq, _, hr⟩ := MonomialOrder.div_set (m := o) hu (monomial d 1)
  let g : MvPolynomial (Fin m) K := monomial d 1 - r
  have hg : g ∈ I := by
    have hspan : g ∈ Ideal.span T := by
      apply (Finsupp.mem_span_iff_linearCombination _ T g).mpr
      exact ⟨c, (eq_sub_iff_add_eq.mpr heq.symm)⟩
    exact (Ideal.span_le.mpr (show T ⊆ I from fun _ h => h.1)) hspan
  have hdnot : d ∉ r.support := fun h => hr d h a ⟨ha, hna⟩ had.le
  have hc : g.coeff d = 1 := by
    simp [g, coeff_monomial, notMem_support_iff.mp hdnot]
  have hgn : g ≠ 0 := by
    intro h
    simp [h] at hc
  have htail : ∀ e ∈ g.support, e ≠ d → e ∈ r.support := by
    intro e he hed
    by_contra h
    apply mem_support_iff.mp he
    simp [g, coeff_monomial, Ne.symm hed, notMem_support_iff.mp h]
  have hgd : o.degree g = d := by
    by_contra h
    exact hr _ (htail _ (o.degree_mem_support hgn) h) g ⟨hg, hgn⟩ le_rfl
  refine ⟨g, ⟨hg, ?_, ?_, ?_⟩, hgd.le.trans hd⟩
  · change g.coeff (o.degree g) = 1
    rwa [hgd]
  · intro b hb hnb hlt
    rw [hgd] at hlt
    exact hmin _ ⟨hlt.le.trans hd, b, hb, hnb, rfl⟩ hlt
  · intro e he hne' b hb hnb
    exact hr _ (htail _ he (hgd ▸ hne')) b ⟨hb, hnb⟩

/-- Two rows cannot have the same head. Their difference would have a leading
monomial in the standard tail of one of them. -/
private theorem row_unique {o : MonomialOrder (Fin m)} {I : Ideal (MvPolynomial (Fin m) K)}
    {g h : MvPolynomial (Fin m) K} (hg : reducedRow o I g) (hh : reducedRow o I h)
    (heq : o.degree g = o.degree h) : g = h := by
  by_contra hne
  have hn := sub_ne_zero.mpr hne
  have hi := I.sub_mem hg.1 hh.1
  let d := o.degree (g - h)
  have hc : (g - h).coeff d ≠ 0 := o.coeff_degree_ne_zero_iff.mpr hn
  rw [coeff_sub] at hc
  have hd : d ≠ o.degree g := by
    intro hd
    apply hc
    rw [hd, hg.2.1.coeff_degree, heq, hh.2.1.coeff_degree, sub_self]
  have hng : d ∉ g.support := fun hs => hg.2.2.2 _ hs hd _ hi hn le_rfl
  have hnh : d ∉ h.support := fun hs =>
    hh.2.2.2 _ hs (hd.trans_eq heq) _ hi hn le_rfl
  exact hc (by rw [notMem_support_iff.mp hng, notMem_support_iff.mp hnh, sub_self])

/-- An exact row list is a reduced basis. Division by its rows leaves zero
remainder for every relation because a nonzero remainder would have a divisor. -/
private theorem basis_of_rows {o : MonomialOrder (Fin m)} {I : Ideal (MvPolynomial (Fin m) K)}
    {G : Finset (MvPolynomial (Fin m) K)} (hG : ∀ g, g ∈ G ↔ reducedRow o I g) :
    reducedBasis o I G := by
  have sub : (G : Set (MvPolynomial (Fin m) K)) ⊆ I :=
    fun g h => ((hG g).mp h).1
  have cover : ∀ f ∈ I, f ≠ 0 → ∃ g ∈ G, o.degree g ≤ o.degree f := by
    intro f hf hn
    obtain ⟨g, hg, hle⟩ := row_divides (o := o) hf hn
    exact ⟨g, (hG g).mpr hg, hle⟩
  refine ⟨le_antisymm (Ideal.span_le.mpr sub) ?_, cover, ?_⟩
  · intro f hf
    have hu : ∀ g ∈ (G : Set (MvPolynomial (Fin m) K)), IsUnit (o.leadingCoeff g) := by
      intro g hg
      rw [((hG g).mp hg).2.1.leadingCoeff_eq_one]
      exact isUnit_one
    obtain ⟨c, r, heq, _, hr⟩ := MonomialOrder.div_set (m := o) hu f
    have hs : f - r ∈ Ideal.span (G : Set (MvPolynomial (Fin m) K)) :=
      (Finsupp.mem_span_iff_linearCombination _ _ _).mpr ⟨c, eq_sub_iff_add_eq.mpr heq.symm⟩
    have hi : r ∈ I := by
      simpa using I.sub_mem hf ((Ideal.span_le.mpr sub) hs)
    have hz : r = 0 := by
      by_contra hn
      obtain ⟨g, hg, hle⟩ := cover r hi hn
      exact hr _ (o.degree_mem_support hn) g hg hle
    simpa [hz] using hs
  · intro g hg
    have hrow := (hG g).mp hg
    refine ⟨hrow.2.1, ?_⟩
    intro h hh hne d hd hle
    have hother := (hG h).mp hh
    by_cases he : d = o.degree g
    · rw [he] at hle
      exact hrow.2.2.1 _ hother.1 hother.2.1.ne_zero
        (lt_of_le_of_ne hle fun e => hne (row_unique hother hrow e))
    · exact hrow.2.2.2 _ hd he _ hother.1 hother.2.1.ne_zero hle

private theorem rows_of_basis {o : MonomialOrder (Fin m)} {I : Ideal (MvPolynomial (Fin m) K)}
    {G : Finset (MvPolynomial (Fin m) K)} (hG : reducedBasis o I G) :
    ∀ g, g ∈ G ↔ reducedRow o I g := by
  have rows : ∀ g ∈ G, reducedRow o I g := by
    intro g hg
    have hm := (hG.2.2 g hg).1
    have hexcl := (hG.2.2 g hg).2
    refine ⟨hG.1 ▸ Ideal.subset_span (show g ∈ (G : Set _) from hg), hm, ?_, ?_⟩
    · intro f hf hn hlt
      obtain ⟨h, hh, hle⟩ := hG.2.1 f hf hn
      have hsm := lt_of_le_of_lt hle hlt
      exact hexcl h hh (fun e => (ne_of_lt hsm) (congrArg o.degree e))
        _ (o.degree_mem_support hm.ne_zero) hsm.le
    · intro d hd he f hf hn hle
      obtain ⟨h, hh, hdiv⟩ := hG.2.1 f hf hn
      have ho := hdiv.trans hle
      by_cases eq : h = g
      · subst h
        exact he (o.toSyn.injective (le_antisymm (o.le_degree hd) (o.toSyn_monotone ho)))
      · exact hexcl h hh eq d hd ho
  intro g
  refine ⟨rows g, fun hg => ?_⟩
  obtain ⟨h, hh, hle⟩ := hG.2.1 g hg.1 hg.2.1.ne_zero
  have hr := rows h hh
  have e := hle.eq_or_lt.resolve_right (hg.2.2.1 h hr.1 hr.2.1.ne_zero)
  rwa [← row_unique hr hg e]

private theorem sample_test {B C : ℕ} (hB : 2 ≤ B) (hC : 1 ≤ C)
    (v : ℂ) (s : ℚ × ℚ) (hGap : v ≠ 0 → Real.exp (-((B : ℝ) ^ C)) ≤ ‖v‖)
    (herr : ‖(s.1 : ℂ) + (s.2 : ℂ) * Complex.I - v‖ < ((3 : ℝ) ^ (B ^ C))⁻¹ / 4) :
    s.1 ^ 2 + s.2 ^ 2 < (((3 : ℚ) ^ (B ^ C))⁻¹ / 2) ^ 2 ↔ v = 0 := by
  have ht := KZDec.Proofs.c17_proof.{0} |>.1 B C hB hC
  rw [← Int.natCast_pow, zpow_neg, zpow_natCast] at ht
  have h := KZDec.Proofs.c17_proof.{0} |>.2.1 _ _ _ ht.1
    (or_iff_not_imp_left.mpr fun h => ht.2.trans_le (hGap h)) herr
  have hv := (h.1.trans h.2).symm
  rw [Complex.sq_norm, Complex.normSq_apply] at hv
  simp only [Complex.add_re, Complex.add_im, Complex.mul_re, Complex.mul_im,
    Complex.ratCast_re, Complex.ratCast_im, Complex.I_re, Complex.I_im, mul_zero, mul_one,
    sub_zero, add_zero, zero_add] at hv
  rw [← pow_two, ← pow_two] at hv
  rw [← hv, ← Rat.cast_lt (K := ℝ)]
  push_cast
  rfl

/-- Theorems 1.2 and 7.3, after convergence and the arithmetic bounds.
Fix a field acting on ℂ, a monomial order, a finite coefficient alphabet and a
finite monic pool covering every monic polynomial of degree at most C over that
alphabet. For every tuple with this bound on individual reduced rows, assume
exponential separation of nonzero pool evaluations and rational complex samples
within δ/4, where δ = 3^(-B^C), B ≥ 2, C ≥ 1. The two finite filters return the
unique reduced Gröbner basis of the entire evaluation kernel. This alternative to
interreduction does not construct the alphabet, isolating boxes or primitive field. -/
theorem recover_period_relation_basis [Algebra K ℂ]
    (o : MonomialOrder (Fin m)) (B C : ℕ) (hB : 2 ≤ B) (hC : 1 ≤ C)
    (alphabet : Finset K) (pool : Finset (MvPolynomial (Fin m) K))
    (hMonic : ∀ g ∈ pool, o.Monic g)
    (hCover : ∀ g : MvPolynomial (Fin m) K, o.Monic g → g.totalDegree ≤ C →
      (∀ d ∈ g.support, g.coeff d ∈ alphabet) → g ∈ pool)
    (p : Fin m → ℂ)
    (hBounds : ∀ g, reducedRow o (RingHom.ker (aeval p)) g →
      g.totalDegree ≤ C ∧ ∀ d ∈ g.support, g.coeff d ∈ alphabet)
    (hGap : ∀ g ∈ pool, aeval p g ≠ 0 → Real.exp (-((B : ℝ) ^ C)) ≤ ‖aeval p g‖)
    (sample : MvPolynomial (Fin m) K → ℚ × ℚ)
    (hSample : ∀ g ∈ pool,
      ‖((sample g).1 : ℂ) + ((sample g).2 : ℂ) * Complex.I - aeval p g‖ <
        ((3 : ℝ) ^ (B ^ C))⁻¹ / 4) :
    ∀ G : Finset (MvPolynomial (Fin m) K),
      reducedBasis o (RingHom.ker (aeval p)) G ↔
        G = recover o pool sample ((3 : ℚ) ^ (B ^ C))⁻¹ := by
  classical
  let I : Ideal (MvPolynomial (Fin m) K) := RingHom.ker (aeval p)
  let S := pool.filter fun f =>
    (sample f).1 ^ 2 + (sample f).2 ^ 2 < (((3 : ℚ) ^ (B ^ C))⁻¹ / 2) ^ 2
  have hS : ∀ g, g ∈ S ↔ g ∈ pool ∧ g ∈ I := by
    intro g
    unfold S
    rw [Finset.mem_filter]
    refine and_congr_right fun hg => ?_
    exact sample_test hB hC (aeval p g) (sample g) (hGap g hg) (hSample g hg)
  have includeRows : ∀ g, reducedRow o I g → g ∈ S := by
    intro g hg
    obtain ⟨hd, ha⟩ := hBounds g hg
    exact (hS g).mpr ⟨hCover g hg.2.1 hd ha, hg.1⟩
  have hR : ∀ g, g ∈ recover o pool sample ((3 : ℚ) ^ (B ^ C))⁻¹ ↔ reducedRow o I g := by
    intro g
    unfold recover
    rw [Finset.mem_filter]
    constructor
    · rintro ⟨hg, tests⟩
      obtain ⟨hp, hi⟩ := (hS g).mp hg
      refine ⟨hi, hMonic g hp, ?_, ?_⟩
      · intro f hf hn hlt
        obtain ⟨b, hb, hle⟩ := row_divides (o := o) hf hn
        exact (tests b (includeRows b hb)).1 (lt_of_le_of_lt hle hlt)
      · intro d hd he f hf hn hle
        obtain ⟨b, hb, hdiv⟩ := row_divides (o := o) hf hn
        exact (tests b (includeRows b hb)).2 d hd he (hdiv.trans hle)
    · intro hg
      refine ⟨includeRows g hg, fun h hh => ?_⟩
      obtain ⟨hp, hi⟩ := (hS h).mp hh
      have hn := (hMonic h hp).ne_zero
      exact ⟨hg.2.2.1 h hi hn, fun d hd he => hg.2.2.2 d hd he h hi hn⟩
  intro G
  constructor
  · intro hb
    exact Finset.ext fun g => (rows_of_basis hb g).trans (hR g).symm
  · rintro rfl
    exact basis_of_rows hR

end Relations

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
