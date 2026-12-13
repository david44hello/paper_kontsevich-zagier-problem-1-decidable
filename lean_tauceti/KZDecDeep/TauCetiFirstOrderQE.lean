-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import TauCeti.Geometry.RealAlgebraic.CAD.Existence
public import TauCeti.Geometry.RealAlgebraic.Semialgebraic.Basic
public import TauCeti.Geometry.RealAlgebraic.Semialgebraic.Formula
public import TauCeti.Geometry.RealAlgebraic.Semialgebraic.Image
public import TauCeti.Geometry.RealAlgebraic.Semialgebraic.QuantifierElimination
public import TauCeti.ModelTheory.Algebra.OrderedRing.MvPolynomial
public import Mathlib.MeasureTheory.Integral.Bochner.Set
public import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar
public import Mathlib.MeasureTheory.Measure.Prod
public import Mathlib.Topology.Algebra.Polynomial

/-!
# First-Order Tarski–Seidenberg Quantifier Elimination & Semialgebraic Hypographs via `TauCeti`

This module formalizes real-algebraic quantifier elimination, derived sign certification, Borel
measurability, and semialgebraic hypograph reduction on top of `TauCeti`'s cylindrical algebraic
decomposition (`CAD.Existence`) and ordered-ring model theory (`Semialgebraic.Formula`,
`Semialgebraic.QuantifierElimination`):

1. **Real ordered-ring first-order structure & noncomputable semantic QF compiler (`compileQF`):**
   Every quantifier-free formula `φ : (Language.ring.sum Language.order).Formula (Fin m)` translates
   semantically into a Boolean combination of integer polynomial zero/positivity atoms
   `QFPolyFormula ℤ m` (`evalQFPoly_compileQF_iff`).
2. **Exact decidability from the relation ideal `ker(aeval p)` + certified rational approximations
   alone (`derivedIsPos`, `decideQF_from_ideal_and_approx`):**
   Given ONLY membership in `ker(aeval p : MvPolynomial (Fin m) ℤ →+* ℝ)` and a certified rational
   approximation oracle `|aeval p P - approx P N| < 2^{-N}`, we discharge the positivity oracle
   entirely via `Nat.find` on the decidable rational gap test `2^{-N} < |approx P N|` and obtain an
   exact truth decision for every quantifier-free ordered-ring formula at `p`.
3. **Unconditional real-parameter Tarski–Seidenberg Quantifier Elimination on `ℝ`
   (`firstOrder_isSemialgebraic`, `isSemialgebraic_exists_realQFPoly`,
   `firstOrder_tarski_seidenberg_qe`):**
   Via `TauCeti.Geometry.RealAlgebraic.CAD.Existence`, every first-order formula
   `φ : (Language.ring.sum Language.order).Formula (Fin m)` defines a `TauCeti.IsSemialgebraic`
   subset of `ℝ^m` and is equivalent across all `v : Fin m → ℝ` to a quantifier-free real polynomial
   formula `ψ : QFPolyFormula ℝ m` and to a quantifier-free ordered-ring formula with real
   parameters. (Parameter-free integer-coefficient elimination is treated separately in
   `KZDecDeep.TauCetiIntegerQE`.)
4. **Borel measurability of all `TauCeti` semialgebraic sets over arbitrary finite index types:**
   Every `TauCeti.IsSemialgebraic` set in `σ → ℝ` (`[Fintype σ]`) is Borel measurable
   (`isSemialgebraic_measurableSet`), hence every first-order definable subset of `ℝ^n` is
   measurable.
5. **Semialgebraic hypographs, projections, existential graph closure & Tonelli reduction:**
   For any `TauCeti.IsSemialgebraic` domain `G ⊆ ℝ^n` and rational integrand `f = P / Q` with
   denominator `Q` nonvanishing on `G`, both `posHypographVec G f` and `negHypographVec G f` in
   `ℝ^{n+1}` are `TauCeti.IsSemialgebraic`, BOTH projections `Fin.tail '' posHypographVec G f` and
   `Fin.tail '' negHypographVec G f` are `TauCeti.IsSemialgebraic`, arbitrary semialgebraic graphs
   are closed under existential projection (`semialgebraic_graph_existential_closure`), and the
   hypograph Lebesgue volumes obey the exact Tonelli integral identities
   (`semialgebraic_rational_hypograph_tonelli`).
6. **Complex-to-real semialgebraic and Borel-measurable zero locus
   (`complex_eval_zero_isSemialgebraic`)** and **existential CAD finite sign-vector decomposition
   (`cad_finite_sign_patterns`)**.
-/

@[expose] public section

open FirstOrder FirstOrder.Language MvPolynomial MeasureTheory Set TauCeti
open scoped BigOperators

namespace KZDecDeep.FirstOrderQE

/-! ### 1. Standard Ordered-Ring First-Order Structure on `ℝ` -/

abbrev LOrdRing : Language := Language.ring.sum Language.order

noncomputable local instance realRingStructure : Language.ring.Structure ℝ :=
  FirstOrder.Ring.compatibleRingOfRing ℝ |>.toStructure

noncomputable local instance realCompatibleRing : FirstOrder.Ring.CompatibleRing ℝ :=
  FirstOrder.Ring.compatibleRingOfRing ℝ

noncomputable local instance realOrderStructure : Language.order.Structure ℝ :=
  FirstOrder.Language.orderStructure ℝ

local instance realOrderedStructure : LOrdRing.OrderedStructure ℝ :=
  ⟨fun _ => Iff.rfl⟩

/-! ### 2. Quantifier-Free Polynomial Formulas over Any Coefficient Ring `R` -/

inductive QFPolyFormula (R : Type*) [CommSemiring R] (m : ℕ) where
  | polyEqZero (P : MvPolynomial (Fin m) R) : QFPolyFormula R m
  | polyPos (P : MvPolynomial (Fin m) R) : QFPolyFormula R m
  | bot : QFPolyFormula R m
  | neg (φ : QFPolyFormula R m) : QFPolyFormula R m
  | conj (φ ψ : QFPolyFormula R m) : QFPolyFormula R m
  | disj (φ ψ : QFPolyFormula R m) : QFPolyFormula R m

def evalQFPoly {R : Type*} [CommRing R] [Algebra R ℝ] {m : ℕ}
    (p : Fin m → ℝ) : QFPolyFormula R m → Prop
  | .polyEqZero P => MvPolynomial.aeval p P = 0
  | .polyPos P => 0 < MvPolynomial.aeval p P
  | .bot => False
  | .neg φ => ¬ evalQFPoly p φ
  | .conj φ ψ => evalQFPoly p φ ∧ evalQFPoly p ψ
  | .disj φ ψ => evalQFPoly p φ ∨ evalQFPoly p ψ

def decideQFPoly {R : Type*} [CommSemiring R] {m : ℕ}
    (isZero isPos : MvPolynomial (Fin m) R → Bool) : QFPolyFormula R m → Bool
  | .polyEqZero P => isZero P
  | .polyPos P => if isZero P then false else isPos P
  | .bot => false
  | .neg φ => !(decideQFPoly isZero isPos φ)
  | .conj φ ψ => decideQFPoly isZero isPos φ && decideQFPoly isZero isPos ψ
  | .disj φ ψ => decideQFPoly isZero isPos φ || decideQFPoly isZero isPos ψ

theorem decideQFPoly_sound_complete {R : Type*} [CommRing R] [Algebra R ℝ] {m : ℕ}
    (p : Fin m → ℝ) (isZero isPos : MvPolynomial (Fin m) R → Bool)
    (hZero : ∀ P, isZero P = true ↔ MvPolynomial.aeval p P = 0)
    (hPos : ∀ P, MvPolynomial.aeval p P ≠ 0 → (isPos P = true ↔ 0 < MvPolynomial.aeval p P)) :
    ∀ φ : QFPolyFormula R m, decideQFPoly isZero isPos φ = true ↔ evalQFPoly p φ := by
  intro φ
  induction φ with
  | polyEqZero P => exact hZero P
  | polyPos P =>
    simp only [decideQFPoly, evalQFPoly]
    cases hz : isZero P
    · simp only [Bool.false_eq_true, ↓reduceIte]
      have hne : MvPolynomial.aeval p P ≠ 0 := by
        intro h0
        have := (hZero P).2 h0
        rw [hz] at this
        exact Bool.false_ne_true this
      exact hPos P hne
    · simp only [↓reduceIte, Bool.false_eq_true, false_iff]
      have h0 : MvPolynomial.aeval p P = 0 := (hZero P).1 hz
      rw [h0]
      exact lt_irrefl 0
  | bot => simp [decideQFPoly, evalQFPoly]
  | neg φ ih =>
    simp only [decideQFPoly, evalQFPoly]
    cases h : decideQFPoly isZero isPos φ <;> simp_all
  | conj φ ψ ih₁ ih₂ => simp [decideQFPoly, evalQFPoly, ih₁, ih₂]
  | disj φ ψ ih₁ ih₂ => simp [decideQFPoly, evalQFPoly, ih₁, ih₂]

/-! ### 3. Noncomputable Semantic Compiler from Quantifier-Free First-Order Ordered-Ring Formulas -/

/-- Translate a term of `LOrdRing` with free variables `Fin m ⊕ Fin 0` into `ℤ[T₁, …, Tₘ]`. -/
noncomputable def termToIntPoly {m : ℕ}
    (t : LOrdRing.Term (Fin m ⊕ Fin 0)) : MvPolynomial (Fin m) ℤ :=
  (t.relabel (Sum.elim id finZeroElim)).toMvPolynomial

private lemma termToIntPoly_realize {m : ℕ} (p : Fin m → ℝ) (xs : Fin 0 → ℝ)
    (t : LOrdRing.Term (Fin m ⊕ Fin 0)) :
    MvPolynomial.aeval p (termToIntPoly t) = t.realize (Sum.elim p xs) := by
  unfold termToIntPoly
  have h1 := FirstOrder.Language.Term.realize_eq_aeval_toMvPolynomial (R := ℝ)
    (t.relabel (Sum.elim id finZeroElim)) p
  rw [FirstOrder.Language.Term.realize_relabel] at h1
  rw [← h1]
  congr 1
  ext (i | j)
  · rfl
  · exact Fin.elim0 j

/-- Compile any quantifier-free ordered-ring formula with `m` free variables directly into
`QFPolyFormula ℤ m`. -/
noncomputable def compileQF {m : ℕ} : LOrdRing.Formula (Fin m) → QFPolyFormula ℤ m
  | .falsum => .bot
  | .equal t₁ t₂ => .polyEqZero (termToIntPoly t₁ - termToIntPoly t₂)
  | .rel (Sum.inl r) _ => nomatch r
  | .rel (Sum.inr r) ts =>
    match r with
    | .le => .neg (.polyPos (termToIntPoly (ts 0) - termToIntPoly (ts 1)))
  | .imp φ ψ => .disj (.neg (compileQF φ)) (compileQF ψ)
  | .all _ => .bot

/-- Exact semantic faithfulness of `compileQF` on Mathlib's `FirstOrder.Language.Formula.Realize`
for every quantifier-free ordered-ring formula. -/
theorem evalQFPoly_compileQF_iff {m : ℕ} (p : Fin m → ℝ)
    {φ : LOrdRing.Formula (Fin m)} (hφ : φ.IsQF) :
    evalQFPoly p (compileQF φ) ↔ φ.Realize p := by
  induction hφ with
  | falsum => simp [compileQF, evalQFPoly, Formula.Realize, BoundedFormula.Realize]
  | of_isAtomic ha =>
    cases ha with
    | equal t₁ t₂ =>
      rw [Term.bdEqual]
      simp only [compileQF, evalQFPoly, map_sub, sub_eq_zero, Formula.Realize,
        BoundedFormula.Realize]
      rw [termToIntPoly_realize p _ t₁, termToIntPoly_realize p _ t₂]
    | rel r ts =>
      rcases r with r | r
      · exact nomatch r
      · cases r
        change evalQFPoly p (compileQF (BoundedFormula.rel (Sum.inr Language.orderRel.le) ts)) ↔
          Formula.Realize (BoundedFormula.rel (Sum.inr Language.orderRel.le) ts) p
        simp only [compileQF, evalQFPoly, map_sub, sub_pos, not_lt, Formula.Realize,
          BoundedFormula.Realize]
        rw [termToIntPoly_realize p (@default (Fin 0 → ℝ) Unique.instInhabited) (ts 0),
          termToIntPoly_realize p (@default (Fin 0 → ℝ) Unique.instInhabited) (ts 1)]
        exact (relMap_leSymb (L := LOrdRing)
          (fun i => (ts i).realize (Sum.elim p (@default (Fin 0 → ℝ) Unique.instInhabited)))).symm
  | imp _ _ ih₁ ih₂ =>
    simp only [compileQF, evalQFPoly, ih₁, ih₂, Formula.Realize, BoundedFormula.Realize]
    tauto

/-! ### 4. Sign Certification from Relation Ideal + Certified Rational Approximations -/

/-- Certified rational approximation of a nonzero real value `v` eventually detects its exact sign
via the decidable rational test `2^{-N} < |r|`. -/
theorem certified_sign_refinement (v : ℝ) (approx : ℕ → ℚ)
    (happrox : ∀ N : ℕ, |v - (approx N : ℝ)| < (2 : ℝ) ^ (-(N : ℤ))) :
    (∀ N : ℕ, (2 : ℚ) ^ (-(N : ℤ)) < |approx N| →
      v ≠ 0 ∧ (0 < v ↔ (0 : ℚ) < approx N)) ∧
    (v ≠ 0 → ∃ N : ℕ, (2 : ℚ) ^ (-(N : ℤ)) < |approx N| ∧ (0 < v ↔ (0 : ℚ) < approx N)) := by
  have hcert : ∀ N : ℕ, (2 : ℚ) ^ (-(N : ℤ)) < |approx N| →
      v ≠ 0 ∧ (0 < v ↔ (0 : ℚ) < approx N) := by
    intro N hgap
    have hgapR : (2 : ℝ) ^ (-(N : ℤ)) < |(approx N : ℝ)| := by
      have hcast := (Rat.cast_lt (K := ℝ)).2 hgap
      simpa [Rat.cast_abs, Rat.cast_zpow] using hcast
    have herr := happrox N
    have hv_abs : 0 < |v| := by
      have htri : |(approx N : ℝ)| - |v - (approx N : ℝ)| ≤ |v| := by
        have := abs_sub_abs_le_abs_sub (approx N : ℝ) v
        rw [abs_sub_comm] at this
        linarith
      linarith
    have hv_ne : v ≠ 0 := abs_pos.mp hv_abs
    refine ⟨hv_ne, ?_⟩
    rw [abs_lt] at herr
    constructor
    · intro hvpos
      by_contra hle
      have hnonpos : (approx N : ℝ) ≤ 0 := by exact_mod_cast (not_lt.mp hle)
      rw [abs_of_nonpos hnonpos] at hgapR
      linarith
    · intro hrpos
      have hrposR : (0 : ℝ) < (approx N : ℝ) := by exact_mod_cast hrpos
      rw [abs_of_pos hrposR] at hgapR
      linarith
  refine ⟨hcert, ?_⟩
  intro hv_ne
  have hv_pos : 0 < |v| := abs_pos.mpr hv_ne
  obtain ⟨N, hN⟩ := exists_pow_lt_of_lt_one (half_pos hv_pos) (by norm_num : (1 / 2 : ℝ) < 1)
  have hpow : (2 : ℝ) ^ (-(N : ℤ)) = (1 / 2 : ℝ) ^ N := by
    rw [zpow_neg, zpow_natCast, one_div, inv_pow]
  have h2 : 2 * (2 : ℝ) ^ (-(N : ℤ)) < |v| := by
    rw [hpow]
    linarith
  have herr := happrox N
  have hgapR : (2 : ℝ) ^ (-(N : ℤ)) < |(approx N : ℝ)| := by
    have htri : |v| - |v - (approx N : ℝ)| ≤ |(approx N : ℝ)| := by
      have := abs_sub_abs_le_abs_sub v (approx N : ℝ)
      linarith
    linarith
  have hgapQ : (2 : ℚ) ^ (-(N : ℤ)) < |approx N| := by
    have hcast : (((2 : ℚ) ^ (-(N : ℤ)) : ℚ) : ℝ) < ((|approx N| : ℚ) : ℝ) := by
      simpa [Rat.cast_abs, Rat.cast_zpow] using hgapR
    exact (Rat.cast_lt (K := ℝ)).1 hcast
  exact ⟨N, hgapQ, (hcert N hgapQ).2⟩

/-- Derived sign test constructed purely from `isZero` (`ker(aeval p)`) and certified rational
approximations `approx` via `Nat.find` on the decidable rational gap test `2^{-N} < |approx P N|`. -/
noncomputable def derivedIsPos {m : ℕ} (p : Fin m → ℝ)
    (approx : MvPolynomial (Fin m) ℤ → ℕ → ℚ)
    (happrox : ∀ P N, |MvPolynomial.aeval p P - (approx P N : ℝ)| < (2 : ℝ) ^ (-(N : ℤ)))
    (isZero : MvPolynomial (Fin m) ℤ → Bool)
    (hZero : ∀ P, isZero P = true ↔ P ∈ RingHom.ker (MvPolynomial.aeval p))
    (P : MvPolynomial (Fin m) ℤ) : Bool :=
  if hz : isZero P = true then false
  else
    have hne : MvPolynomial.aeval p P ≠ 0 := by
      intro h0
      exact hz ((hZero P).2 (by simpa [RingHom.mem_ker] using h0))
    letI : DecidablePred (fun N : ℕ => (2 : ℚ) ^ (-(N : ℤ)) < |approx P N|) :=
      fun _ => inferInstance
    let N := Nat.find (show ∃ N : ℕ, (2 : ℚ) ^ (-(N : ℤ)) < |approx P N| from by
      obtain ⟨N, hgap, _⟩ := (certified_sign_refinement (MvPolynomial.aeval p P) (approx P) (happrox P)).2 hne
      exact ⟨N, hgap⟩)
    decide ((0 : ℚ) < approx P N)

/-- `derivedIsPos` certifies the exact sign of every nonzero polynomial `P ∉ ker(aeval p)` directly
from the first rational precision `N` where `2^{-N} < |approx P N|`. -/
theorem derivedIsPos_spec {m : ℕ} (p : Fin m → ℝ)
    (approx : MvPolynomial (Fin m) ℤ → ℕ → ℚ)
    (happrox : ∀ P N, |MvPolynomial.aeval p P - (approx P N : ℝ)| < (2 : ℝ) ^ (-(N : ℤ)))
    (isZero : MvPolynomial (Fin m) ℤ → Bool)
    (hZero : ∀ P, isZero P = true ↔ P ∈ RingHom.ker (MvPolynomial.aeval p))
    (P : MvPolynomial (Fin m) ℤ) (hne : MvPolynomial.aeval p P ≠ 0) :
    (derivedIsPos p approx happrox isZero hZero P = true ↔ 0 < MvPolynomial.aeval p P) ∧
    ∃ N : ℕ, (2 : ℚ) ^ (-(N : ℤ)) < |approx P N| ∧
      (derivedIsPos p approx happrox isZero hZero P = true ↔ (0 : ℚ) < approx P N) := by
  have hz : isZero P ≠ true := by
    intro ht
    have hmem : P ∈ RingHom.ker (MvPolynomial.aeval p) := (hZero P).1 ht
    exact hne (by simpa [RingHom.mem_ker] using hmem)
  have hex : ∃ N : ℕ, (2 : ℚ) ^ (-(N : ℤ)) < |approx P N| := by
    obtain ⟨N, hgap, _⟩ := (certified_sign_refinement (MvPolynomial.aeval p P) (approx P) (happrox P)).2 hne
    exact ⟨N, hgap⟩
  let N := Nat.find hex
  have hgap : (2 : ℚ) ^ (-(N : ℤ)) < |approx P N| := Nat.find_spec hex
  have hval : derivedIsPos p approx happrox isZero hZero P = decide ((0 : ℚ) < approx P N) := by
    unfold derivedIsPos
    simp [hz, N]
  have hcert := (certified_sign_refinement (MvPolynomial.aeval p P) (approx P) (happrox P)).1 N hgap
  refine ⟨?_, ⟨N, hgap, ?_⟩⟩
  · rw [hval, decide_eq_true_eq]
    exact hcert.2.symm
  · rw [hval, decide_eq_true_eq]

/-- **Exact QF Decision from Relation Ideal `ker(aeval p)` + Certified Rational Approximations Alone:**
Discharges the sign oracle `isPos` completely via `derivedIsPos` (`Nat.find` on the decidable
rational gap test `2^{-N} < |approx P N|`). Any quantifier-free first-order ordered-ring formula at
`p : Fin m → ℝ` is decided solely from `isZero` (`ker(aeval p)`) and `approx`. -/
theorem decideQF_from_ideal_and_approx {m : ℕ} (p : Fin m → ℝ)
    (approx : MvPolynomial (Fin m) ℤ → ℕ → ℚ)
    (happrox : ∀ P N, |MvPolynomial.aeval p P - (approx P N : ℝ)| < (2 : ℝ) ^ (-(N : ℤ)))
    (isZero : MvPolynomial (Fin m) ℤ → Bool)
    (hZero : ∀ P, isZero P = true ↔ P ∈ RingHom.ker (MvPolynomial.aeval p))
    (φ : LOrdRing.Formula (Fin m)) (hφ : φ.IsQF) :
    decideQFPoly isZero (derivedIsPos p approx happrox isZero hZero) (compileQF φ) = true ↔
      φ.Realize p := by
  rw [decideQFPoly_sound_complete p isZero (derivedIsPos p approx happrox isZero hZero)]
  · exact evalQFPoly_compileQF_iff p hφ
  · intro P
    simpa [RingHom.mem_ker] using hZero P
  · intro P hne
    exact (derivedIsPos_spec p approx happrox isZero hZero P hne).1

/-! ### 5. Unconditional Tarski–Seidenberg Quantifier Elimination on `ℝ` via `TauCeti` CAD -/

/-- Every first-order formula `φ` (with arbitrary quantifiers!) in the language of ordered rings
over `ℝ` defines a `TauCeti.IsSemialgebraic` subset of `ℝ^m`. -/
theorem firstOrder_isSemialgebraic {m : ℕ} (φ : LOrdRing.Formula (Fin m)) :
    TauCeti.IsSemialgebraic {v : Fin m → ℝ | φ.Realize v} :=
  FirstOrder.Language.Formula.isSemialgebraic_setOf_realize (R := ℝ) φ

/-- Every `TauCeti.IsSemialgebraic` set in `ℝ^m` is cut out by a `QFPolyFormula ℝ m`. -/
theorem isSemialgebraic_exists_realQFPoly {m : ℕ} {s : Set (Fin m → ℝ)}
    (hs : TauCeti.IsSemialgebraic s) :
    ∃ ψ : QFPolyFormula ℝ m, ∀ v : Fin m → ℝ, evalQFPoly v ψ ↔ v ∈ s := by
  refine hs.induction (motive := fun s => ∃ ψ : QFPolyFormula ℝ m, ∀ v : Fin m → ℝ, evalQFPoly v ψ ↔ v ∈ s)
    ?_ ?_ ?_ ?_ ?_
  · intro P
    refine ⟨.polyEqZero P, fun v => ?_⟩
    change MvPolynomial.aeval v P = 0 ↔ MvPolynomial.eval v P = 0
    rw [MvPolynomial.aeval_def, Algebra.algebraMap_self]
    rfl
  · intro P
    refine ⟨.polyPos P, fun v => ?_⟩
    change 0 < MvPolynomial.aeval v P ↔ 0 < MvPolynomial.eval v P
    rw [MvPolynomial.aeval_def, Algebra.algebraMap_self]
    rfl
  · exact ⟨.bot, fun _ => by simp [evalQFPoly]⟩
  · intro s _ ih
    obtain ⟨ψ, hψ⟩ := ih
    exact ⟨.neg ψ, fun v => by simp [evalQFPoly, hψ v]⟩
  · intro s t _ _ ihs iht
    obtain ⟨ψ₁, hψ₁⟩ := ihs
    obtain ⟨ψ₂, hψ₂⟩ := iht
    exact ⟨.disj ψ₁ ψ₂, fun v => by simp [evalQFPoly, hψ₁ v, hψ₂ v]⟩

/-- **Unconditional Tarski–Seidenberg Quantifier Elimination (Theorem 7.4 / Theorem 1.4(4)):**
For EVERY first-order formula `φ` (with arbitrary quantifiers `∀`, `∃`) in `(+, ·, ≤)` over `ℝ`,
there exists a quantifier-free polynomial formula `ψ : QFPolyFormula ℝ m` equivalent to `φ` on all
of `ℝ^m` (and in particular at every period tuple `p : Fin m → ℝ`), AND a quantifier-free
first-order formula `χ` with real parameters equivalent to `φ` everywhere. -/
theorem firstOrder_tarski_seidenberg_qe {m : ℕ} (φ : LOrdRing.Formula (Fin m)) :
    (∃ ψ : QFPolyFormula ℝ m, ∀ v : Fin m → ℝ, evalQFPoly v ψ ↔ φ.Realize v) ∧
    (∃ χ : LOrdRing.Formula (ℝ ⊕ Fin m), χ.IsQF ∧
      ∀ v : Fin m → ℝ, χ.Realize (Sum.elim id v) ↔ φ.Realize v) := by
  refine ⟨isSemialgebraic_exists_realQFPoly (firstOrder_isSemialgebraic φ), ?_⟩
  obtain ⟨χ, hχ, heq⟩ :=
    TauCeti.exists_isQF_realize_iff (R := ℝ) (σ := Fin m) (φ.relabel Sum.inr)
  refine ⟨χ, hχ, fun v => ?_⟩
  have hv := (heq v).symm
  simpa [Formula.realize_relabel] using hv

/-- **Conditional Integer-QE Decidability Bridge (with Discharged Sign Oracle):**
For any first-order formula `φ` supplied with an integer-coefficient quantifier-free equivalent
`ψ : QFPolyFormula ℤ m`, deciding `φ.Realize p` at a period tuple `p` reduces solely to
relation-ideal membership `ker(aeval p)` plus certified rational approximations (with `isPos`
derived via `derivedIsPos`). -/
theorem thm7_4_decide_from_ideal_and_approx {m : ℕ} (p : Fin m → ℝ)
    (φ : LOrdRing.Formula (Fin m)) (ψ : QFPolyFormula ℤ m)
    (hQE : ∀ v : Fin m → ℝ, evalQFPoly v ψ ↔ φ.Realize v)
    (approx : MvPolynomial (Fin m) ℤ → ℕ → ℚ)
    (happrox : ∀ P N, |MvPolynomial.aeval p P - (approx P N : ℝ)| < (2 : ℝ) ^ (-(N : ℤ)))
    (isZero : MvPolynomial (Fin m) ℤ → Bool)
    (hZero : ∀ P, isZero P = true ↔ P ∈ RingHom.ker (MvPolynomial.aeval p)) :
    decideQFPoly isZero (derivedIsPos p approx happrox isZero hZero) ψ = true ↔ φ.Realize p := by
  rw [← hQE p]
  refine decideQFPoly_sound_complete p isZero (derivedIsPos p approx happrox isZero hZero) ?_ ?_ ψ
  · intro P; simpa [RingHom.mem_ker] using hZero P
  · intro P hne
    exact (derivedIsPos_spec p approx happrox isZero hZero P hne).1

/-! ### 6. Borel Measurability of All `TauCeti` Semialgebraic and First-Order Definable Sets -/

/-- Every `TauCeti.IsSemialgebraic` subset of `σ → ℝ` (for any finite index type `σ`) is Borel
measurable. -/
theorem isSemialgebraic_measurableSet {σ : Type*} [Fintype σ] {s : Set (σ → ℝ)}
    (hs : TauCeti.IsSemialgebraic s) : MeasurableSet s := by
  refine hs.induction (motive := fun s => MeasurableSet s) ?_ ?_ ?_ ?_ ?_
  · intro P
    exact (isClosed_eq (MvPolynomial.continuous_eval P) continuous_const).measurableSet
  · intro P
    exact (isOpen_lt continuous_const (MvPolynomial.continuous_eval P)).measurableSet
  · exact MeasurableSet.empty
  · intro _ _ ih
    exact ih.compl
  · intro _ _ _ _ ihs iht
    exact ihs.union iht

/-- Every first-order definable subset of `ℝ^n` in `(+, ·, ≤)` is Borel measurable. -/
theorem firstOrder_measurableSet {n : ℕ} (φ : LOrdRing.Formula (Fin n)) :
    MeasurableSet {v : Fin n → ℝ | φ.Realize v} :=
  isSemialgebraic_measurableSet (firstOrder_isSemialgebraic φ)

/-! ### 7. Section 2.1 Semialgebraic Hypograph Closure, Projection & Tonelli Reduction -/

/-- Vector-indexed positive hypograph in `Fin (n + 1) → ℝ` (coordinate `0` is height, `Fin.tail`
is the base point in `ℝ^n`). -/
def posHypographVec {n : ℕ} (G : Set (Fin n → ℝ)) (f : (Fin n → ℝ) → ℝ) :
    Set (Fin (n + 1) → ℝ) :=
  {z | Fin.tail z ∈ G ∧ 0 < z 0 ∧ z 0 < f (Fin.tail z)}

/-- Vector-indexed negative hypograph in `Fin (n + 1) → ℝ`. -/
def negHypographVec {n : ℕ} (G : Set (Fin n → ℝ)) (f : (Fin n → ℝ) → ℝ) :
    Set (Fin (n + 1) → ℝ) :=
  {z | Fin.tail z ∈ G ∧ f (Fin.tail z) < z 0 ∧ z 0 < 0}

private lemma eval_rename_succ {n : ℕ} (P : MvPolynomial (Fin n) ℝ) (z : Fin (n + 1) → ℝ) :
    MvPolynomial.eval z (MvPolynomial.rename Fin.succ P) = MvPolynomial.eval (Fin.tail z) P := by
  rw [MvPolynomial.eval_rename]
  rfl

/-- **Section 2.1 Semialgebraic Positive Hypograph Closure:**
For any `TauCeti.IsSemialgebraic` domain `G ⊆ ℝ^n` and rational function `f = P / Q` with `Q ≠ 0`
on `G` (for arbitrary sign of `Q`!), `posHypographVec G f` is `TauCeti.IsSemialgebraic` in
`ℝ^{n+1}`. -/
theorem posHypographVec_isSemialgebraic {n : ℕ} {G : Set (Fin n → ℝ)}
    (hG : TauCeti.IsSemialgebraic G) (P Q : MvPolynomial (Fin n) ℝ)
    (hQ : ∀ x ∈ G, MvPolynomial.eval x Q ≠ 0) :
    TauCeti.IsSemialgebraic
      (posHypographVec G (fun x => MvPolynomial.eval x P / MvPolynomial.eval x Q)) := by
  let P' : MvPolynomial (Fin (n + 1)) ℝ := MvPolynomial.rename Fin.succ P
  let Q' : MvPolynomial (Fin (n + 1)) ℝ := MvPolynomial.rename Fin.succ Q
  let Y : MvPolynomial (Fin (n + 1)) ℝ := MvPolynomial.X 0
  have hBase : TauCeti.IsSemialgebraic {z : Fin (n + 1) → ℝ | Fin.tail z ∈ G} :=
    hG.preimage_comp Fin.succ
  have hYpos : TauCeti.IsSemialgebraic {z : Fin (n + 1) → ℝ | 0 < z 0} := by
    simpa [Y] using TauCeti.isSemialgebraic_eval_pos Y
  have hPosBranch : TauCeti.IsSemialgebraic
      ({z : Fin (n + 1) → ℝ | 0 < MvPolynomial.eval z Q'} ∩
        {z : Fin (n + 1) → ℝ | 0 < MvPolynomial.eval z (P' - Y * Q')}) :=
    (TauCeti.isSemialgebraic_eval_pos Q').inter (TauCeti.isSemialgebraic_eval_pos (P' - Y * Q'))
  have hNegBranch : TauCeti.IsSemialgebraic
      ({z : Fin (n + 1) → ℝ | 0 < MvPolynomial.eval z (-Q')} ∩
        {z : Fin (n + 1) → ℝ | 0 < MvPolynomial.eval z (Y * Q' - P')}) :=
    (TauCeti.isSemialgebraic_eval_pos (-Q')).inter
      (TauCeti.isSemialgebraic_eval_pos (Y * Q' - P'))
  convert hBase.inter (hYpos.inter (hPosBranch.union hNegBranch)) using 1
  ext z
  simp only [posHypographVec, Set.mem_ofPred_eq, Set.mem_inter_iff, Set.mem_union,
    map_sub, map_mul, map_neg, MvPolynomial.eval_X, P', Q', Y, eval_rename_succ]
  constructor
  · rintro ⟨hzG, hy0, hylt⟩
    refine ⟨hzG, hy0, ?_⟩
    rcases lt_or_gt_of_ne (hQ (Fin.tail z) hzG) with hQneg | hQpos
    · right
      refine ⟨by linarith, ?_⟩
      have hmul := (lt_div_iff_of_neg hQneg).1 hylt
      linarith
    · left
      refine ⟨hQpos, ?_⟩
      have hmul := (lt_div_iff₀ hQpos).1 hylt
      linarith
  · rintro ⟨hzG, hy0, ⟨hQpos, hlt⟩ | ⟨hQneg, hlt⟩⟩
    · refine ⟨hzG, hy0, (lt_div_iff₀ hQpos).2 (by linarith)⟩
    · refine ⟨hzG, hy0, (lt_div_iff_of_neg (by linarith)).2 (by linarith)⟩

/-- **Section 2.1 Semialgebraic Negative Hypograph Closure:**
For any `TauCeti.IsSemialgebraic` domain `G ⊆ ℝ^n` and rational function `f = P / Q` with `Q ≠ 0`
on `G`, `negHypographVec G f` is `TauCeti.IsSemialgebraic` in `ℝ^{n+1}`. -/
theorem negHypographVec_isSemialgebraic {n : ℕ} {G : Set (Fin n → ℝ)}
    (hG : TauCeti.IsSemialgebraic G) (P Q : MvPolynomial (Fin n) ℝ)
    (hQ : ∀ x ∈ G, MvPolynomial.eval x Q ≠ 0) :
    TauCeti.IsSemialgebraic
      (negHypographVec G (fun x => MvPolynomial.eval x P / MvPolynomial.eval x Q)) := by
  let P' : MvPolynomial (Fin (n + 1)) ℝ := MvPolynomial.rename Fin.succ P
  let Q' : MvPolynomial (Fin (n + 1)) ℝ := MvPolynomial.rename Fin.succ Q
  let Y : MvPolynomial (Fin (n + 1)) ℝ := MvPolynomial.X 0
  have hBase : TauCeti.IsSemialgebraic {z : Fin (n + 1) → ℝ | Fin.tail z ∈ G} :=
    hG.preimage_comp Fin.succ
  have hYneg : TauCeti.IsSemialgebraic {z : Fin (n + 1) → ℝ | 0 < MvPolynomial.eval z (-Y)} :=
    TauCeti.isSemialgebraic_eval_pos (-Y)
  have hPosBranch : TauCeti.IsSemialgebraic
      ({z : Fin (n + 1) → ℝ | 0 < MvPolynomial.eval z Q'} ∩
        {z : Fin (n + 1) → ℝ | 0 < MvPolynomial.eval z (Y * Q' - P')}) :=
    (TauCeti.isSemialgebraic_eval_pos Q').inter (TauCeti.isSemialgebraic_eval_pos (Y * Q' - P'))
  have hNegBranch : TauCeti.IsSemialgebraic
      ({z : Fin (n + 1) → ℝ | 0 < MvPolynomial.eval z (-Q')} ∩
        {z : Fin (n + 1) → ℝ | 0 < MvPolynomial.eval z (P' - Y * Q')}) :=
    (TauCeti.isSemialgebraic_eval_pos (-Q')).inter
      (TauCeti.isSemialgebraic_eval_pos (P' - Y * Q'))
  convert hBase.inter (hYneg.inter (hPosBranch.union hNegBranch)) using 1
  ext z
  simp only [negHypographVec, Set.mem_ofPred_eq, Set.mem_inter_iff, Set.mem_union,
    map_sub, map_mul, map_neg, MvPolynomial.eval_X, P', Q', Y, eval_rename_succ]
  constructor
  · rintro ⟨hzG, hflt, hy0⟩
    refine ⟨hzG, by linarith, ?_⟩
    rcases lt_or_gt_of_ne (hQ (Fin.tail z) hzG) with hQneg | hQpos
    · right
      refine ⟨by linarith, ?_⟩
      have hmul := (div_lt_iff_of_neg hQneg).1 hflt
      linarith
    · left
      refine ⟨hQpos, ?_⟩
      have hmul := (div_lt_iff₀ hQpos).1 hflt
      linarith
  · rintro ⟨hzG, hyneg, ⟨hQpos, hlt⟩ | ⟨hQneg, hlt⟩⟩
    · refine ⟨hzG, (div_lt_iff₀ hQpos).2 (by linarith), by linarith⟩
    · refine ⟨hzG, (div_lt_iff_of_neg (by linarith)).2 (by linarith), by linarith⟩

private lemma posHypographVec_volume {n : ℕ} (G : Set (Fin n → ℝ)) (f : (Fin n → ℝ) → ℝ)
    (hG : MeasurableSet G) (hf : Measurable f) :
    volume (posHypographVec G f) = ∫⁻ x in G, ENNReal.ofReal (max (f x) 0) := by
  let e : (Fin (n + 1) → ℝ) ≃ᵐ ℝ × (Fin n → ℝ) :=
    MeasurableEquiv.piFinSuccAbove (fun _ : Fin (n + 1) => ℝ) 0
  have hmp : MeasurePreserving e volume (volume.prod volume) :=
    MeasureTheory.volume_preserving_piFinSuccAbove (fun _ : Fin (n + 1) => ℝ) 0
  let S : Set (ℝ × (Fin n → ℝ)) := {p | p.2 ∈ G ∧ 0 < p.1 ∧ p.1 < f p.2}
  have hpre : posHypographVec G f = e ⁻¹' S := by
    ext z
    simp [posHypographVec, S, e, MeasurableEquiv.piFinSuccAbove]
  have hSmeas : MeasurableSet S := by
    exact (hG.preimage measurable_snd).inter
      ((measurableSet_lt measurable_const measurable_fst).inter
        (measurableSet_lt measurable_fst (hf.comp measurable_snd)))
  rw [hpre, hmp.measure_preimage hSmeas.nullMeasurableSet]
  rw [Measure.prod_apply_symm hSmeas]
  have hslice : (fun x => volume ((fun y => (y, x)) ⁻¹' S)) =
      G.indicator (fun x => ENNReal.ofReal (max (f x) 0)) := by
    funext x
    by_cases hx : x ∈ G
    · rw [Set.indicator_of_mem hx]
      have hset : (fun y => (y, x)) ⁻¹' S = Set.Ioo (0 : ℝ) (f x) := by
        ext y; simp [S, hx, Set.mem_Ioo]
      rw [hset, Real.volume_Ioo, sub_zero, ENNReal.ofReal_max]
      simp
    · rw [Set.indicator_of_notMem hx]
      have hset : (fun y => (y, x)) ⁻¹' S = ∅ := by
        ext y; simp [S, hx]
      rw [hset, measure_empty]
  rw [hslice, lintegral_indicator hG]

private lemma negHypographVec_volume {n : ℕ} (G : Set (Fin n → ℝ)) (f : (Fin n → ℝ) → ℝ)
    (hG : MeasurableSet G) (hf : Measurable f) :
    volume (negHypographVec G f) = ∫⁻ x in G, ENNReal.ofReal (max (-f x) 0) := by
  let e : (Fin (n + 1) → ℝ) ≃ᵐ ℝ × (Fin n → ℝ) :=
    MeasurableEquiv.piFinSuccAbove (fun _ : Fin (n + 1) => ℝ) 0
  have hmp : MeasurePreserving e volume (volume.prod volume) :=
    MeasureTheory.volume_preserving_piFinSuccAbove (fun _ : Fin (n + 1) => ℝ) 0
  let S : Set (ℝ × (Fin n → ℝ)) := {p | p.2 ∈ G ∧ f p.2 < p.1 ∧ p.1 < 0}
  have hpre : negHypographVec G f = e ⁻¹' S := by
    ext z
    simp [negHypographVec, S, e, MeasurableEquiv.piFinSuccAbove]
  have hSmeas : MeasurableSet S := by
    exact (hG.preimage measurable_snd).inter
      ((measurableSet_lt (hf.comp measurable_snd) measurable_fst).inter
        (measurableSet_lt measurable_fst measurable_const))
  rw [hpre, hmp.measure_preimage hSmeas.nullMeasurableSet]
  rw [Measure.prod_apply_symm hSmeas]
  have hslice : (fun x => volume ((fun y => (y, x)) ⁻¹' S)) =
      G.indicator (fun x => ENNReal.ofReal (max (-f x) 0)) := by
    funext x
    by_cases hx : x ∈ G
    · rw [Set.indicator_of_mem hx]
      have hset : (fun y => (y, x)) ⁻¹' S = Set.Ioo (f x) (0 : ℝ) := by
        ext y; simp [S, hx, Set.mem_Ioo]
      rw [hset, Real.volume_Ioo, zero_sub, ENNReal.ofReal_max]
      simp
    · rw [Set.indicator_of_notMem hx]
      have hset : (fun y => (y, x)) ⁻¹' S = ∅ := by
        ext y; simp [S, hx]
      rw [hset, measure_empty]
  rw [hslice, lintegral_indicator hG]

private lemma enorm_real_eq_pos_add_neg (t : ℝ) :
    ‖t‖ₑ = ENNReal.ofReal (max t 0) + ENNReal.ofReal (max (-t) 0) := by
  rw [Real.enorm_eq_ofReal_abs, ← ENNReal.ofReal_add (le_max_right _ _) (le_max_right _ _)]
  congr 1
  rcases le_total 0 t with ht | ht
  · rw [abs_of_nonneg ht, max_eq_left ht, max_eq_right (neg_nonpos.mpr ht), add_zero]
  · rw [abs_of_nonpos ht, max_eq_right ht, max_eq_left (neg_nonneg.mpr ht), zero_add]

/-- **Proposition 8.1(1) Existential Semialgebraic-Graph & Signed-Hypograph Closure:**
For any `TauCeti.IsSemialgebraic` relation `Γ ⊆ ℝ^{n+1}` (with coordinate `0` representing `z` and
`Fin.tail` representing `x ∈ ℝ^n`):
(1) the domain projection `{x | ∃ z, Fin.cons z x ∈ Γ}` is `TauCeti.IsSemialgebraic`;
(2) the positive signed existential hypograph `{p ∈ ℝ^{n+1} | ∃ z, 0 < p 0 ∧ p 0 < z ∧ Fin.cons z (Fin.tail p) ∈ Γ}`
    is `TauCeti.IsSemialgebraic`;
(3) the negative signed existential hypograph `{p ∈ ℝ^{n+1} | ∃ z, z < p 0 ∧ p 0 < 0 ∧ Fin.cons z (Fin.tail p) ∈ Γ}`
    is `TauCeti.IsSemialgebraic`. -/
theorem semialgebraic_graph_existential_closure {n : ℕ} {Γ : Set (Fin (n + 1) → ℝ)}
    (hΓ : TauCeti.IsSemialgebraic Γ) :
    TauCeti.IsSemialgebraic {x : Fin n → ℝ | ∃ z : ℝ, Fin.cons z x ∈ Γ} ∧
    TauCeti.IsSemialgebraic
      {p : Fin (n + 1) → ℝ | ∃ z : ℝ, 0 < p 0 ∧ p 0 < z ∧ Fin.cons z (Fin.tail p) ∈ Γ} ∧
    TauCeti.IsSemialgebraic
      {p : Fin (n + 1) → ℝ | ∃ z : ℝ, z < p 0 ∧ p 0 < 0 ∧ Fin.cons z (Fin.tail p) ∈ Γ} := by
  have h1 : {x : Fin n → ℝ | ∃ z : ℝ, Fin.cons z x ∈ Γ} = Fin.tail '' Γ := by
    ext x
    simp only [Set.mem_ofPred_eq, Set.mem_image]
    constructor
    · rintro ⟨z, hz⟩
      exact ⟨Fin.cons z x, hz, by simp⟩
    · rintro ⟨y, hy, rfl⟩
      exact ⟨y 0, by simpa [Fin.cons_self_tail] using hy⟩
  let dropY : Fin (n + 1) → Fin (n + 2) := Fin.cases 0 (fun i => i.succ.succ)
  have hLiftΓ : TauCeti.IsSemialgebraic {w : Fin (n + 2) → ℝ | (w ∘ dropY) ∈ Γ} :=
    hΓ.preimage_comp dropY
  have hDropCons : ∀ (z : ℝ) (p : Fin (n + 1) → ℝ),
      (Fin.cons z p : Fin (n + 2) → ℝ) ∘ dropY = Fin.cons z (Fin.tail p) := by
    intro z p
    ext i
    refine Fin.cases ?_ ?_ i
    · simp [dropY]
    · intro j
      simp [dropY, Fin.tail]
  let Z : MvPolynomial (Fin (n + 2)) ℝ := MvPolynomial.X 0
  let Y : MvPolynomial (Fin (n + 2)) ℝ := MvPolynomial.X 1
  have hPosSet : TauCeti.IsSemialgebraic
      ({w : Fin (n + 2) → ℝ | 0 < MvPolynomial.eval w Y} ∩
        ({w : Fin (n + 2) → ℝ | 0 < MvPolynomial.eval w (Z - Y)} ∩
          {w : Fin (n + 2) → ℝ | (w ∘ dropY) ∈ Γ})) :=
    (TauCeti.isSemialgebraic_eval_pos Y).inter
      ((TauCeti.isSemialgebraic_eval_pos (Z - Y)).inter hLiftΓ)
  have hNegSet : TauCeti.IsSemialgebraic
      ({w : Fin (n + 2) → ℝ | 0 < MvPolynomial.eval w (Y - Z)} ∩
        ({w : Fin (n + 2) → ℝ | 0 < MvPolynomial.eval w (-Y)} ∩
          {w : Fin (n + 2) → ℝ | (w ∘ dropY) ∈ Γ})) :=
    (TauCeti.isSemialgebraic_eval_pos (Y - Z)).inter
      ((TauCeti.isSemialgebraic_eval_pos (-Y)).inter hLiftΓ)
  have h2 : {p : Fin (n + 1) → ℝ | ∃ z : ℝ, 0 < p 0 ∧ p 0 < z ∧ Fin.cons z (Fin.tail p) ∈ Γ} =
      Fin.tail ''
        ({w : Fin (n + 2) → ℝ | 0 < MvPolynomial.eval w Y} ∩
          ({w : Fin (n + 2) → ℝ | 0 < MvPolynomial.eval w (Z - Y)} ∩
            {w : Fin (n + 2) → ℝ | (w ∘ dropY) ∈ Γ})) := by
    ext p
    simp only [Set.mem_ofPred_eq, Set.mem_image, Set.mem_inter_iff, Z, Y, map_sub,
      MvPolynomial.eval_X, sub_pos]
    constructor
    · rintro ⟨z, hp0, hlt, hmem⟩
      refine ⟨Fin.cons z p, ⟨by simpa using hp0, by simpa using hlt, ?_⟩, by simp⟩
      simpa [hDropCons] using hmem
    · rintro ⟨w, ⟨hw1, hwlt, hwmem⟩, rfl⟩
      refine ⟨w 0, by simpa [Fin.tail] using hw1, by simpa [Fin.tail] using hwlt, ?_⟩
      have heq : Fin.cons (w 0) (Fin.tail (Fin.tail w)) = w ∘ dropY := by
        ext i
        refine Fin.cases ?_ ?_ i
        · simp [dropY]
        · intro j; simp [dropY, Fin.tail]
      rwa [heq]
  have h3 : {p : Fin (n + 1) → ℝ | ∃ z : ℝ, z < p 0 ∧ p 0 < 0 ∧ Fin.cons z (Fin.tail p) ∈ Γ} =
      Fin.tail ''
        ({w : Fin (n + 2) → ℝ | 0 < MvPolynomial.eval w (Y - Z)} ∩
          ({w : Fin (n + 2) → ℝ | 0 < MvPolynomial.eval w (-Y)} ∩
            {w : Fin (n + 2) → ℝ | (w ∘ dropY) ∈ Γ})) := by
    ext p
    simp only [Set.mem_ofPred_eq, Set.mem_image, Set.mem_inter_iff, Z, Y, map_sub, map_neg,
      MvPolynomial.eval_X, sub_pos, neg_pos]
    constructor
    · rintro ⟨z, hlt, hp0, hmem⟩
      refine ⟨Fin.cons z p, ⟨by simpa using hlt, by simpa using hp0, ?_⟩, by simp⟩
      simpa [hDropCons] using hmem
    · rintro ⟨w, ⟨hwlt, hw1, hwmem⟩, rfl⟩
      refine ⟨w 0, by simpa [Fin.tail] using hwlt, by simpa [Fin.tail] using hw1, ?_⟩
      have heq : Fin.cons (w 0) (Fin.tail (Fin.tail w)) = w ∘ dropY := by
        ext i
        refine Fin.cases ?_ ?_ i
        · simp [dropY]
        · intro j; simp [dropY, Fin.tail]
      rwa [heq]
  refine ⟨?_, ?_, ?_⟩
  · rw [h1]; exact TauCeti.HasSemialgebraicProjections.isSemialgebraic_image_tail hΓ
  · rw [h2]; exact TauCeti.HasSemialgebraicProjections.isSemialgebraic_image_tail hPosSet
  · rw [h3]; exact TauCeti.HasSemialgebraicProjections.isSemialgebraic_image_tail hNegSet

/-- **Section 2.1 End-to-End Semialgebraic Hypograph + Both Projections + Tonelli Reduction:**
On any `TauCeti.IsSemialgebraic` domain `G ⊆ ℝ^n` and rational integrand `f = P / Q` (`Q ≠ 0` on
`G`), `G` and both hypographs `G⁺, G⁻` are unconditionally `TauCeti.IsSemialgebraic` and Borel
measurable, BOTH projections `Fin.tail '' G⁺` and `Fin.tail '' G⁻` are `TauCeti.IsSemialgebraic`
by Tarski–Seidenberg CAD, and `f` obeys the exact Tonelli integrability and integral-difference
identities. -/
theorem semialgebraic_rational_hypograph_tonelli {n : ℕ} {G : Set (Fin n → ℝ)}
    (hG : TauCeti.IsSemialgebraic G) (P Q : MvPolynomial (Fin n) ℝ)
    (hQ : ∀ x ∈ G, MvPolynomial.eval x Q ≠ 0) :
    let f : (Fin n → ℝ) → ℝ := fun x => MvPolynomial.eval x P / MvPolynomial.eval x Q
    TauCeti.IsSemialgebraic (posHypographVec G f) ∧
    TauCeti.IsSemialgebraic (negHypographVec G f) ∧
    TauCeti.IsSemialgebraic (Fin.tail '' posHypographVec G f) ∧
    TauCeti.IsSemialgebraic (Fin.tail '' negHypographVec G f) ∧
    volume (posHypographVec G f) = ∫⁻ x in G, ENNReal.ofReal (max (f x) 0) ∧
    volume (negHypographVec G f) = ∫⁻ x in G, ENNReal.ofReal (max (-f x) 0) ∧
    (IntegrableOn f G volume ↔
      volume (posHypographVec G f) < ⊤ ∧ volume (negHypographVec G f) < ⊤) ∧
    (IntegrableOn f G volume →
      ∫ x in G, f x =
        (volume (posHypographVec G f)).toReal - (volume (negHypographVec G f)).toReal) := by
  intro f
  have hGpos := posHypographVec_isSemialgebraic hG P Q hQ
  have hGneg := negHypographVec_isSemialgebraic hG P Q hQ
  have hProjPos : TauCeti.IsSemialgebraic (Fin.tail '' posHypographVec G f) :=
    TauCeti.HasSemialgebraicProjections.isSemialgebraic_image_tail hGpos
  have hProjNeg : TauCeti.IsSemialgebraic (Fin.tail '' negHypographVec G f) :=
    TauCeti.HasSemialgebraicProjections.isSemialgebraic_image_tail hGneg
  have hGmeas : MeasurableSet G := isSemialgebraic_measurableSet hG
  have hfmeas : Measurable f :=
    (MvPolynomial.continuous_eval P).measurable.div (MvPolynomial.continuous_eval Q).measurable
  have hpos := posHypographVec_volume G f hGmeas hfmeas
  have hneg := negHypographVec_volume G f hGmeas hfmeas
  refine ⟨hGpos, hGneg, hProjPos, hProjNeg, hpos, hneg, ?_, ?_⟩
  · have hlint : ∫⁻ x in G, ‖f x‖ₑ =
        volume (posHypographVec G f) + volume (negHypographVec G f) := by
      have h1 : (fun x => ‖f x‖ₑ) =
          fun x => ENNReal.ofReal (max (f x) 0) + ENNReal.ofReal (max (-f x) 0) :=
        funext fun x => enorm_real_eq_pos_add_neg (f x)
      rw [h1, lintegral_add_left (Measurable.ennreal_ofReal (hfmeas.max measurable_const)),
        hpos, hneg]
    constructor
    · intro hint
      have hfin : ∫⁻ x in G, ‖f x‖ₑ < ⊤ := hint.2
      rw [hlint] at hfin
      exact ⟨lt_of_le_of_lt le_self_add hfin, lt_of_le_of_lt le_add_self hfin⟩
    · rintro ⟨h1, h2⟩
      refine ⟨hfmeas.aestronglyMeasurable, ?_⟩
      change ∫⁻ x in G, ‖f x‖ₑ < ⊤
      rw [hlint]
      exact ENNReal.add_lt_top.mpr ⟨h1, h2⟩
  · intro hint
    have hfpos_int : IntegrableOn (fun x => max (f x) 0) G volume := by
      refine ⟨(hfmeas.max measurable_const).aestronglyMeasurable, ?_⟩
      have hle : ∀ x, ‖max (f x) 0‖ₑ ≤ ‖f x‖ₑ := fun x => by
        rw [Real.enorm_eq_ofReal_abs, Real.enorm_eq_ofReal_abs]
        apply ENNReal.ofReal_le_ofReal
        rcases le_total 0 (f x) with h | h
        · rw [max_eq_left h]
        · rw [max_eq_right h, abs_zero]; exact abs_nonneg _
      exact lt_of_le_of_lt (lintegral_mono hle) hint.2
    have hfneg_int : IntegrableOn (fun x => max (-f x) 0) G volume := by
      refine ⟨(hfmeas.neg.max measurable_const).aestronglyMeasurable, ?_⟩
      have hle : ∀ x, ‖max (-f x) 0‖ₑ ≤ ‖f x‖ₑ := fun x => by
        rw [Real.enorm_eq_ofReal_abs, Real.enorm_eq_ofReal_abs]
        apply ENNReal.ofReal_le_ofReal
        rcases le_total 0 (-f x) with h | h
        · rw [max_eq_left h, abs_neg]
        · rw [max_eq_right h, abs_zero]; exact abs_nonneg _
      exact lt_of_le_of_lt (lintegral_mono hle) hint.2
    have hsplit : f = fun x => max (f x) 0 - max (-f x) 0 := by
      funext x
      rcases le_total 0 (f x) with h | h
      · rw [max_eq_left h, max_eq_right (neg_nonpos.mpr h), sub_zero]
      · rw [max_eq_right h, max_eq_left (neg_nonneg.mpr h), zero_sub, neg_neg]
    have hEqPos : ∫ x in G, max (f x) 0 = (volume (posHypographVec G f)).toReal := by
      rw [hpos]
      exact integral_eq_lintegral_of_nonneg_ae
        (Filter.Eventually.of_forall fun _ => le_max_right _ _)
        (hfmeas.max measurable_const).aestronglyMeasurable
    have hEqNeg : ∫ x in G, max (-f x) 0 = (volume (negHypographVec G f)).toReal := by
      rw [hneg]
      exact integral_eq_lintegral_of_nonneg_ae
        (Filter.Eventually.of_forall fun _ => le_max_right _ _)
        (hfmeas.neg.max measurable_const).aestronglyMeasurable
    conv_lhs => rw [hsplit]
    rw [integral_sub hfpos_int hfneg_int, hEqPos, hEqNeg]

/-! ### 8. Section 8.1 Complex-to-Real Semialgebraic Zero Locus & CAD Finite Sign Patterns -/

/-- Complex polynomial expanded in real and imaginary coordinates `T_j ↦ U_j + i V_j`. -/
noncomputable def complexToRealPoly {m : ℕ} (P : MvPolynomial (Fin m) ℂ) :
    MvPolynomial (Fin m ⊕ Fin m) ℂ :=
  MvPolynomial.aeval
    (fun j : Fin m =>
      MvPolynomial.X (Sum.inl j) + MvPolynomial.C Complex.I * MvPolynomial.X (Sum.inr j)) P

/-- Real-part polynomial of `P(a + i b)` in `2m` real variables. -/
noncomputable def complexRealPartPoly {m : ℕ} (P : MvPolynomial (Fin m) ℂ) :
    MvPolynomial (Fin m ⊕ Fin m) ℝ :=
  ∑ d ∈ (complexToRealPoly P).support,
    MvPolynomial.monomial d ((complexToRealPoly P).coeff d).re

/-- Imaginary-part polynomial of `P(a + i b)` in `2m` real variables. -/
noncomputable def complexImagPartPoly {m : ℕ} (P : MvPolynomial (Fin m) ℂ) :
    MvPolynomial (Fin m ⊕ Fin m) ℝ :=
  ∑ d ∈ (complexToRealPoly P).support,
    MvPolynomial.monomial d ((complexToRealPoly P).coeff d).im

private lemma eval_sum_re {σ : Type*} [Fintype σ] (Q : MvPolynomial σ ℂ) (x : σ → ℝ) :
    MvPolynomial.eval x (∑ d ∈ Q.support, MvPolynomial.monomial d (Q.coeff d).re) =
      (MvPolynomial.eval (fun s => (x s : ℂ)) Q).re := by
  rw [map_sum, MvPolynomial.eval_eq', Complex.re_sum]
  refine Finset.sum_congr rfl fun d _ => ?_
  rw [MvPolynomial.eval_monomial, Finsupp.prod_fintype _ _ (fun _ => pow_zero _)]
  have hprod : (∏ i : σ, (x i : ℂ) ^ d i) = ((∏ i : σ, x i ^ d i : ℝ) : ℂ) := by
    push_cast; rfl
  rw [hprod, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, mul_zero, sub_zero]

private lemma eval_sum_im {σ : Type*} [Fintype σ] (Q : MvPolynomial σ ℂ) (x : σ → ℝ) :
    MvPolynomial.eval x (∑ d ∈ Q.support, MvPolynomial.monomial d (Q.coeff d).im) =
      (MvPolynomial.eval (fun s => (x s : ℂ)) Q).im := by
  rw [map_sum, MvPolynomial.eval_eq', Complex.im_sum]
  refine Finset.sum_congr rfl fun d _ => ?_
  rw [MvPolynomial.eval_monomial, Finsupp.prod_fintype _ _ (fun _ => pow_zero _)]
  have hprod : (∏ i : σ, (x i : ℂ) ^ d i) = ((∏ i : σ, x i ^ d i : ℝ) : ℂ) := by
    push_cast; rfl
  rw [hprod, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, mul_zero, zero_add]

private lemma eval_complexRealPart_eq {m : ℕ} (P : MvPolynomial (Fin m) ℂ)
    (ab : Fin m ⊕ Fin m → ℝ) :
    MvPolynomial.eval ab (complexRealPartPoly P) =
      (MvPolynomial.eval (fun j => (ab (Sum.inl j) : ℂ) + Complex.I * (ab (Sum.inr j) : ℂ)) P).re ∧
    MvPolynomial.eval ab (complexImagPartPoly P) =
      (MvPolynomial.eval (fun j => (ab (Sum.inl j) : ℂ) + Complex.I * (ab (Sum.inr j) : ℂ)) P).im := by
  have heval : MvPolynomial.eval (fun s => (ab s : ℂ)) (complexToRealPoly P) =
      MvPolynomial.eval (fun j => (ab (Sum.inl j) : ℂ) + Complex.I * (ab (Sum.inr j) : ℂ)) P := by
    unfold complexToRealPoly
    induction P using MvPolynomial.induction_on with
    | C a => simp
    | add p q ihp ihq => rw [map_add, map_add, map_add, ihp, ihq]
    | mul_X p j ihp =>
      rw [map_mul, map_mul, map_mul, ihp, MvPolynomial.aeval_X, MvPolynomial.eval_X,
        map_add, map_mul, MvPolynomial.eval_X, MvPolynomial.eval_C, MvPolynomial.eval_X]
  exact ⟨(eval_sum_re (complexToRealPoly P) ab).trans (congrArg Complex.re heval),
    (eval_sum_im (complexToRealPoly P) ab).trans (congrArg Complex.im heval)⟩

/-- **Section 8.1 Complex Algebraic Locus is `TauCeti.IsSemialgebraic` and Borel Measurable in `ℝ^{2m}`:**
For any complex polynomial `P ∈ ℂ[T₁, …, Tₘ]`, the vanishing locus `{(a, b) ∈ ℝ^{2m} | P(a + i b) = 0}`
is both `TauCeti.IsSemialgebraic` and Borel measurable. -/
theorem complex_eval_zero_isSemialgebraic {m : ℕ} (P : MvPolynomial (Fin m) ℂ) :
    let Z : Set (Fin m ⊕ Fin m → ℝ) :=
      {ab | MvPolynomial.eval (fun j => (ab (Sum.inl j) : ℂ) + Complex.I * (ab (Sum.inr j) : ℂ)) P = 0}
    TauCeti.IsSemialgebraic Z ∧ MeasurableSet Z := by
  intro Z
  have hSA : TauCeti.IsSemialgebraic Z := by
    have hRe := TauCeti.isSemialgebraic_eval_eq_zero (complexRealPartPoly P)
    have hIm := TauCeti.isSemialgebraic_eval_eq_zero (complexImagPartPoly P)
    convert hRe.inter hIm using 1
    ext ab
    simp only [Z, Set.mem_ofPred_eq, Set.mem_inter_iff,
      (eval_complexRealPart_eq P ab).1, (eval_complexRealPart_eq P ab).2, Complex.ext_iff,
      Complex.zero_re, Complex.zero_im]
  exact ⟨hSA, isSemialgebraic_measurableSet hSA⟩

/-- **CAD Finite Sign-Pattern Decomposition (`TauCeti.CAD.Existence`):**
For any finite family of real polynomials `F : Fin k → MvPolynomial (Fin m) ℝ`, there exists an
adapted CAD on which every `F i` is sign-invariant AND a finite sample set `T ⊆ ℝ^m` realizing all
sign vectors of `F`. -/
theorem cad_finite_sign_patterns {m k : ℕ} (F : Fin k → MvPolynomial (Fin m) ℝ) :
    (∃ 𝒞, TauCeti.IsCAD m 𝒞 ∧ ∀ i, ∀ E ∈ 𝒞, TauCeti.SignInvariant (fun x => MvPolynomial.eval x (F i)) E) ∧
    (∃ T : Set (Fin m → ℝ), T.Finite ∧
      (fun x i => SignType.sign (MvPolynomial.eval x (F i))) '' T =
        Set.range (fun x i => SignType.sign (MvPolynomial.eval x (F i)))) := by
  refine ⟨?_, TauCeti.exists_finite_image_sign_eval_eq F⟩
  obtain ⟨𝒞, h𝒞, hinv⟩ := TauCeti.exists_isCAD_signInvariant (Finset.univ.image F)
  exact ⟨𝒞, h𝒞, fun i E hE => hinv (F i) (Finset.mem_image_of_mem F (Finset.mem_univ i)) E hE⟩

end KZDecDeep.FirstOrderQE
