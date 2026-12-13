-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import TauCeti.Algebra.Polynomial.RealClosed.Sampling
public import TauCeti.FieldTheory.IsRealClosed.Real
public import TauCeti.Geometry.RealAlgebraic.SignDetermination.WholeLine
public import TauCeti.Geometry.RealAlgebraic.SignDetermination.Roots
public import TauCeti.RingTheory.Polynomial.Subresultant.CauchyIndex
public import TauCeti.ModelTheory.Algebra.OrderedRing.MvPolynomial
public import Mathlib.Algebra.MvPolynomial.Equiv
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-!
# Parameter-Free Integer-Coefficient Quantifier Elimination for Ordered Rings

Constructs a uniform, parameter-free quantifier elimination procedure for first-order formulas
in the ordered-ring language `Language.ring.sum Language.order` over `ℝ` (with all underlying
one-variable polynomial elimination steps proved over an arbitrary real closed ordered field `R`),
producing quantifier-free formulas with **purely integer polynomials** (`MvPolynomial (Fin m) ℤ`)
and **zero new real constants**:

1. **Denominator-scaled Cauchy-index / Tarski-query identity (`t5_01`, over any real closed
   ordered field `R`):** replaces `p` by `p * (1 + X ^ 2) ^ N`
   (`(p' * q).natDegree < (p * (1 + X ^ 2) ^ N).natDegree`) to apply
   `Polynomial.cauchyIndex_univ_eq_permanencesMinusVariations_signedPsc` directly without
   polynomial division or pseudo-remainders.
2. **Parametric Tarski-query elimination (`t5_02`, over any real closed ordered field `R`):**
   expresses `tarskiQuery P_x Q_x = c` as an explicit integer-polynomial quantifier-free formula
   `tarskiQueryEqFormula P Q c` stratified by zero-polynomial and exact-degree cases, using
   `Polynomial.signedPsc_map_map`.
3. **One-variable existential elimination (`t5_03`, `t5_04`, over any real closed ordered field
   `R`):** eliminates `∃ t : R` from any finite sign system (including empty families, all-zero
   families, and arbitrary degree drops) and from any `IntQFFormula (m + 1)` via
   `TauCeti.SignDetermination.exists_mem_signSamples_sign_eq` and
   `Polynomial.fullInverse_mulVec_tarskiQuery` over roots of `M_S`, roots of its derivative
   (critical points of `M_S`), and the two outer intervals `±∞`.
4. **Uniform parameter-free ordered-ring QE over `ℝ` (`t5_05`) and integer-oracle decidability
   over `ℝ` (`t5_06`):** eliminates all quantifiers from every
   `(Language.ring.sum Language.order).Formula (Fin m)` uniformly across all valuations
   `p : Fin m → ℝ`, outputting both an `IntQFFormula m` and a quantifier-free
   `(Language.ring.sum Language.order).Formula (Fin m)` with zero real parameters, and derives
   first-order decidability over `ℝ` from purely integer-polynomial zero-test and
   rational-approximation oracles.

## Computability / Classical-Choice Boundary

This module provides a noncomputable semantic translation rather than executable code.
`elimOrderedRingToIntQF` is defined explicitly by structural recursion over formulas, degree
strata, and finite sign vectors (it does **not** select a witness via `Classical.choose` from an
existential QE theorem); it is marked `noncomputable` because Mathlib's `MvPolynomial`,
`Polynomial.signedPsc`, and `Finset` enumerations are noncomputable. `intQFToOrderedRing` uses
`Classical.choose` on `FirstOrder.Language.Term.toMvPolynomial_surjective` to lift integer
polynomials back into ordered-ring terms. The positivity function `certifiedIntPolyPos` uses
classical decidability of existence (`Classical.propDecidable`) before `Nat.find` for certified
sign refinement of nonzero real evaluations, and the two supplied integer oracles remain explicit
parameters of `decideFirstOrderInt`.
-/

@[expose] public section

namespace KZDecDeep.IntegerQE

open Polynomial MvPolynomial FirstOrder FirstOrder.Language TauCeti TauCeti.SignDetermination
open scoped BigOperators Matrix

/-- Standard first-order language of ordered rings `(+, *, -, 0, 1, ≤)`. -/
abbrev LOrdRing : Language := Language.ring.sum Language.order

noncomputable local instance realRingStructure : Language.ring.Structure ℝ :=
  FirstOrder.Ring.compatibleRingOfRing ℝ |>.toStructure

noncomputable local instance realCompatibleRing : FirstOrder.Ring.CompatibleRing ℝ :=
  FirstOrder.Ring.compatibleRingOfRing ℝ

noncomputable local instance realOrderStructure : Language.order.Structure ℝ :=
  FirstOrder.Language.orderStructure ℝ

local instance realOrderedStructure : LOrdRing.OrderedStructure ℝ :=
  ⟨fun _ => Iff.rfl⟩

/-! ## Quantifier-Free Integer-Polynomial Formula AST -/

/-- Quantifier-free Boolean formulas whose atoms are zero and positivity tests on
integer-coefficient polynomials in `m` variables. -/
inductive IntQFFormula (m : ℕ) where
  | polyEqZero (P : MvPolynomial (Fin m) ℤ) : IntQFFormula m
  | polyPos (P : MvPolynomial (Fin m) ℤ) : IntQFFormula m
  | bot : IntQFFormula m
  | neg (φ : IntQFFormula m) : IntQFFormula m
  | conj (φ ψ : IntQFFormula m) : IntQFFormula m
  | disj (φ ψ : IntQFFormula m) : IntQFFormula m

namespace IntQFFormula

/-- Logical truth atom. -/
def top {m : ℕ} : IntQFFormula m := .neg .bot

/-- Conjunction of a list of formulas. -/
def conjList {m : ℕ} : List (IntQFFormula m) → IntQFFormula m
  | [] => top
  | φ :: rest => .conj φ (conjList rest)

/-- Disjunction of a list of formulas. -/
def disjList {m : ℕ} : List (IntQFFormula m) → IntQFFormula m
  | [] => .bot
  | φ :: rest => .disj φ (disjList rest)

/-- Exact sign condition `SignType.sign (P(x)) = s`. -/
noncomputable def signEq {m : ℕ} (P : MvPolynomial (Fin m) ℤ) : SignType → IntQFFormula m
  | .zero => .polyEqZero P
  | .pos => .polyPos P
  | .neg => .polyPos (-P)

/-- Nonvanishing condition `P(x) ≠ 0`. -/
def polyNeZero {m : ℕ} (P : MvPolynomial (Fin m) ℤ) : IntQFFormula m :=
  .neg (.polyEqZero P)

/-- Condition that a univariate polynomial over `ℤ[X_1, ..., X_m]` vanishes identically at `x`. -/
noncomputable def polyAllCoeffsZero {m : ℕ} (P : (MvPolynomial (Fin m) ℤ)[X]) : IntQFFormula m :=
  conjList ((List.range (P.natDegree + 1)).map fun k => .polyEqZero (P.coeff k))

/-- Condition that `P` evaluated at `x` is nonzero of exact degree `d`. -/
noncomputable def polyHasExactDeg {m : ℕ} (P : (MvPolynomial (Fin m) ℤ)[X]) (d : ℕ) :
    IntQFFormula m :=
  .conj (polyNeZero (P.coeff d))
    (conjList ((List.range (P.natDegree + 1)).filter (fun k => d < k) |>.map
      fun k => .polyEqZero (P.coeff k)))

/-- List of all integer polynomials occurring in atoms of `φ`. -/
def atoms {m : ℕ} : IntQFFormula m → List (MvPolynomial (Fin m) ℤ)
  | .polyEqZero P => [P]
  | .polyPos P => [P]
  | .bot => []
  | .neg φ => φ.atoms
  | .conj φ ψ => φ.atoms ++ ψ.atoms
  | .disj φ ψ => φ.atoms ++ ψ.atoms

/-- Evaluate an `IntQFFormula m` at a point `x : Fin m → R` in any ordered commutative ring `R`. -/
def eval {R : Type*} [CommRing R] [LinearOrder R] {m : ℕ} (x : Fin m → R) :
    IntQFFormula m → Prop
  | .polyEqZero P => MvPolynomial.aeval x P = 0
  | .polyPos P => 0 < MvPolynomial.aeval x P
  | .bot => False
  | .neg φ => ¬ eval x φ
  | .conj φ ψ => eval x φ ∧ eval x ψ
  | .disj φ ψ => eval x φ ∨ eval x ψ

/-- Boolean evaluation of `IntQFFormula m` given sign-check functions on `MvPolynomial (Fin m) ℤ`. -/
def evalBool {m : ℕ} (isZero isPos : MvPolynomial (Fin m) ℤ → Bool) : IntQFFormula m → Bool
  | .polyEqZero P => isZero P
  | .polyPos P => if isZero P then false else isPos P
  | .bot => false
  | .neg φ => !(evalBool isZero isPos φ)
  | .conj φ ψ => evalBool isZero isPos φ && evalBool isZero isPos ψ
  | .disj φ ψ => evalBool isZero isPos φ || evalBool isZero isPos ψ

/-- Evaluate an `IntQFFormula m` directly from a sign assignment on a finite list `L` containing
all of its atomic polynomials. -/
noncomputable def evalFromSignVec {m k : ℕ} (L : Fin k → MvPolynomial (Fin m) ℤ)
    (σ : Fin k → SignType) : IntQFFormula m → Bool
  | .polyEqZero P =>
      match (List.finRange k).find? (fun j => decide (L j = P)) with
      | some j => decide (σ j = .zero)
      | none => false
  | .polyPos P =>
      match (List.finRange k).find? (fun j => decide (L j = P)) with
      | some j => decide (σ j = .pos)
      | none => false
  | .bot => false
  | .neg φ => !(evalFromSignVec L σ φ)
  | .conj φ ψ => evalFromSignVec L σ φ && evalFromSignVec L σ ψ
  | .disj φ ψ => evalFromSignVec L σ φ || evalFromSignVec L σ ψ

/-! ### Private evaluation lemmas for `IntQFFormula` -/

private theorem eval_top {R : Type*} [CommRing R] [LinearOrder R] {m : ℕ} (x : Fin m → R) :
    (top : IntQFFormula m).eval x ↔ True := by
  simp [top, eval]

private theorem eval_conjList {R : Type*} [CommRing R] [LinearOrder R] {m : ℕ} (x : Fin m → R)
    (l : List (IntQFFormula m)) :
    (conjList l).eval x ↔ ∀ φ ∈ l, φ.eval x := by
  induction l with
  | nil => simp [conjList, eval_top]
  | cons φ rest ih => simp [conjList, eval, ih]

private theorem eval_disjList {R : Type*} [CommRing R] [LinearOrder R] {m : ℕ} (x : Fin m → R)
    (l : List (IntQFFormula m)) :
    (disjList l).eval x ↔ ∃ φ ∈ l, φ.eval x := by
  induction l with
  | nil => simp [disjList, eval]
  | cons φ rest ih => simp [disjList, eval, ih]

private theorem eval_signEq {R : Type*} [CommRing R] [LinearOrder R] [IsStrictOrderedRing R]
    {m : ℕ} (x : Fin m → R) (P : MvPolynomial (Fin m) ℤ) (s : SignType) :
    (signEq P s).eval x ↔ SignType.sign (MvPolynomial.aeval x P) = s := by
  cases s with
  | zero =>
    change MvPolynomial.aeval x P = 0 ↔ SignType.sign (MvPolynomial.aeval x P) = 0
    exact sign_eq_zero_iff.symm
  | pos =>
    change 0 < MvPolynomial.aeval x P ↔ SignType.sign (MvPolynomial.aeval x P) = 1
    exact sign_eq_one_iff.symm
  | neg =>
    change 0 < MvPolynomial.aeval x (-P) ↔ SignType.sign (MvPolynomial.aeval x P) = -1
    rw [map_neg, Left.neg_pos_iff]
    exact sign_eq_neg_one_iff.symm

private theorem eval_polyAllCoeffsZero {R : Type*} [CommRing R] [LinearOrder R] {m : ℕ}
    (x : Fin m → R) (P : (MvPolynomial (Fin m) ℤ)[X]) :
    (polyAllCoeffsZero P).eval x ↔ P.map (MvPolynomial.aeval (R := ℤ) x).toRingHom = 0 := by
  simp only [polyAllCoeffsZero, eval_conjList, List.mem_map, List.mem_range, forall_exists_index,
    and_imp, forall_apply_eq_imp_iff₂, eval]
  constructor
  · intro h
    ext k
    rw [Polynomial.coeff_map, Polynomial.coeff_zero]
    by_cases hk : k < P.natDegree + 1
    · exact h k hk
    · have hgt : P.natDegree < k := by omega
      rw [Polynomial.coeff_eq_zero_of_natDegree_lt hgt, map_zero]
  · intro h k _
    have hk := congrArg (fun q : R[X] => q.coeff k) h
    simpa [Polynomial.coeff_map] using hk

private theorem eval_polyHasExactDeg {R : Type*} [CommRing R] [LinearOrder R] {m : ℕ}
    (x : Fin m → R) (P : (MvPolynomial (Fin m) ℤ)[X]) (d : ℕ) :
    (polyHasExactDeg P d).eval x ↔
      P.map (MvPolynomial.aeval (R := ℤ) x).toRingHom ≠ 0 ∧
        (P.map (MvPolynomial.aeval (R := ℤ) x).toRingHom).natDegree = d := by
  let f := (MvPolynomial.aeval (R := ℤ) x).toRingHom
  simp only [polyHasExactDeg, eval, polyNeZero, eval_conjList, List.mem_map, List.mem_filter,
    List.mem_range, decide_eq_true_eq]
  constructor
  · rintro ⟨hdne, hhigh⟩
    have hne : P.map f ≠ 0 := by
      intro hzero
      have := congrArg (fun q : R[X] => q.coeff d) hzero
      rw [Polynomial.coeff_map, Polynomial.coeff_zero] at this
      exact hdne this
    refine ⟨hne, le_antisymm ?_ ?_⟩
    · rw [Polynomial.natDegree_le_iff_coeff_eq_zero]
      intro k hk
      rw [Polynomial.coeff_map]
      by_cases hkle : k < P.natDegree + 1
      · exact hhigh (.polyEqZero (P.coeff k)) ⟨k, ⟨hkle, hk⟩, rfl⟩
      · rw [Polynomial.coeff_eq_zero_of_natDegree_lt (by omega), map_zero]
    · exact Polynomial.le_natDegree_of_ne_zero (by simpa [Polynomial.coeff_map, f] using hdne)
  · rintro ⟨hne, hdeg⟩
    refine ⟨?_, ?_⟩
    · have hlc : (P.map f).coeff d ≠ 0 := by
        rw [← hdeg]
        exact Polynomial.leadingCoeff_ne_zero.mpr hne
      simpa [Polynomial.coeff_map, f] using hlc
    · rintro _ ⟨k, ⟨_, hk⟩, rfl⟩
      have hzero : (P.map f).coeff k = 0 :=
        Polynomial.coeff_eq_zero_of_natDegree_lt (hdeg.symm ▸ hk)
      simpa [eval, Polynomial.coeff_map, f] using hzero

private theorem evalFromSignVec_iff {R : Type*} [CommRing R] [LinearOrder R]
    [IsStrictOrderedRing R] {m k : ℕ} (L : Fin k → MvPolynomial (Fin m) ℤ)
    (y : Fin m → R) (φ : IntQFFormula m)
    (hcov : ∀ P ∈ φ.atoms, ∃ j : Fin k, L j = P) :
    evalFromSignVec L (fun j => SignType.sign (MvPolynomial.aeval y (L j))) φ = true ↔
      φ.eval y := by
  induction φ with
  | polyEqZero P =>
    obtain ⟨j₀, hj₀⟩ := hcov P (by simp [atoms])
    simp only [evalFromSignVec, eval]
    cases hfind : (List.finRange k).find? (fun j => decide (L j = P)) with
    | none =>
      exfalso
      have hmem : j₀ ∈ List.finRange k := List.mem_finRange j₀
      have hpred : (fun j => decide (L j = P)) j₀ = true := by simp [hj₀]
      exact absurd (List.find?_eq_none.mp hfind j₀ hmem) (by simp [hpred])
    | some j =>
      have hEq : L j = P := of_decide_eq_true (List.find?_some (p := fun j => decide (L j = P)) hfind)
      dsimp only
      rw [decide_eq_true_eq, hEq]
      exact sign_eq_zero_iff
  | polyPos P =>
    obtain ⟨j₀, hj₀⟩ := hcov P (by simp [atoms])
    simp only [evalFromSignVec, eval]
    cases hfind : (List.finRange k).find? (fun j => decide (L j = P)) with
    | none =>
      exfalso
      have hmem : j₀ ∈ List.finRange k := List.mem_finRange j₀
      have hpred : (fun j => decide (L j = P)) j₀ = true := by simp [hj₀]
      exact absurd (List.find?_eq_none.mp hfind j₀ hmem) (by simp [hpred])
    | some j =>
      have hEq : L j = P := of_decide_eq_true (List.find?_some (p := fun j => decide (L j = P)) hfind)
      dsimp only
      rw [decide_eq_true_eq, hEq]
      exact sign_eq_one_iff
  | bot => simp [evalFromSignVec, eval]
  | neg φ ih =>
    simp only [evalFromSignVec, eval, Bool.not_eq_true', ← ih hcov]
    cases evalFromSignVec L (fun j => SignType.sign (MvPolynomial.aeval y (L j))) φ <;> simp
  | conj φ ψ ihφ ihψ =>
    have hcovφ : ∀ P ∈ φ.atoms, ∃ j, L j = P := fun P hP => hcov P (by simp [atoms, hP])
    have hcovψ : ∀ P ∈ ψ.atoms, ∃ j, L j = P := fun P hP => hcov P (by simp [atoms, hP])
    simp [evalFromSignVec, eval, ihφ hcovφ, ihψ hcovψ]
  | disj φ ψ ihφ ihψ =>
    have hcovφ : ∀ P ∈ φ.atoms, ∃ j, L j = P := fun P hP => hcov P (by simp [atoms, hP])
    have hcovψ : ∀ P ∈ ψ.atoms, ∃ j, L j = P := fun P hP => hcov P (by simp [atoms, hP])
    simp [evalFromSignVec, eval, ihφ hcovφ, ihψ hcovψ]

end IntQFFormula

/-! ## Stage 1 & 2: Scaled Cauchy-Index Identity and Parametric Tarski-Query Formula -/

private theorem one_add_X_sq_pow_eval_pos {R : Type*} [CommRing R] [LinearOrder R]
    [IsStrictOrderedRing R] (N : ℕ) (a : R) :
    0 < ((1 + Polynomial.X ^ 2 : R[X]) ^ N).eval a := by
  rw [Polynomial.eval_pow, Polynomial.eval_add, Polynomial.eval_one, Polynomial.eval_pow,
    Polynomial.eval_X]
  exact pow_pos (by linarith [sq_nonneg a]) N

private theorem one_add_X_sq_monic {R : Type*} [CommRing R] :
    (1 + Polynomial.X ^ 2 : R[X]).Monic := by
  have h : (1 + Polynomial.X ^ 2 : R[X]) = Polynomial.X ^ 2 + 1 := add_comm _ _
  rw [h]
  exact Polynomial.monic_X_pow_add (lt_of_le_of_lt Polynomial.degree_one_le (by decide))

private theorem one_add_X_sq_natDegree {R : Type*} [CommRing R] [Nontrivial R] :
    (1 + Polynomial.X ^ 2 : R[X]).natDegree = 2 := by
  have h : (1 + Polynomial.X ^ 2 : R[X]) = Polynomial.X ^ 2 + Polynomial.C 1 := by
    rw [Polynomial.C_1, add_comm]
  rw [h, Polynomial.natDegree_X_pow_add_C]

private theorem one_add_X_sq_pow_natDegree {R : Type*} [CommRing R] [Nontrivial R] (N : ℕ) :
    ((1 + Polynomial.X ^ 2 : R[X]) ^ N).natDegree = 2 * N := by
  rw [one_add_X_sq_monic.natDegree_pow, one_add_X_sq_natDegree, mul_comm]

/-- **T5.1 (Denominator-scaled Cauchy-index / signed-subresultant Tarski-query identity):**
For any nonzero `p : R[X]` over a real closed ordered field `R`, any `q : R[X]`, and any `N : ℕ`
with `(derivative p * q).natDegree < (p * (1 + X ^ 2) ^ N).natDegree`, multiplying the
denominator by `(1 + X ^ 2) ^ N` leaves the Cauchy index unchanged and yields the signed-PSC
permanences-minus-variations formula directly without polynomial division. -/
theorem t5_01_tarskiQuery_scaled_signedPsc
    {R : Type*} [Field R] [LinearOrder R] [IsStrictOrderedRing R] [IsRealClosed R]
    {p : R[X]} (hp : p ≠ 0) (q : R[X]) {N : ℕ}
    (hdeg : (derivative p * q).natDegree < (p * (1 + Polynomial.X ^ 2) ^ N).natDegree) :
    Polynomial.tarskiQuery p q =
      ((List.range ((p * (1 + Polynomial.X ^ 2) ^ N).natDegree + 1)).reverse.map
        (Polynomial.signedPsc (p * (1 + Polynomial.X ^ 2) ^ N) (derivative p * q)
          (p * (1 + Polynomial.X ^ 2) ^ N).natDegree (derivative p * q).natDegree)).permanencesMinusVariations := by
  set s : R[X] := (1 + Polynomial.X ^ 2) ^ N
  have hs_pos : ∀ a : R, 0 < s.eval a := one_add_X_sq_pow_eval_pos N
  have hs_ne : s ≠ 0 := by
    intro h0
    have := hs_pos 0
    simp [h0] at this
  have hjump : ∀ a : R,
      Polynomial.cauchyJump (p * s) (derivative p * q) a =
        Polynomial.cauchyJump p (derivative p * q) a := by
    intro a
    have ha_ne : s.eval a ≠ 0 := (hs_pos a).ne'
    have hrm : s.rootMultiplicity a = 0 := Polynomial.rootMultiplicity_eq_zero ha_ne
    have hsr : s.signRight a = 1 := by
      rw [Polynomial.signRight_eq_sign_eval s ha_ne, sign_pos (hs_pos a)]
    rw [Polynomial.cauchyJump_def, Polynomial.cauchyJump_def,
      Polynomial.rootMultiplicity_mul (mul_ne_zero hp hs_ne), hrm, add_zero]
    have hmul : (p * s * (derivative p * q)).signRight a =
        (p * (derivative p * q)).signRight a := by
      rw [mul_right_comm, Polynomial.signRight_mul, hsr, mul_one]
    rw [hmul]
  have hidx : Polynomial.cauchyIndex (p * s) (derivative p * q) Set.univ =
      Polynomial.tarskiQuery p q := by
    rw [← Polynomial.cauchyIndex_derivative_mul_univ]
    simp only [Polynomial.cauchyIndex_def, hjump]
  rw [← hidx]
  exact Polynomial.cauchyIndex_univ_eq_permanencesMinusVariations_signedPsc hdeg

/-- Explicit `IntQFFormula m` asserting that a finite list `L` of integer polynomials takes a
sign vector whose `permanencesMinusVariations` equals `c`. -/
noncomputable def permMinusVarEqFormula {m : ℕ} (L : List (MvPolynomial (Fin m) ℤ)) (c : ℤ) :
    IntQFFormula m :=
  let allVecs : List (Fin L.length → SignType) := (Finset.univ : Finset (Fin L.length → SignType)).toList
  IntQFFormula.disjList
    ((allVecs.filter fun ε =>
      decide ((List.ofFn ε).permanencesMinusVariations = c)).map fun ε =>
        IntQFFormula.conjList ((List.finRange L.length).map fun i =>
          IntQFFormula.signEq L[i] (ε i)))

private theorem eval_permMinusVarEqFormula {R : Type*} [CommRing R] [LinearOrder R]
    [IsStrictOrderedRing R] {m : ℕ} (L : List (MvPolynomial (Fin m) ℤ)) (c : ℤ) (x : Fin m → R) :
    (permMinusVarEqFormula L c).eval x ↔
      (L.map (MvPolynomial.aeval (R := ℤ) x)).permanencesMinusVariations = c := by
  have hpmv : (L.map (MvPolynomial.aeval (R := ℤ) x)).permanencesMinusVariations =
      (List.ofFn fun i : Fin L.length =>
        SignType.sign (MvPolynomial.aeval (R := ℤ) x L[i])).permanencesMinusVariations := by
    rw [← List.permanencesMinusVariations_map_sign, List.map_map]
    exact congrArg List.permanencesMinusVariations (List.ofFn_getElem_eq_map L _).symm
  rw [hpmv]
  simp only [permMinusVarEqFormula, IntQFFormula.eval_disjList, List.mem_map, List.mem_filter,
    Finset.mem_toList, Finset.mem_univ, true_and, decide_eq_true_eq]
  constructor
  · rintro ⟨_, ⟨ε, hεc, rfl⟩, hmatch⟩
    rw [IntQFFormula.eval_conjList] at hmatch
    have hfun : (fun i : Fin L.length => SignType.sign (MvPolynomial.aeval (R := ℤ) x L[i])) = ε := by
      ext i
      exact (IntQFFormula.eval_signEq x L[i] (ε i)).mp
        (hmatch _ (List.mem_map.mpr ⟨i, List.mem_finRange i, rfl⟩))
    rw [hfun]
    exact hεc
  · intro hc
    let ε₀ : Fin L.length → SignType := fun i => SignType.sign (MvPolynomial.aeval (R := ℤ) x L[i])
    refine ⟨_, ⟨ε₀, hc, rfl⟩, ?_⟩
    rw [IntQFFormula.eval_conjList]
    intro φ hφ
    rcases List.mem_map.mp hφ with ⟨i, _, rfl⟩
    exact (IntQFFormula.eval_signEq x L[i] (ε₀ i)).mpr rfl

/-- Explicit `IntQFFormula m` expressing `Polynomial.tarskiQuery (P.map (aeval x)) (Q.map (aeval x)) = c`
by stratifying on `P_x = 0`, `(P' * Q)_x = 0`, and all exact degree pairs `(dP, dQ)`. -/
noncomputable def tarskiQueryEqFormula {m : ℕ} (P Q : (MvPolynomial (Fin m) ℤ)[X]) (c : ℤ) :
    IntQFFormula m :=
  let num : (MvPolynomial (Fin m) ℤ)[X] := derivative P * Q
  let zeroCase : IntQFFormula m :=
    if c = 0 then
      .disj (IntQFFormula.polyAllCoeffsZero P) (IntQFFormula.polyAllCoeffsZero num)
    else .bot
  let degCases : List (IntQFFormula m) :=
    (List.range (P.natDegree + 1)).flatMap fun dP =>
      (List.range (num.natDegree + 1)).map fun dQ =>
        let N : ℕ := dQ + 1
        let dDen : ℕ := dP + 2 * N
        let pScaled : (MvPolynomial (Fin m) ℤ)[X] := P * (1 + Polynomial.X ^ 2) ^ N
        let pscList : List (MvPolynomial (Fin m) ℤ) :=
          (List.range (dDen + 1)).reverse.map fun j =>
            Polynomial.signedPsc pScaled num dDen dQ j
        .conj (IntQFFormula.polyHasExactDeg P dP)
          (.conj (IntQFFormula.polyHasExactDeg num dQ)
            (permMinusVarEqFormula pscList c))
  .disj zeroCase (IntQFFormula.disjList degCases)

/-- **T5.2 (Parametric Tarski-query elimination into `IntQFFormula m`):**
Over any real closed ordered field `R`, for any `P Q : (MvPolynomial (Fin m) ℤ)[X]`, any `c : ℤ`,
and every valuation `x : Fin m → R`, `tarskiQueryEqFormula P Q c` holds at `x` if and only if
`Polynomial.tarskiQuery (P.map (MvPolynomial.aeval x)) (Q.map (MvPolynomial.aeval x)) = c`. -/
theorem t5_02_tarskiQuery_intQF
    {R : Type*} [Field R] [LinearOrder R] [IsStrictOrderedRing R] [IsRealClosed R]
    {m : ℕ} (P Q : (MvPolynomial (Fin m) ℤ)[X]) (c : ℤ) (x : Fin m → R) :
    (tarskiQueryEqFormula P Q c).eval x ↔
      Polynomial.tarskiQuery (P.map (MvPolynomial.aeval (R := ℤ) x).toRingHom)
        (Q.map (MvPolynomial.aeval (R := ℤ) x).toRingHom) = c := by
  let f := (MvPolynomial.aeval (R := ℤ) x).toRingHom
  let px : R[X] := P.map f
  let qx : R[X] := Q.map f
  let num : (MvPolynomial (Fin m) ℤ)[X] := derivative P * Q
  have hnum_map : num.map f = derivative px * qx := by
    simp [num, px, qx, Polynomial.map_mul, Polynomial.derivative_map]
  simp only [tarskiQueryEqFormula, IntQFFormula.eval, IntQFFormula.eval_disjList,
    List.mem_flatMap, List.mem_map, List.mem_range]
  by_cases hzero : px = 0 ∨ derivative px * qx = 0
  · have htq0 : Polynomial.tarskiQuery px qx = 0 := by
      rw [← Polynomial.cauchyIndex_derivative_mul_univ]
      rcases hzero with hp0 | hnum0
      · simp [hp0]
      · simp [hnum0]
    have hdegFalse : ¬ ∃ φ, (∃ dP < P.natDegree + 1, ∃ dQ < num.natDegree + 1,
        (IntQFFormula.conj (IntQFFormula.polyHasExactDeg P dP)
          (IntQFFormula.conj (IntQFFormula.polyHasExactDeg num dQ)
            (permMinusVarEqFormula
              ((List.range (dP + 2 * (dQ + 1) + 1)).reverse.map fun j =>
                Polynomial.signedPsc (P * (1 + Polynomial.X ^ 2) ^ (dQ + 1)) num
                  (dP + 2 * (dQ + 1)) dQ j) c))) = φ) ∧ φ.eval x := by
      rintro ⟨_, ⟨dP, _, dQ, _, rfl⟩, hPdeg, hNdeg, _⟩
      rw [IntQFFormula.eval_polyHasExactDeg] at hPdeg hNdeg
      rcases hzero with hp0 | hnum0
      · exact hPdeg.1 hp0
      · exact hNdeg.1 (hnum_map.trans hnum0)
    rw [or_iff_left hdegFalse, htq0]
    by_cases hc : c = 0
    · subst hc
      simp only [↓reduceIte, IntQFFormula.eval, IntQFFormula.eval_polyAllCoeffsZero, iff_true]
      change px = 0 ∨ num.map f = 0
      rwa [hnum_map]
    · simp [hc, IntQFFormula.eval, Ne.symm hc]
  · push Not at hzero
    rcases hzero with ⟨hpne, hnumne⟩
    have hzeroFalse : ¬ (if c = 0 then
        IntQFFormula.disj (IntQFFormula.polyAllCoeffsZero P) (IntQFFormula.polyAllCoeffsZero num)
      else IntQFFormula.bot).eval x := by
      split_ifs
      · simp only [IntQFFormula.eval, IntQFFormula.eval_polyAllCoeffsZero]
        change ¬ (px = 0 ∨ num.map f = 0)
        rw [hnum_map]
        exact fun h => h.elim hpne hnumne
      · simp [IntQFFormula.eval]
    rw [or_iff_right hzeroFalse]
    have hP_le : px.natDegree < P.natDegree + 1 := Nat.lt_succ_of_le Polynomial.natDegree_map_le
    have hN_le : (derivative px * qx).natDegree < num.natDegree + 1 := by
      rw [← hnum_map]
      exact Nat.lt_succ_of_le Polynomial.natDegree_map_le
    have hbranch : ∀ dP dQ,
        ((IntQFFormula.polyHasExactDeg P dP).eval x ∧
         (IntQFFormula.polyHasExactDeg num dQ).eval x) ↔
          dP = px.natDegree ∧ dQ = (derivative px * qx).natDegree := by
      intro dP dQ
      rw [IntQFFormula.eval_polyHasExactDeg, IntQFFormula.eval_polyHasExactDeg]
      change (px ≠ 0 ∧ px.natDegree = dP) ∧ (num.map f ≠ 0 ∧ (num.map f).natDegree = dQ) ↔ _
      rw [hnum_map]
      exact ⟨fun h => ⟨h.1.2.symm, h.2.2.symm⟩,
        fun h => ⟨⟨hpne, h.1.symm⟩, ⟨hnumne, h.2.symm⟩⟩⟩
    constructor
    · rintro ⟨_, ⟨dP, _, dQ, _, rfl⟩, hPdeg, hNdeg, hpmv⟩
      have hdegs := (hbranch dP dQ).mp ⟨hPdeg, hNdeg⟩
      rcases hdegs with ⟨rfl, rfl⟩
      rw [eval_permMinusVarEqFormula] at hpmv
      let N := (derivative px * qx).natDegree + 1
      have hmap_scaled : (P * (1 + Polynomial.X ^ 2) ^ N).map f =
          px * (1 + Polynomial.X ^ 2 : R[X]) ^ N := by
        simp [px, Polynomial.map_mul, Polynomial.map_pow, Polynomial.map_add]
      have hdeg_scaled : (px * (1 + Polynomial.X ^ 2 : R[X]) ^ N).natDegree =
          px.natDegree + 2 * N := by
        rw [Polynomial.natDegree_mul hpne (one_add_X_sq_monic.pow N).ne_zero,
          one_add_X_sq_pow_natDegree]
      have hlt : (derivative px * qx).natDegree <
          (px * (1 + Polynomial.X ^ 2 : R[X]) ^ N).natDegree := by
        rw [hdeg_scaled]
        omega
      rw [t5_01_tarskiQuery_scaled_signedPsc hpne qx hlt]
      rw [← hpmv, List.map_map]
      congr 1
      rw [hdeg_scaled]
      refine List.map_congr_left fun j _ => ?_
      change Polynomial.signedPsc (px * (1 + Polynomial.X ^ 2) ^ N) (derivative px * qx)
        (px.natDegree + 2 * N) (derivative px * qx).natDegree j =
        f (Polynomial.signedPsc (P * (1 + Polynomial.X ^ 2) ^ N) num
          (px.natDegree + 2 * N) (derivative px * qx).natDegree j)
      rw [← Polynomial.signedPsc_map_map f, hmap_scaled, hnum_map]
    · intro htq
      let dP := px.natDegree
      let dQ := (derivative px * qx).natDegree
      let N := dQ + 1
      refine ⟨_, ⟨dP, hP_le, dQ, hN_le, rfl⟩, ?_⟩
      have hdegs := (hbranch dP dQ).mpr ⟨rfl, rfl⟩
      refine ⟨hdegs.1, hdegs.2, ?_⟩
      rw [eval_permMinusVarEqFormula]
      have hmap_scaled : (P * (1 + Polynomial.X ^ 2) ^ N).map f =
          px * (1 + Polynomial.X ^ 2 : R[X]) ^ N := by
        simp [px, Polynomial.map_mul, Polynomial.map_pow, Polynomial.map_add]
      have hdeg_scaled : (px * (1 + Polynomial.X ^ 2 : R[X]) ^ N).natDegree =
          dP + 2 * N := by
        rw [Polynomial.natDegree_mul hpne (one_add_X_sq_monic.pow N).ne_zero,
          one_add_X_sq_pow_natDegree]
      have hlt : (derivative px * qx).natDegree <
          (px * (1 + Polynomial.X ^ 2 : R[X]) ^ N).natDegree := by
        rw [hdeg_scaled]
        omega
      rw [← htq, t5_01_tarskiQuery_scaled_signedPsc hpne qx hlt, List.map_map]
      congr 1
      rw [hdeg_scaled]
      refine List.map_congr_left fun j _ => ?_
      change f (Polynomial.signedPsc (P * (1 + Polynomial.X ^ 2) ^ N) num (dP + 2 * N) dQ j) =
        Polynomial.signedPsc (px * (1 + Polynomial.X ^ 2) ^ N) (derivative px * qx)
          (dP + 2 * N) dQ j
      rw [← Polynomial.signedPsc_map_map f, hmap_scaled, hnum_map]

/-! ## Stage 3 & 4: One-Variable Existential Elimination over `ℤ` -/

/-- Sign of `(-1) ^ d * s` for a `SignType` value `s`. -/
def signAtNegInf (d : ℕ) (s : SignType) : SignType :=
  if d % 2 = 0 then s else -s

private theorem signAtNegInf_involutive (d : ℕ) (s : SignType) :
    signAtNegInf d (signAtNegInf d s) = s := by
  unfold signAtNegInf
  split_ifs <;> simp

private theorem signAtNegInf_eq_iff (d : ℕ) (s t : SignType) :
    signAtNegInf d s = t ↔ s = signAtNegInf d t := by
  constructor
  · rintro rfl; exact (signAtNegInf_involutive d s).symm
  · rintro rfl; exact signAtNegInf_involutive d t

private theorem sign_neg_eq {R : Type*} [CommRing R] [LinearOrder R] [IsStrictOrderedRing R]
    (a : R) : SignType.sign (-a) = -SignType.sign a := by
  rcases lt_trichotomy a 0 with hlt | rfl | hgt
  · rw [sign_neg hlt, sign_pos (neg_pos.mpr hlt)]; rfl
  · simp
  · rw [sign_pos hgt, sign_neg (neg_lt_zero.mpr hgt)]

/-- For sufficiently large `t` in any linearly ordered field, `sign (q.eval t) = sign q.leadingCoeff`. -/
private theorem exists_large_sign_eval_eq_leadingCoeff
    {R : Type*} [Field R] [LinearOrder R] [IsStrictOrderedRing R]
    {q : R[X]} (hq : q ≠ 0) (B : R) :
    ∃ t : R, B ≤ t ∧ SignType.sign (q.eval t) = SignType.sign q.leadingCoeff := by
  let d := q.natDegree
  let c := q.leadingCoeff
  have hc : c ≠ 0 := Polynomial.leadingCoeff_ne_zero.mpr hq
  have hc_pos : 0 < |c| := abs_pos.mpr hc
  let S : R := ∑ k ∈ Finset.range d, |q.coeff k|
  let t : R := max (max B 1) (S / |c| + 1)
  have htB : B ≤ t := le_trans (le_max_left B 1) (le_max_left _ _)
  have ht1 : (1 : R) ≤ t := le_trans (le_max_right B 1) (le_max_left _ _)
  have ht0 : 0 < t := lt_of_lt_of_le zero_lt_one ht1
  have htS : S / |c| + 1 ≤ t := le_max_right _ _
  refine ⟨t, htB, ?_⟩
  rcases eq_or_ne d 0 with hd0 | hdne
  · have hqC : q = Polynomial.C c := by
      simpa [c, Polynomial.leadingCoeff, d, hd0] using Polynomial.eq_C_of_natDegree_eq_zero hd0
    rw [hqC, Polynomial.eval_C, Polynomial.leadingCoeff_C]
  · have hdpos : 0 < d := Nat.pos_of_ne_zero hdne
    have hsplit : q.eval t = c * t ^ d + ∑ k ∈ Finset.range d, q.coeff k * t ^ k := by
      rw [Polynomial.eval_eq_sum_range, Finset.sum_range_succ, add_comm]
      rfl
    have htail_bound : |∑ k ∈ Finset.range d, q.coeff k * t ^ k| ≤ S * t ^ (d - 1) := by
      calc
        |∑ k ∈ Finset.range d, q.coeff k * t ^ k|
          ≤ ∑ k ∈ Finset.range d, |q.coeff k * t ^ k| := Finset.abs_sum_le_sum_abs _ _
        _ = ∑ k ∈ Finset.range d, |q.coeff k| * t ^ k := by
            refine Finset.sum_congr rfl fun k _ => ?_
            rw [abs_mul, abs_of_pos (pow_pos ht0 k)]
        _ ≤ ∑ k ∈ Finset.range d, |q.coeff k| * t ^ (d - 1) := by
            refine Finset.sum_le_sum fun k hk => ?_
            have hkle : k ≤ d - 1 := Nat.le_sub_one_of_lt (Finset.mem_range.mp hk)
            exact mul_le_mul_of_nonneg_left (pow_le_pow_right₀ ht1 hkle) (abs_nonneg _)
        _ = S * t ^ (d - 1) := by rw [Finset.sum_mul]
    have hstrict : S * t ^ (d - 1) < |c| * t ^ d := by
      have hSt : S < |c| * t := by
        have h1 : S / |c| < t := lt_of_lt_of_le (lt_add_one _) htS
        have h2 := (div_lt_iff₀ hc_pos).mp h1
        linarith [mul_comm |c| t]
      have hpow_eq : t ^ d = t * t ^ (d - 1) := by
        conv_lhs => rw [show d = (d - 1) + 1 by omega, pow_succ, mul_comm]
      rw [hpow_eq, ← mul_assoc]
      exact mul_lt_mul_of_pos_right hSt (pow_pos ht0 _)
    have hlt_abs : |∑ k ∈ Finset.range d, q.coeff k * t ^ k| < |c * t ^ d| := by
      rw [abs_mul, abs_of_pos (pow_pos ht0 d)]
      exact lt_of_le_of_lt htail_bound hstrict
    rcases lt_or_gt_of_ne hc with hc_neg | hc_pos'
    · have hmain_neg : c * t ^ d < 0 := mul_neg_of_neg_of_pos hc_neg (pow_pos ht0 d)
      have hval_neg : q.eval t < 0 := by
        rw [hsplit]
        have hle := le_abs_self (∑ k ∈ Finset.range d, q.coeff k * t ^ k)
        rw [abs_of_neg hmain_neg] at hlt_abs
        linarith
      rw [sign_neg hval_neg, sign_neg hc_neg]
    · have hmain_pos : 0 < c * t ^ d := mul_pos hc_pos' (pow_pos ht0 d)
      have hval_pos : 0 < q.eval t := by
        rw [hsplit]
        have hle := neg_abs_le (∑ k ∈ Finset.range d, q.coeff k * t ^ k)
        rw [abs_of_pos hmain_pos] at hlt_abs
        linarith
      rw [sign_pos hval_pos, sign_pos hc_pos']

/-- If all roots of a nonzero polynomial `q` over a real closed field lie strictly below `b`, then
`sign (q.eval b) = sign q.leadingCoeff`. -/
private theorem sign_eval_of_roots_lt
    {R : Type*} [Field R] [LinearOrder R] [IsStrictOrderedRing R] [IsRealClosed R]
    {q : R[X]} (hq : q ≠ 0) {b : R} (hb : ∀ z : R, q.eval z = 0 → z < b) :
    SignType.sign (q.eval b) = SignType.sign q.leadingCoeff := by
  obtain ⟨t, hbt, ht⟩ := exists_large_sign_eval_eq_leadingCoeff hq b
  have hconst : SignType.sign (q.eval b) = SignType.sign (q.eval t) :=
    q.sign_eval_const hbt fun z hz hz0 => (hb z hz0).not_ge hz.1
  exact hconst.trans ht

/-- If all roots of a nonzero polynomial `q` over a real closed field lie strictly above `-b`, then
`sign (q.eval (-b)) = signAtNegInf q.natDegree (sign q.leadingCoeff)`. -/
private theorem sign_eval_neg_of_roots_gt
    {R : Type*} [Field R] [LinearOrder R] [IsStrictOrderedRing R] [IsRealClosed R]
    {q : R[X]} (hq : q ≠ 0) {b : R} (hb : ∀ z : R, q.eval z = 0 → -b < z) :
    SignType.sign (q.eval (-b)) = signAtNegInf q.natDegree (SignType.sign q.leadingCoeff) := by
  let r : R[X] := q.comp (-Polynomial.X)
  have hr_eval : ∀ x : R, r.eval x = q.eval (-x) := fun x => by
    simp [r, Polynomial.eval_comp]
  have hr_ne : r ≠ 0 := by
    intro h0
    have : q = 0 := by
      have h1 : r.comp (-Polynomial.X) = q := by
        simp [r, Polynomial.comp_assoc]
      rw [h0, Polynomial.zero_comp] at h1
      exact h1.symm
    exact hq this
  have hrb : ∀ z : R, r.eval z = 0 → z < b := by
    intro z hz
    rw [hr_eval] at hz
    linarith [hb (-z) hz]
  have hsign := sign_eval_of_roots_lt hr_ne hrb
  rw [hr_eval] at hsign
  have hlc : r.leadingCoeff = (-1 : R) ^ q.natDegree * q.leadingCoeff := by
    have hcomp_lc : (q.comp (-Polynomial.X)).leadingCoeff =
        q.leadingCoeff * (-Polynomial.X : R[X]).leadingCoeff ^ q.natDegree := by
      rw [Polynomial.leadingCoeff_comp (by simp)]
    rw [hcomp_lc, Polynomial.leadingCoeff_neg, Polynomial.leadingCoeff_X, mul_comm]
  rw [hsign, hlc]
  unfold signAtNegInf
  by_cases heven : q.natDegree % 2 = 0
  · simp only [heven, ↓reduceIte]
    have hpow : (-1 : R) ^ q.natDegree = 1 := (Nat.even_iff.mpr heven).neg_one_pow
    rw [hpow, one_mul]
  · simp only [heven, ↓reduceIte]
    have hodd : Odd q.natDegree := Nat.odd_iff.mpr (by omega)
    rw [hodd.neg_one_pow, neg_one_mul, sign_neg_eq]

/-- Explicit `IntQFFormula m` expressing `0 < signCount (M_x.roots.toFinset) P_x σ` using
`fullInverse_mulVec_tarskiQuery` over the finite integer range `[-(M.natDegree), +(M.natDegree)]`. -/
noncomputable def rootSignCountPosFormula {m k : ℕ}
    (M : (MvPolynomial (Fin m) ℤ)[X]) (P : Fin k → (MvPolynomial (Fin m) ℤ)[X])
    (σ : Fin k → SignType) : IntQFFormula m :=
  let B : ℕ := M.natDegree
  let rangeFinset : Finset ℤ := Finset.Icc (-(B : ℤ)) (B : ℤ)
  let allTuples : List ((Fin k → Fin 3) → ℤ) :=
    (Fintype.piFinset fun _ : Fin k → Fin 3 => rangeFinset).toList
  let goodTuples := allTuples.filter fun τ =>
    decide (0 < (fullInverse (Fin k) *ᵥ (fun e => (τ e : ℚ))) σ)
  let exps : List (Fin k → Fin 3) := (Finset.univ : Finset (Fin k → Fin 3)).toList
  IntQFFormula.disjList (goodTuples.map fun τ =>
    IntQFFormula.conjList (exps.map fun e =>
      tarskiQueryEqFormula M (∏ j : Fin k, P j ^ (e j).val) (τ e)))

private theorem tarskiQuery_abs_le_natDegree
    {R : Type*} [Field R] [LinearOrder R] [IsStrictOrderedRing R]
    (p q : R[X]) :
    |Polynomial.tarskiQuery p q| ≤ (p.natDegree : ℤ) := by
  classical
  rw [Polynomial.tarskiQuery_eq_sum]
  calc
    |∑ x ∈ p.roots.toFinset, (SignType.sign (q.eval x) : ℤ)|
      ≤ ∑ x ∈ p.roots.toFinset, |(SignType.sign (q.eval x) : ℤ)| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ _x ∈ p.roots.toFinset, (1 : ℤ) := by
        refine Finset.sum_le_sum fun x _ => ?_
        cases SignType.sign (q.eval x) <;> decide
    _ = (p.roots.toFinset.card : ℤ) := by simp
    _ ≤ (p.roots.card : ℤ) := Int.ofNat_le.mpr (Multiset.toFinset_card_le _)
    _ ≤ (p.natDegree : ℤ) := Int.ofNat_le.mpr (Polynomial.card_roots' p)

private theorem eval_rootSignCountPosFormula
    {R : Type*} [Field R] [LinearOrder R] [IsStrictOrderedRing R] [IsRealClosed R]
    {m k : ℕ} (M : (MvPolynomial (Fin m) ℤ)[X]) (P : Fin k → (MvPolynomial (Fin m) ℤ)[X])
    (σ : Fin k → SignType) (x : Fin m → R) :
    (rootSignCountPosFormula M P σ).eval x ↔
      0 < Finset.signCount (M.map (MvPolynomial.aeval (R := ℤ) x).toRingHom).roots.toFinset
        (fun j => (P j).map (MvPolynomial.aeval (R := ℤ) x).toRingHom) σ := by
  classical
  let f := (MvPolynomial.aeval (R := ℤ) x).toRingHom
  let Mx : R[X] := M.map f
  let Px : Fin k → R[X] := fun j => (P j).map f
  let τ₀ : (Fin k → Fin 3) → ℤ := fun e =>
    Polynomial.tarskiQuery Mx (∏ j : Fin k, Px j ^ (e j).val)
  have hτ₀_bound : ∀ e, τ₀ e ∈ Finset.Icc (-(M.natDegree : ℤ)) (M.natDegree : ℤ) := by
    intro e
    have habs : |τ₀ e| ≤ (M.natDegree : ℤ) :=
      le_trans (tarskiQuery_abs_le_natDegree Mx _) (Int.ofNat_le.mpr Polynomial.natDegree_map_le)
    rw [Finset.mem_Icc]
    exact abs_le.mp habs
  have hprod_map : ∀ e : Fin k → Fin 3,
      (∏ j : Fin k, P j ^ (e j).val).map f = ∏ j : Fin k, Px j ^ (e j).val := by
    intro e
    simp [Px, Polynomial.map_prod, Polynomial.map_pow]
  have hinv : (fullInverse (Fin k) *ᵥ (fun e => (τ₀ e : ℚ))) σ =
      (Finset.signCount Mx.roots.toFinset Px σ : ℚ) :=
    congrFun (Polynomial.fullInverse_mulVec_tarskiQuery Mx Px) σ
  simp only [rootSignCountPosFormula, IntQFFormula.eval_disjList, List.mem_map, List.mem_filter,
    Finset.mem_toList, Fintype.mem_piFinset, decide_eq_true_eq]
  constructor
  · rintro ⟨_, ⟨τ, ⟨_, hpos⟩, rfl⟩, hmatch⟩
    rw [IntQFFormula.eval_conjList] at hmatch
    have hτeq : τ = τ₀ := by
      ext e
      have he := hmatch _ (List.mem_map.mpr ⟨e, Finset.mem_toList.mpr (Finset.mem_univ e), rfl⟩)
      rw [t5_02_tarskiQuery_intQF] at he
      change Polynomial.tarskiQuery Mx ((∏ j : Fin k, P j ^ (e j).val).map f) = τ e at he
      rw [hprod_map] at he
      exact he.symm
    subst hτeq
    rw [hinv, Nat.cast_pos] at hpos
    exact hpos
  · intro hpos
    refine ⟨_, ⟨τ₀, ⟨hτ₀_bound, ?_⟩, rfl⟩, ?_⟩
    · rw [hinv, Nat.cast_pos]
      exact hpos
    · rw [IntQFFormula.eval_conjList]
      intro φ hφ
      rcases List.mem_map.mp hφ with ⟨e, _, rfl⟩
      rw [t5_02_tarskiQuery_intQF]
      change Polynomial.tarskiQuery Mx ((∏ j : Fin k, P j ^ (e j).val).map f) = τ₀ e
      rw [hprod_map]

/-- Explicit `IntQFFormula m` eliminating `∃ t : R` from a finite integer-polynomial sign system
`∀ j : Fin k, sign (F j (Fin.cons t x)) = σ j`, including empty families (`k = 0`), zero subsets
(`S = ∅`), and arbitrary degree drops. -/
noncomputable def elimExistsSignBlock {m k : ℕ}
    (F : Fin k → MvPolynomial (Fin (m + 1)) ℤ) (σ : Fin k → SignType) : IntQFFormula m :=
  let P : Fin k → (MvPolynomial (Fin m) ℤ)[X] := fun j => MvPolynomial.finSuccEquiv ℤ m (F j)
  let allSubsets : List (Finset (Fin k)) := (Finset.univ : Finset (Finset (Fin k))).toList
  IntQFFormula.disjList (allSubsets.map fun S =>
    if ∀ j : Fin k, j ∉ S → σ j = .zero then
      let degChoices : List (Fin k → ℕ) :=
        (Fintype.piFinset fun j : Fin k =>
          if j ∈ S then Finset.range ((P j).natDegree + 1) else {0}).toList
      let zeroCond : IntQFFormula m :=
        IntQFFormula.conjList (((List.finRange k).filter fun j => j ∉ S).map fun j =>
          IntQFFormula.polyAllCoeffsZero (P j))
      let M : (MvPolynomial (Fin m) ℤ)[X] := ∏ j ∈ S, P j
      IntQFFormula.disjList (degChoices.map fun d =>
        let degCond : IntQFFormula m :=
          IntQFFormula.conjList (((List.finRange k).filter fun j => j ∈ S).map fun j =>
            IntQFFormula.polyHasExactDeg (P j) (d j))
        let posInfCond : IntQFFormula m :=
          IntQFFormula.conjList (((List.finRange k).filter fun j => j ∈ S).map fun j =>
            IntQFFormula.signEq ((P j).coeff (d j)) (σ j))
        let negInfCond : IntQFFormula m :=
          IntQFFormula.conjList (((List.finRange k).filter fun j => j ∈ S).map fun j =>
            IntQFFormula.signEq ((P j).coeff (d j)) (signAtNegInf (d j) (σ j)))
        let rootsCond : IntQFFormula m := rootSignCountPosFormula M P σ
        let critCond : IntQFFormula m := rootSignCountPosFormula (derivative M) P σ
        .conj zeroCond (.conj degCond
          (.disj posInfCond (.disj negInfCond (.disj rootsCond critCond)))))
    else .bot)

private theorem aeval_cons_eq_eval_map_finSuccEquiv {R : Type*} [CommRing R] {m : ℕ}
    (x : Fin m → R) (t : R) (f : MvPolynomial (Fin (m + 1)) ℤ) :
    MvPolynomial.aeval (Fin.cons t x) f =
      ((MvPolynomial.finSuccEquiv ℤ m f).map (MvPolynomial.aeval (R := ℤ) x).toRingHom).eval t := by
  induction f using MvPolynomial.induction_on with
  | C a =>
    simp
  | add p q ihp ihq =>
    simp [map_add, Polynomial.eval_add, ihp, ihq]
  | mul_X p i ih =>
    cases i using Fin.cases with
    | zero =>
      simp [map_mul, Polynomial.eval_mul, MvPolynomial.finSuccEquiv_X_zero, ih]
    | succ j =>
      simp [map_mul, Polynomial.eval_mul, MvPolynomial.finSuccEquiv_X_succ, ih]

/-- **T5.3 (1-variable existential elimination for finite integer-polynomial sign blocks):**
Over any real closed ordered field `R`, for any `k : ℕ` (including `k = 0`), any
`F : Fin k → MvPolynomial (Fin (m + 1)) ℤ`, any `σ : Fin k → SignType`, and every `x : Fin m → R`,
`elimExistsSignBlock F σ` holds at `x` if and only if there exists `t : R` realizing the sign
vector `σ` on `F` at `Fin.cons t x`. -/
theorem t5_03_elimExistsSignBlock
    {R : Type*} [Field R] [LinearOrder R] [IsStrictOrderedRing R] [IsRealClosed R]
    {m k : ℕ} (F : Fin k → MvPolynomial (Fin (m + 1)) ℤ) (σ : Fin k → SignType) (x : Fin m → R) :
    (elimExistsSignBlock F σ).eval x ↔
      ∃ t : R, ∀ j : Fin k, SignType.sign (MvPolynomial.aeval (Fin.cons t x) (F j)) = σ j := by
  classical
  let f := (MvPolynomial.aeval (R := ℤ) x).toRingHom
  let P : Fin k → (MvPolynomial (Fin m) ℤ)[X] := fun j => MvPolynomial.finSuccEquiv ℤ m (F j)
  let Px : Fin k → R[X] := fun j => (P j).map f
  have heval : ∀ (t : R) (j : Fin k), MvPolynomial.aeval (Fin.cons t x) (F j) = (Px j).eval t :=
    fun t j => aeval_cons_eq_eval_map_finSuccEquiv x t (F j)
  simp_rw [heval]
  let S₀ : Finset (Fin k) := Finset.univ.filter fun j => Px j ≠ 0
  let d₀ : Fin k → ℕ := fun j => if j ∈ S₀ then (Px j).natDegree else 0
  have hd₀_mem : ∀ j : Fin k,
      d₀ j ∈ if j ∈ S₀ then Finset.range ((P j).natDegree + 1) else {0} := by
    intro j
    by_cases hj : j ∈ S₀
    · simp only [d₀, hj, ↓reduceIte, Finset.mem_range]
      exact Nat.lt_succ_of_le Polynomial.natDegree_map_le
    · simp [d₀, hj]
  let M₀ : (MvPolynomial (Fin m) ℤ)[X] := ∏ j ∈ S₀, P j
  have hM₀_map : M₀.map f = sampleProduct Px := by
    rw [sampleProduct_def, Polynomial.map_prod]
    refine Finset.prod_congr ?_ fun _ _ => rfl
    ext j
    simp [S₀]
  have hM₀_ne : sampleProduct Px ≠ 0 := sampleProduct_ne_zero Px
  have hM₀_deriv_map : (derivative M₀).map f = derivative (sampleProduct Px) := by
    rw [← Polynomial.derivative_map, hM₀_map]
  let b : R := (∑ z ∈ (sampleProduct Px).roots.toFinset, |z|) + 1
  have hroots_bound : ∀ j ∈ S₀, ∀ z : R, (Px j).eval z = 0 → -b < z ∧ z < b := by
    intro j hj z hz
    have hjne : Px j ≠ 0 := (Finset.mem_filter.mp hj).2
    have hzm : (sampleProduct Px).eval z = 0 :=
      Polynomial.eval_eq_zero_of_dvd_of_eval_eq_zero (dvd_sampleProduct Px hjne) hz
    have hzmem : z ∈ (sampleProduct Px).roots.toFinset :=
      Multiset.mem_toFinset.mpr ((Polynomial.mem_roots hM₀_ne).mpr hzm)
    have hs : |z| ≤ ∑ w ∈ (sampleProduct Px).roots.toFinset, |w| :=
      Finset.single_le_sum (fun w _ => abs_nonneg w) hzmem
    have h1 := neg_abs_le z
    have h2 := le_abs_self z
    dsimp only [b]
    constructor <;> linarith
  have hsign_pos_b : ∀ j ∈ S₀,
      SignType.sign ((Px j).eval b) = SignType.sign (MvPolynomial.aeval (R := ℤ) x ((P j).coeff (d₀ j))) := by
    intro j hj
    have hjne : Px j ≠ 0 := (Finset.mem_filter.mp hj).2
    have h := sign_eval_of_roots_lt hjne fun z hz => (hroots_bound j hj z hz).2
    have hlc : (Px j).leadingCoeff = MvPolynomial.aeval (R := ℤ) x ((P j).coeff (d₀ j)) := by
      simp only [d₀, hj, ↓reduceIte, Polynomial.leadingCoeff, Px, Polynomial.coeff_map]
      rfl
    rw [h, hlc]
  have hsign_neg_b : ∀ j ∈ S₀,
      SignType.sign ((Px j).eval (-b)) =
        signAtNegInf (d₀ j) (SignType.sign (MvPolynomial.aeval (R := ℤ) x ((P j).coeff (d₀ j)))) := by
    intro j hj
    have hjne : Px j ≠ 0 := (Finset.mem_filter.mp hj).2
    have h := sign_eval_neg_of_roots_gt hjne fun z hz => (hroots_bound j hj z hz).1
    have hlc : (Px j).leadingCoeff = MvPolynomial.aeval (R := ℤ) x ((P j).coeff (d₀ j)) := by
      simp only [d₀, hj, ↓reduceIte, Polynomial.leadingCoeff, Px, Polynomial.coeff_map]
      rfl
    have hdeg : (Px j).natDegree = d₀ j := by simp [d₀, hj]
    rw [h, hlc, hdeg]
  have hstratum : ∀ (S : Finset (Fin k)) (d : Fin k → ℕ),
      (∀ j : Fin k, j ∉ S → d j = 0) →
      (((∀ j : Fin k, j ∉ S → Px j = 0) ∧
        (∀ j : Fin k, j ∈ S → Px j ≠ 0 ∧ (Px j).natDegree = d j)) ↔
       S = S₀ ∧ d = d₀) := by
    intro S d hdout
    constructor
    · rintro ⟨hzero, hdeg⟩
      have hS : S = S₀ := by
        ext j
        simp only [S₀, Finset.mem_filter, Finset.mem_univ, true_and]
        by_cases hj : j ∈ S
        · exact iff_of_true hj (hdeg j hj).1
        · exact iff_of_false hj (not_not.mpr (hzero j hj))
      subst hS
      refine ⟨rfl, ?_⟩
      ext j
      by_cases hj : j ∈ S₀
      · simp [d₀, hj, (hdeg j hj).2]
      · simp [d₀, hj, hdout j hj]
    · rintro ⟨rfl, rfl⟩
      refine ⟨fun j hj => ?_, fun j hj => ?_⟩
      · simp only [S₀, Finset.mem_filter, Finset.mem_univ, true_and, not_not] at hj
        exact hj
      · exact ⟨(Finset.mem_filter.mp hj).2, by simp [d₀, hj]⟩
  by_cases hσzero : ∀ j : Fin k, j ∉ S₀ → σ j = .zero
  · constructor
    · intro hlhs
      simp only [elimExistsSignBlock, IntQFFormula.eval_disjList, List.mem_map,
        Finset.mem_toList, Finset.mem_univ, true_and] at hlhs
      rcases hlhs with ⟨_, ⟨S, rfl⟩, hS⟩
      split_ifs at hS with hσS
      · simp only [IntQFFormula.eval_disjList, List.mem_map, Finset.mem_toList,
          Fintype.mem_piFinset] at hS
        rcases hS with ⟨_, ⟨d, hd, rfl⟩, hzeroCond, hdegCond, hfour⟩
        simp only [IntQFFormula.eval_conjList, List.mem_map, List.mem_filter, List.mem_finRange,
          true_and, decide_eq_true_eq, forall_exists_index, and_imp, forall_apply_eq_imp_iff₂,
          IntQFFormula.eval_polyAllCoeffsZero, IntQFFormula.eval_polyHasExactDeg] at hzeroCond hdegCond
        have hdout : ∀ j : Fin k, j ∉ S → d j = 0 := by
          intro j hj
          have := hd j
          simpa [hj] using this
        have hEq := (hstratum S d hdout).mp ⟨hzeroCond, hdegCond⟩
        rcases hEq with ⟨rfl, rfl⟩
        rcases hfour with hpos | hneg | hroots | hcrit
        · refine ⟨b, fun j => ?_⟩
          by_cases hj : j ∈ S₀
          · rw [hsign_pos_b j hj]
            simp only [IntQFFormula.eval_conjList, List.mem_map, List.mem_filter, List.mem_finRange,
              true_and, decide_eq_true_eq, forall_exists_index, and_imp, forall_apply_eq_imp_iff₂,
              IntQFFormula.eval_signEq] at hpos
            exact hpos j hj
          · have h0 : Px j = 0 := by
              simpa [S₀] using hj
            simp [h0, hσzero j hj]
        · refine ⟨-b, fun j => ?_⟩
          by_cases hj : j ∈ S₀
          · rw [hsign_neg_b j hj]
            simp only [IntQFFormula.eval_conjList, List.mem_map, List.mem_filter, List.mem_finRange,
              true_and, decide_eq_true_eq, forall_exists_index, and_imp, forall_apply_eq_imp_iff₂,
              IntQFFormula.eval_signEq] at hneg
            exact (signAtNegInf_eq_iff _ _ _).mpr (hneg j hj)
          · have h0 : Px j = 0 := by
              simpa [S₀] using hj
            simp [h0, hσzero j hj]
        · rw [eval_rootSignCountPosFormula] at hroots
          change 0 < Finset.signCount (M₀.map f).roots.toFinset Px σ at hroots
          rw [hM₀_map, Finset.signCount_pos] at hroots
          rcases hroots with ⟨t, _, ht⟩
          exact ⟨t, ht⟩
        · rw [eval_rootSignCountPosFormula] at hcrit
          change 0 < Finset.signCount ((derivative M₀).map f).roots.toFinset Px σ at hcrit
          rw [hM₀_deriv_map, Finset.signCount_pos] at hcrit
          rcases hcrit with ⟨t, _, ht⟩
          exact ⟨t, ht⟩
      · exact hS.elim
    · rintro ⟨t, ht⟩
      obtain ⟨y, hy, hsign⟩ := exists_mem_signSamples_sign_eq Px t
      have hy_σ : ∀ j : Fin k, SignType.sign ((Px j).eval y) = σ j :=
        fun j => (hsign j).trans (ht j)
      simp only [elimExistsSignBlock, IntQFFormula.eval_disjList, List.mem_map,
        Finset.mem_toList, Finset.mem_univ, true_and]
      refine ⟨_, ⟨S₀, rfl⟩, ?_⟩
      split_ifs
      simp only [IntQFFormula.eval_disjList, List.mem_map, Finset.mem_toList,
        Fintype.mem_piFinset]
      refine ⟨_, ⟨d₀, hd₀_mem, rfl⟩, ?_, ?_, ?_⟩
      · simp only [IntQFFormula.eval_conjList, List.mem_map, List.mem_filter, List.mem_finRange,
          true_and, decide_eq_true_eq, forall_exists_index, and_imp, forall_apply_eq_imp_iff₂,
          IntQFFormula.eval_polyAllCoeffsZero]
        intro j hj
        change Px j = 0
        simpa [S₀] using hj
      · simp only [IntQFFormula.eval_conjList, List.mem_map, List.mem_filter, List.mem_finRange,
          true_and, decide_eq_true_eq, forall_exists_index, and_imp, forall_apply_eq_imp_iff₂,
          IntQFFormula.eval_polyHasExactDeg]
        intro j hj
        change Px j ≠ 0 ∧ (Px j).natDegree = d₀ j
        exact ⟨(Finset.mem_filter.mp hj).2, by simp [d₀, hj]⟩
      · rw [Polynomial.mem_signSamples] at hy
        rcases hy with hy_root | hy_crit | rfl | rfl
        · right; right; left
          rw [eval_rootSignCountPosFormula]
          change 0 < Finset.signCount (M₀.map f).roots.toFinset Px σ
          rw [hM₀_map, Finset.signCount_pos]
          exact ⟨y, hy_root, hy_σ⟩
        · right; right; right
          rw [eval_rootSignCountPosFormula]
          change 0 < Finset.signCount ((derivative M₀).map f).roots.toFinset Px σ
          rw [hM₀_deriv_map, Finset.signCount_pos]
          exact ⟨y, hy_crit, hy_σ⟩
        · right; left
          simp only [IntQFFormula.eval_conjList, List.mem_map, List.mem_filter, List.mem_finRange,
            true_and, decide_eq_true_eq, forall_exists_index, and_imp, forall_apply_eq_imp_iff₂,
            IntQFFormula.eval_signEq]
          intro j hj
          exact (signAtNegInf_eq_iff _ _ _).mp ((hsign_neg_b j hj).symm.trans (hy_σ j))
        · left
          simp only [IntQFFormula.eval_conjList, List.mem_map, List.mem_filter, List.mem_finRange,
            true_and, decide_eq_true_eq, forall_exists_index, and_imp, forall_apply_eq_imp_iff₂,
            IntQFFormula.eval_signEq]
          intro j hj
          exact (hsign_pos_b j hj).symm.trans (hy_σ j)
  · constructor
    · intro hlhs
      exfalso
      simp only [elimExistsSignBlock, IntQFFormula.eval_disjList, List.mem_map,
        Finset.mem_toList, Finset.mem_univ, true_and] at hlhs
      rcases hlhs with ⟨_, ⟨S, rfl⟩, hS⟩
      split_ifs at hS with hσS
      · simp only [IntQFFormula.eval_disjList, List.mem_map, Finset.mem_toList,
          Fintype.mem_piFinset] at hS
        rcases hS with ⟨_, ⟨d, hd, rfl⟩, hzeroCond, hdegCond, _⟩
        simp only [IntQFFormula.eval_conjList, List.mem_map, List.mem_filter, List.mem_finRange,
          true_and, decide_eq_true_eq, forall_exists_index, and_imp, forall_apply_eq_imp_iff₂,
          IntQFFormula.eval_polyAllCoeffsZero, IntQFFormula.eval_polyHasExactDeg] at hzeroCond hdegCond
        have hdout : ∀ j : Fin k, j ∉ S → d j = 0 := fun j hj => by simpa [hj] using hd j
        have hEq := (hstratum S d hdout).mp ⟨hzeroCond, hdegCond⟩
        rcases hEq with ⟨rfl, rfl⟩
        exact hσzero hσS
      · exact hS
    · rintro ⟨t, ht⟩
      exfalso
      apply hσzero
      intro j hj
      have h0 : Px j = 0 := by simpa [S₀] using hj
      have := ht j
      simpa [h0] using this.symm

/-- Explicit 1-variable existential quantifier elimination on any `IntQFFormula (m + 1)`. -/
noncomputable def elimExistsIntQF {m : ℕ} (ψ : IntQFFormula (m + 1)) : IntQFFormula m :=
  let L := ψ.atoms
  let F : Fin L.length → MvPolynomial (Fin (m + 1)) ℤ := fun j => L[j]
  let allSigns : List (Fin L.length → SignType) :=
    (Finset.univ : Finset (Fin L.length → SignType)).toList
  IntQFFormula.disjList
    ((allSigns.filter fun σ => IntQFFormula.evalFromSignVec F σ ψ).map fun σ =>
      elimExistsSignBlock F σ)

/-- **T5.4 (1-variable existential elimination for arbitrary `IntQFFormula (m + 1)`):**
Over any real closed ordered field `R`, for every `ψ : IntQFFormula (m + 1)` and `x : Fin m → R`,
`(elimExistsIntQF ψ).eval x ↔ ∃ t : R, ψ.eval (Fin.cons t x)`. -/
theorem t5_04_elimExistsIntQF
    {R : Type*} [Field R] [LinearOrder R] [IsStrictOrderedRing R] [IsRealClosed R]
    {m : ℕ} (ψ : IntQFFormula (m + 1)) (x : Fin m → R) :
    (elimExistsIntQF ψ).eval x ↔ ∃ t : R, ψ.eval (Fin.cons t x) := by
  let L := ψ.atoms
  let F : Fin L.length → MvPolynomial (Fin (m + 1)) ℤ := fun j => L[j]
  have hcov : ∀ P ∈ ψ.atoms, ∃ j : Fin L.length, F j = P := by
    intro P hP
    obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hP
    exact ⟨⟨i, hi⟩, rfl⟩
  simp only [elimExistsIntQF, IntQFFormula.eval_disjList, List.mem_map, List.mem_filter,
    Finset.mem_toList, Finset.mem_univ, true_and]
  constructor
  · rintro ⟨_, ⟨σ, hσ, rfl⟩, hblock⟩
    rw [t5_03_elimExistsSignBlock] at hblock
    rcases hblock with ⟨t, ht⟩
    refine ⟨t, (IntQFFormula.evalFromSignVec_iff F (Fin.cons t x) ψ hcov).mp ?_⟩
    have hfun : (fun j : Fin L.length => SignType.sign (MvPolynomial.aeval (Fin.cons t x) (F j))) = σ :=
      funext ht
    rw [hfun]
    exact hσ
  · rintro ⟨t, ht⟩
    let σ₀ : Fin L.length → SignType :=
      fun j => SignType.sign (MvPolynomial.aeval (Fin.cons t x) (F j))
    have hσ₀ : IntQFFormula.evalFromSignVec F σ₀ ψ = true :=
      (IntQFFormula.evalFromSignVec_iff F (Fin.cons t x) ψ hcov).mpr ht
    refine ⟨elimExistsSignBlock F σ₀, ⟨σ₀, hσ₀, rfl⟩, ?_⟩
    rw [t5_03_elimExistsSignBlock]
    exact ⟨t, fun _ => rfl⟩

/-! ## Stage 5 & 6: Full Ordered-Ring Parameter-Free QE and Pure Integer-Oracle Decidability -/

/-- Canonical equivalence `Fin m ⊕ Fin n ≃ Fin (m + n)`. -/
def sumFinEquiv (m n : ℕ) : Fin m ⊕ Fin n ≃ Fin (m + n) :=
  finSumFinEquiv

/-- Move the last index `Fin.last k` to `0` and shift `i.castSucc ↦ i.succ`. -/
def lastToZero (k : ℕ) : Fin (k + 1) → Fin (k + 1) :=
  Fin.lastCases 0 Fin.succ

/-- Rename variables in an `IntQFFormula` along a map `f : Fin a → Fin b`. -/
noncomputable def IntQFFormula.rename {a b : ℕ} (f : Fin a → Fin b) :
    IntQFFormula a → IntQFFormula b
  | .polyEqZero P => .polyEqZero (MvPolynomial.rename f P)
  | .polyPos P => .polyPos (MvPolynomial.rename f P)
  | .bot => .bot
  | .neg φ => .neg (φ.rename f)
  | .conj φ ψ => .conj (φ.rename f) (ψ.rename f)
  | .disj φ ψ => .disj (φ.rename f) (ψ.rename f)

private theorem IntQFFormula.eval_rename {R : Type*} [CommRing R] [LinearOrder R] {a b : ℕ}
    (f : Fin a → Fin b) (x : Fin b → R) (φ : IntQFFormula a) :
    (φ.rename f).eval x ↔ φ.eval (x ∘ f) := by
  induction φ with
  | polyEqZero P => simp [rename, eval, MvPolynomial.aeval_rename]
  | polyPos P => simp [rename, eval, MvPolynomial.aeval_rename]
  | bot => simp [rename, eval]
  | neg φ ih => simp [rename, eval, ih]
  | conj φ ψ ihφ ihψ => simp [rename, eval, ihφ, ihψ]
  | disj φ ψ ihφ ihψ => simp [rename, eval, ihφ, ihψ]

/-- Recursive quantifier elimination from an arbitrary ordered-ring `BoundedFormula (Fin m) n`
to `IntQFFormula (m + n)`. -/
noncomputable def elimBoundedToIntQF {m : ℕ} :
    ∀ {n : ℕ}, LOrdRing.BoundedFormula (Fin m) n → IntQFFormula (m + n)
  | _, .falsum => .bot
  | n, .equal t₁ t₂ =>
      let P₁ := MvPolynomial.rename (sumFinEquiv m n) (Term.toMvPolynomial t₁)
      let P₂ := MvPolynomial.rename (sumFinEquiv m n) (Term.toMvPolynomial t₂)
      .polyEqZero (P₁ - P₂)
  | n, .rel r ts =>
      match r with
      | .inl r => nomatch r
      | .inr .le =>
          let P₀ := MvPolynomial.rename (sumFinEquiv m n) (Term.toMvPolynomial (ts 0))
          let P₁ := MvPolynomial.rename (sumFinEquiv m n) (Term.toMvPolynomial (ts 1))
          .neg (.polyPos (P₀ - P₁))
  | _, .imp φ ψ => .disj (.neg (elimBoundedToIntQF φ)) (elimBoundedToIntQF ψ)
  | n, .all φ =>
      let body : IntQFFormula (m + n + 1) :=
        (elimBoundedToIntQF φ).rename (lastToZero (m + n))
      .neg (elimExistsIntQF (.neg body))

private theorem cons_comp_lastToZero {R : Type*} {m n : ℕ} (v : Fin m → R) (xs : Fin n → R) (a : R) :
    Fin.cons a (Sum.elim v xs ∘ (sumFinEquiv m n).symm) ∘ lastToZero (m + n) =
      Sum.elim v (Fin.snoc xs a) ∘ (sumFinEquiv m (n + 1)).symm := by
  ext i
  refine i.lastCases ?_ ?_
  · simp only [Function.comp_apply, lastToZero, Fin.lastCases_last, Fin.cons_zero]
    have hlast : (sumFinEquiv m (n + 1)).symm (Fin.last (m + n)) = Sum.inr (Fin.last n) := by
      apply (sumFinEquiv m (n + 1)).injective
      simp [sumFinEquiv]
    rw [hlast, Sum.elim_inr, Fin.snoc_last]
  · intro j
    simp only [Function.comp_apply, lastToZero, Fin.lastCases_castSucc, Fin.cons_succ]
    cases h : (sumFinEquiv m n).symm j with
    | inl p =>
      have hj : j = finSumFinEquiv (Sum.inl p) := by
        simpa [sumFinEquiv] using (Equiv.symm_apply_eq (sumFinEquiv m n)).mp h
      have hcast : (sumFinEquiv m (n + 1)).symm j.castSucc = Sum.inl p := by
        apply (sumFinEquiv m (n + 1)).injective
        simp only [sumFinEquiv, Equiv.apply_symm_apply, hj, finSumFinEquiv_apply_left]
        exact Fin.ext rfl
      rw [hcast, Sum.elim_inl, Sum.elim_inl]
    | inr q =>
      have hj : j = finSumFinEquiv (Sum.inr q) := by
        simpa [sumFinEquiv] using (Equiv.symm_apply_eq (sumFinEquiv m n)).mp h
      have hcast : (sumFinEquiv m (n + 1)).symm j.castSucc = Sum.inr q.castSucc := by
        apply (sumFinEquiv m (n + 1)).injective
        simp [sumFinEquiv, hj]
      rw [hcast, Sum.elim_inr, Sum.elim_inr, Fin.snoc_castSucc]

private theorem elimBoundedToIntQF_eval {m : ℕ} :
    ∀ {n : ℕ} (φ : LOrdRing.BoundedFormula (Fin m) n) (v : Fin m → ℝ) (xs : Fin n → ℝ),
      (elimBoundedToIntQF φ).eval (Sum.elim v xs ∘ (sumFinEquiv m n).symm) ↔ φ.Realize v xs
  | _, .falsum, _, _ => by simp [elimBoundedToIntQF, IntQFFormula.eval, BoundedFormula.Realize]
  | n, .equal t₁ t₂, v, xs => by
    have hcomp : (Sum.elim v xs ∘ (sumFinEquiv m n).symm) ∘ (sumFinEquiv m n) = Sum.elim v xs := by
      ext i; simp
    simp only [elimBoundedToIntQF, IntQFFormula.eval, map_sub, MvPolynomial.aeval_rename,
      hcomp, sub_eq_zero, BoundedFormula.Realize]
    rw [← Term.realize_eq_aeval_toMvPolynomial, ← Term.realize_eq_aeval_toMvPolynomial]
  | n, .rel r ts, v, xs => by
    rcases r with r | r
    · exact nomatch r
    · cases r
      have hcomp : (Sum.elim v xs ∘ (sumFinEquiv m n).symm) ∘ (sumFinEquiv m n) = Sum.elim v xs := by
        ext i; simp
      simp only [elimBoundedToIntQF, IntQFFormula.eval, map_sub, MvPolynomial.aeval_rename,
        hcomp, sub_pos, not_lt, BoundedFormula.Realize]
      have hrel : Structure.RelMap (L := LOrdRing) (M := ℝ) leSymb
          (fun i => (ts i).realize (Sum.elim v xs)) ↔
          (ts 0).realize (Sum.elim v xs) ≤ (ts 1).realize (Sum.elim v xs) :=
        relMap_leSymb (L := LOrdRing) _
      rw [show (Structure.RelMap (L := LOrdRing) (M := ℝ) (Sum.inr orderRel.le)
            fun i => (ts i).realize (Sum.elim v xs)) =
          Structure.RelMap (L := LOrdRing) (M := ℝ) leSymb
            (fun i => (ts i).realize (Sum.elim v xs)) from rfl, hrel,
        ← Term.realize_eq_aeval_toMvPolynomial, ← Term.realize_eq_aeval_toMvPolynomial]
  | _, .imp φ ψ, v, xs => by
    simp only [elimBoundedToIntQF, IntQFFormula.eval, BoundedFormula.Realize,
      elimBoundedToIntQF_eval φ v xs, elimBoundedToIntQF_eval ψ v xs, imp_iff_not_or]
  | n, .all φ, v, xs => by
    simp only [elimBoundedToIntQF, IntQFFormula.eval, t5_04_elimExistsIntQF,
      IntQFFormula.eval_rename, BoundedFormula.Realize]
    simp_rw [cons_comp_lastToZero, elimBoundedToIntQF_eval φ v]
    push Not
    rfl

/-- Parameter-free quantifier elimination from `LOrdRing.Formula (Fin m)` to `IntQFFormula m`. -/
noncomputable def elimOrderedRingToIntQF {m : ℕ} (φ : LOrdRing.Formula (Fin m)) :
    IntQFFormula m :=
  elimBoundedToIntQF φ

/-- Lift an integer polynomial `P : MvPolynomial (Fin m) ℤ` back to a parameter-free ordered-ring
term `LOrdRing.Term (Fin m)` via `Term.toMvPolynomial_surjective`. -/
noncomputable def intPolyToTerm {m : ℕ} (P : MvPolynomial (Fin m) ℤ) : LOrdRing.Term (Fin m) :=
  Classical.choose (Term.toMvPolynomial_surjective P)

private theorem intPolyToTerm_realize {m : ℕ} (P : MvPolynomial (Fin m) ℤ) (p : Fin m → ℝ) :
    (intPolyToTerm P).realize p = MvPolynomial.aeval p P := by
  unfold intPolyToTerm
  rw [Term.realize_eq_aeval_toMvPolynomial, Classical.choose_spec (Term.toMvPolynomial_surjective P)]

/-- Translate an `IntQFFormula m` back to a quantifier-free `LOrdRing.Formula (Fin m)` with zero
real parameters. -/
noncomputable def intQFToOrderedRing {m : ℕ} : IntQFFormula m → LOrdRing.Formula (Fin m)
  | .polyEqZero P => (intPolyToTerm P).equal (intPolyToTerm 0)
  | .polyPos P => (((intPolyToTerm P).relabel Sum.inl).le ((intPolyToTerm 0).relabel Sum.inl)).not
  | .bot => ⊥
  | .neg φ => (intQFToOrderedRing φ).not
  | .conj φ ψ => intQFToOrderedRing φ ⊓ intQFToOrderedRing ψ
  | .disj φ ψ => intQFToOrderedRing φ ⊔ intQFToOrderedRing ψ

private theorem intQFToOrderedRing_isQF {m : ℕ} (ψ : IntQFFormula m) :
    (intQFToOrderedRing ψ).IsQF := by
  induction ψ with
  | polyEqZero P => exact (BoundedFormula.IsAtomic.equal _ _).isQF
  | polyPos P => exact (BoundedFormula.IsAtomic.rel _ _).isQF.not
  | bot => exact BoundedFormula.isQF_bot
  | neg φ ih => exact ih.not
  | conj φ ψ ihφ ihψ => exact ihφ.inf ihψ
  | disj φ ψ ihφ ihψ => exact ihφ.sup ihψ

private theorem intQFToOrderedRing_realize {m : ℕ} (ψ : IntQFFormula m) (p : Fin m → ℝ) :
    (intQFToOrderedRing ψ).Realize p ↔ ψ.eval p := by
  induction ψ with
  | polyEqZero P =>
    simp [intQFToOrderedRing, IntQFFormula.eval, intPolyToTerm_realize]
  | polyPos P =>
    simp only [intQFToOrderedRing, IntQFFormula.eval, Formula.Realize,
      BoundedFormula.realize_not, Term.le, Relations.boundedFormula₂, BoundedFormula.realize_rel]
    rw [relMap_leSymb (L := LOrdRing) _]
    simp [Term.realize_relabel, intPolyToTerm_realize, not_le]
  | bot => simp [intQFToOrderedRing, IntQFFormula.eval]
  | neg φ ih => simp [intQFToOrderedRing, IntQFFormula.eval, ih]
  | conj φ ψ ihφ ihψ => simp [intQFToOrderedRing, IntQFFormula.eval, ihφ, ihψ]
  | disj φ ψ ihφ ihψ => simp [intQFToOrderedRing, IntQFFormula.eval, ihφ, ihψ]

/-- Parameter-free quantifier elimination `LOrdRing.Formula (Fin m) → LOrdRing.Formula (Fin m)`. -/
noncomputable def elimOrderedRingToQF {m : ℕ} (φ : LOrdRing.Formula (Fin m)) :
    LOrdRing.Formula (Fin m) :=
  intQFToOrderedRing (elimOrderedRingToIntQF φ)

/-- **T5.5 (Uniform, parameter-free integer-coefficient quantifier elimination over `ℝ`):**
Every first-order formula `φ : LOrdRing.Formula (Fin m)` reduces uniformly across all real
valuations `p : Fin m → ℝ` to:
1. the integer-polynomial quantifier-free formula `elimOrderedRingToIntQF φ : IntQFFormula m`,
2. the parameter-free quantifier-free ordered-ring formula
   `elimOrderedRingToQF φ : LOrdRing.Formula (Fin m)` (zero new real constants!). -/
theorem t5_05_integer_qe_uniform {m : ℕ} (φ : LOrdRing.Formula (Fin m)) :
    (elimOrderedRingToQF φ).IsQF ∧
    (∀ p : Fin m → ℝ, (elimOrderedRingToIntQF φ).eval p ↔ φ.Realize p) ∧
    (∀ p : Fin m → ℝ, (elimOrderedRingToQF φ).Realize p ↔ φ.Realize p) := by
  have hint : ∀ p : Fin m → ℝ, (elimOrderedRingToIntQF φ).eval p ↔ φ.Realize p := by
    intro p
    have h0 := elimBoundedToIntQF_eval φ p finZeroElim
    have hvec : (Sum.elim p finZeroElim ∘ (sumFinEquiv m 0).symm : Fin (m + 0) → ℝ) = p := by
      ext i
      have hsymm : (sumFinEquiv m 0).symm i = Sum.inl i := by
        apply (sumFinEquiv m 0).injective
        simp only [sumFinEquiv, Equiv.apply_symm_apply, finSumFinEquiv_apply_left]
        exact Fin.ext rfl
      simp [hsymm]
    rw [hvec] at h0
    exact h0.trans (iff_of_eq (congrArg _ (Subsingleton.elim _ _)))
  refine ⟨intQFToOrderedRing_isQF _, hint, fun p => (intQFToOrderedRing_realize _ p).trans (hint p)⟩

/-- Certified positivity test on `MvPolynomial (Fin m) ℤ` derived from an exact integer
zero-test oracle and a dyadic rational approximation oracle via classical decidability of
existence and `Nat.find`. -/
noncomputable def certifiedIntPolyPos {m : ℕ}
    (isZero : MvPolynomial (Fin m) ℤ → Bool)
    (approx : MvPolynomial (Fin m) ℤ → ℕ → ℚ)
    (P : MvPolynomial (Fin m) ℤ) : Bool :=
  if isZero P then false
  else
    letI := Classical.propDecidable
    if h : ∃ N : ℕ, (2 : ℚ) ^ (-(N : ℤ)) < |approx P N| then
      decide (0 < approx P (Nat.find h))
    else false

/-- Pure integer-oracle first-order decision procedure for `LOrdRing.Formula (Fin m)` at `p`. -/
noncomputable def decideFirstOrderInt {m : ℕ}
    (isZero : MvPolynomial (Fin m) ℤ → Bool)
    (approx : MvPolynomial (Fin m) ℤ → ℕ → ℚ)
    (φ : LOrdRing.Formula (Fin m)) : Bool :=
  (elimOrderedRingToIntQF φ).evalBool isZero (certifiedIntPolyPos isZero approx)

private theorem certifiedIntPolyPos_iff {m : ℕ} (p : Fin m → ℝ)
    (isZero : MvPolynomial (Fin m) ℤ → Bool)
    (approx : MvPolynomial (Fin m) ℤ → ℕ → ℚ)
    (hZero : ∀ P : MvPolynomial (Fin m) ℤ, isZero P = true ↔ MvPolynomial.aeval p P = 0)
    (hApprox : ∀ (P : MvPolynomial (Fin m) ℤ) (N : ℕ),
      |(approx P N : ℝ) - MvPolynomial.aeval p P| ≤ (2 : ℝ) ^ (-(N : ℤ)))
    (P : MvPolynomial (Fin m) ℤ) (hne : MvPolynomial.aeval p P ≠ 0) :
    certifiedIntPolyPos isZero approx P = true ↔ 0 < MvPolynomial.aeval p P := by
  have hz_false : isZero P = false := by
    cases h : isZero P
    · rfl
    · exact absurd ((hZero P).mp h) hne
  have hex : ∃ N : ℕ, (2 : ℚ) ^ (-(N : ℤ)) < |approx P N| := by
    have hpos : 0 < |MvPolynomial.aeval p P| / 2 := half_pos (abs_pos.mpr hne)
    obtain ⟨N, hN⟩ := exists_pow_lt_of_lt_one hpos (by norm_num : (1 / 2 : ℝ) < 1)
    have h2N : (2 : ℝ) ^ (-(N : ℤ)) < |MvPolynomial.aeval p P| / 2 := by
      have : (2 : ℝ) ^ (-(N : ℤ)) = (1 / 2 : ℝ) ^ N := by
        rw [zpow_neg, zpow_natCast, one_div, inv_pow]
      rwa [this]
    refine ⟨N, ?_⟩
    have hreal : ((2 : ℚ) ^ (-(N : ℤ)) : ℝ) < |(approx P N : ℝ)| := by
      have happ := hApprox P N
      have htri : |MvPolynomial.aeval p P| - |(approx P N : ℝ)| ≤
          |(approx P N : ℝ) - MvPolynomial.aeval p P| := by
        have := abs_sub_abs_le_abs_sub (MvPolynomial.aeval p P) (approx P N : ℝ)
        rw [abs_sub_comm] at this
        exact this
      have hcast : ((2 : ℚ) ^ (-(N : ℤ)) : ℝ) = (2 : ℝ) ^ (-(N : ℤ)) := by norm_num
      rw [hcast]
      linarith
    exact_mod_cast hreal
  unfold certifiedIntPolyPos
  simp only [hz_false, Bool.false_eq_true, ↓reduceIte, hex, ↓reduceDIte, decide_eq_true_eq]
  set N₀ := @Nat.find (fun N : ℕ => (2 : ℚ) ^ (-(N : ℤ)) < |approx P N|)
    (fun _ => Classical.propDecidable _) hex
  have hgapQ : (2 : ℚ) ^ (-(N₀ : ℤ)) < |approx P N₀| :=
    @Nat.find_spec (fun N : ℕ => (2 : ℚ) ^ (-(N : ℤ)) < |approx P N|)
      (fun _ => Classical.propDecidable _) hex
  have hgapR : (2 : ℝ) ^ (-(N₀ : ℤ)) < |(approx P N₀ : ℝ)| := by
    have hcast : ((2 : ℚ) ^ (-(N₀ : ℤ)) : ℝ) = (2 : ℝ) ^ (-(N₀ : ℤ)) := by norm_num
    rw [← hcast]
    exact_mod_cast hgapQ
  have happ := hApprox P N₀
  have hlt : |(approx P N₀ : ℝ) - MvPolynomial.aeval p P| < |(approx P N₀ : ℝ)| :=
    lt_of_le_of_lt happ hgapR
  constructor
  · intro hposQ
    have hposR : (0 : ℝ) < (approx P N₀ : ℝ) := by exact_mod_cast hposQ
    rw [abs_of_pos hposR] at hlt
    have := (abs_lt.mp hlt).2
    linarith
  · intro hposV
    have hposR : (0 : ℝ) < (approx P N₀ : ℝ) := by
      by_contra hle
      push Not at hle
      rw [abs_of_nonpos hle] at hlt
      have := (abs_lt.mp hlt).1
      linarith
    exact_mod_cast hposR

private theorem evalBool_iff {m : ℕ} (p : Fin m → ℝ)
    (isZero isPos : MvPolynomial (Fin m) ℤ → Bool)
    (hZero : ∀ P, isZero P = true ↔ MvPolynomial.aeval p P = 0)
    (hPos : ∀ P, MvPolynomial.aeval p P ≠ 0 → (isPos P = true ↔ 0 < MvPolynomial.aeval p P))
    (ψ : IntQFFormula m) :
    ψ.evalBool isZero isPos = true ↔ ψ.eval p := by
  induction ψ with
  | polyEqZero P => exact hZero P
  | polyPos P =>
    simp only [IntQFFormula.evalBool, IntQFFormula.eval]
    cases hz : isZero P
    · simp only [Bool.false_eq_true, ↓reduceIte]
      have hne : MvPolynomial.aeval p P ≠ 0 := fun h0 => by
        have := (hZero P).mpr h0
        simp [hz] at this
      exact hPos P hne
    · simp only [↓reduceIte, Bool.false_eq_true, false_iff, not_lt]
      rw [(hZero P).mp hz]
  | bot => simp [IntQFFormula.evalBool, IntQFFormula.eval]
  | neg φ ih =>
    simp only [IntQFFormula.evalBool, IntQFFormula.eval, Bool.not_eq_true', ← ih]
    cases φ.evalBool isZero isPos <;> simp
  | conj φ ψ ihφ ihψ => simp [IntQFFormula.evalBool, IntQFFormula.eval, ihφ, ihψ]
  | disj φ ψ ihφ ihψ => simp [IntQFFormula.evalBool, IntQFFormula.eval, ihφ, ihψ]

/-- **T5.6 (First-order decidability from purely integer-polynomial zero and approximation oracles):**
Given `p : Fin m → ℝ`, an exact `ℤ[X_1, ..., X_m]` zero-test oracle `isZero`, and a dyadic
rational approximation oracle `approx` on `ℤ[X_1, ..., X_m]` (zero real-coefficient oracle!),
`decideFirstOrderInt isZero approx` decides `φ.Realize p` for every `φ : LOrdRing.Formula (Fin m)`. -/
theorem t5_06_firstOrder_decidable_from_int_oracles {m : ℕ} (p : Fin m → ℝ)
    (isZero : MvPolynomial (Fin m) ℤ → Bool)
    (approx : MvPolynomial (Fin m) ℤ → ℕ → ℚ)
    (hZero : ∀ P : MvPolynomial (Fin m) ℤ, isZero P = true ↔ MvPolynomial.aeval p P = 0)
    (hApprox : ∀ (P : MvPolynomial (Fin m) ℤ) (N : ℕ),
      |(approx P N : ℝ) - MvPolynomial.aeval p P| ≤ (2 : ℝ) ^ (-(N : ℤ))) :
    ∀ φ : LOrdRing.Formula (Fin m),
      decideFirstOrderInt isZero approx φ = true ↔ φ.Realize p := by
  intro φ
  rw [decideFirstOrderInt,
    evalBool_iff p isZero (certifiedIntPolyPos isZero approx) hZero
      (certifiedIntPolyPos_iff p isZero approx hZero hApprox),
    (t5_05_integer_qe_uniform φ).2.1 p]

/-! ## Stage 7: Concrete Non-Vacuity Witnesses (Empty Family, Zero, Degree Drop, Quadratic) -/

private theorem eval_quad (a b c t : ℝ) :
    MvPolynomial.aeval (Fin.cons t (![a, b, c] : Fin 3 → ℝ))
      (MvPolynomial.X 1 * MvPolynomial.X 0 ^ 2 +
        MvPolynomial.X 2 * MvPolynomial.X 0 + MvPolynomial.X 3 : MvPolynomial (Fin 4) ℤ) = a * t ^ 2 + b * t + c := by
  have h0 : Fin.cons (α := fun _ : Fin 4 => ℝ) t (![a, b, c] : Fin 3 → ℝ) 0 = t := rfl
  have h1 : Fin.cons (α := fun _ : Fin 4 => ℝ) t (![a, b, c] : Fin 3 → ℝ) 1 = a := rfl
  have h2 : Fin.cons (α := fun _ : Fin 4 => ℝ) t (![a, b, c] : Fin 3 → ℝ) 2 = b := rfl
  have h3 : Fin.cons (α := fun _ : Fin 4 => ℝ) t (![a, b, c] : Fin 3 → ℝ) 3 = c := rfl
  simp only [map_add, map_mul, map_pow, MvPolynomial.aeval_X, h0, h1, h2, h3]

/-- **T5.7 (Non-vacuity across empty-family, zero, degree-drop, and quadratic existential cases):**
Instantiates `elimExistsSignBlock` on the empty family (`k = 0`) and on the general quadratic
`a * t ^ 2 + b * t + c = 0` (`m = 3`) at a genuine degree-2 root (`a=1, b=0, c=-2`), a no-root
instance (`a=1, b=0, c=1`), a degree-drop linear instance (`a=0, b=2, c=-6`), and the all-zero
instance (`a=0, b=0, c=0`). -/
theorem t5_07_nonvacuity :
    ((elimExistsSignBlock (m := 1) (k := 0) Fin.elim0 Fin.elim0).eval (![0] : Fin 1 → ℝ)) ∧
    (let quad : Fin 1 → MvPolynomial (Fin 4) ℤ :=
        fun _ => MvPolynomial.X 1 * MvPolynomial.X 0 ^ 2 +
          MvPolynomial.X 2 * MvPolynomial.X 0 + MvPolynomial.X 3
      let σ : Fin 1 → SignType := fun _ => .zero
      let ψ := elimExistsSignBlock quad σ
      ψ.eval (![1, 0, -2] : Fin 3 → ℝ) ∧
      ¬ ψ.eval (![1, 0, 1] : Fin 3 → ℝ) ∧
      ψ.eval (![0, 2, -6] : Fin 3 → ℝ) ∧
      ψ.eval (![0, 0, 0] : Fin 3 → ℝ)) := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · rw [t5_03_elimExistsSignBlock]
    exact ⟨0, fun j => Fin.elim0 j⟩
  · rw [t5_03_elimExistsSignBlock]
    refine ⟨Real.sqrt 2, fun _ => ?_⟩
    rw [eval_quad]
    change SignType.sign _ = 0
    rw [sign_eq_zero_iff]
    rw [Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]
    norm_num
  · rw [t5_03_elimExistsSignBlock]
    rintro ⟨t, ht⟩
    have h0 : SignType.sign _ = 0 := ht 0
    rw [eval_quad, sign_eq_zero_iff] at h0
    nlinarith [sq_nonneg t]
  · rw [t5_03_elimExistsSignBlock]
    refine ⟨3, fun _ => ?_⟩
    rw [eval_quad]
    change SignType.sign _ = 0
    rw [sign_eq_zero_iff]
    norm_num
  · rw [t5_03_elimExistsSignBlock]
    refine ⟨0, fun _ => ?_⟩
    rw [eval_quad]
    change SignType.sign _ = 0
    rw [sign_eq_zero_iff]
    norm_num

end KZDecDeep.IntegerQE
