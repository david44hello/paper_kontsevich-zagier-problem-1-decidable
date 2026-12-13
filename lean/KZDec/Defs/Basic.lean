-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
public import Mathlib.MeasureTheory.Constructions.Pi
public import Mathlib.MeasureTheory.Measure.Prod
public import Mathlib.Algebra.MvPolynomial.Basic
public import Mathlib.Algebra.MvPolynomial.Rename
public import Mathlib.Algebra.MvPolynomial.Eval
public import Mathlib.RingTheory.MvPolynomial.Homogeneous
public import Mathlib.LinearAlgebra.Alternating.Basic
public import Mathlib.LinearAlgebra.BilinearForm.Basic
public import Mathlib.LinearAlgebra.Matrix.GeneralLinearGroup.Defs
public import Mathlib.Data.ZMod.Basic
public import Mathlib.RingTheory.Algebraic.Basic
public import Mathlib.RingTheory.AlgebraicIndependent.Basic
public import Mathlib.FieldTheory.IntermediateField.Adjoin.Basic
public import Mathlib.FieldTheory.IsAlgClosed.Basic
public import Mathlib.Data.Nat.Choose.Sum

/-!
# Core Definitions for Decidability of Kontsevich–Zagier Periods

Shared mathematical definitions and transparent interface structures for
*Kontsevich and Zagier's (2001) Problem 1 Is Solved: All Algebraic Relations Among
Periods Are Decidable*.

Standalone measure-theoretic, algebraic, linear-algebraic, group-theoretic, combinatorial,
logical, and real-analytic theorems are stated directly over Mathlib types
(`MeasureTheory.volume`, `MvPolynomial`, `AlternatingMap`, `LinearMap.BilinForm`,
`Matrix.GeneralLinearGroup`, `Ideal`, `AlgebraicIndependent`, `IntermediateField`,
`IsAlgClosed`).

Where full scheme-theoretic, semialgebraic-topological, nonstandard proof-search, or
Turing-machine encodings remain outside the formalization scope, the exact geometric,
analytic, and algorithmic interfaces are packaged as explicit structures whose hypotheses
separate paper-specific unformalized steps from cited prior results (`[OAI-ZP]`,
`[Hir64]`, `[Del74]`, `[HMS17]`, `[HL85]`, `[Hub22]`, `[Cos26]`, `[Tar51]`, `[Col75]`,
`[BPR06]`, `[Buc65]`, `[Nor49]`, `[KW88]`); see `CLAIM_MAP.tsv` for the exact attribution
of every declaration. Non-vacuity of every interface structure is witnessed in `c22`.

Zero custom postulates appear anywhere in this repository; all proofs check strictly
against Lean's three standard axioms (`propext`, `Classical.choice`, `Quot.sound`).
-/

@[expose] public section

open scoped BigOperators
open MeasureTheory

namespace KZDec

/-! ### Section 1–2: Periods, Hypographs, Orthant Monomials, Polar Removal, and Suspension -/

/-- The Tate period constant `θ = 2πi`. -/
noncomputable def periodTheta : ℂ := 2 * Real.pi * Complex.I

/-- Strict positive hypograph `G⁺ = {(x, y) ∈ G × ℝ : 0 < y < f(x)}` (§2.1, Proposition 8.1). -/
def posHypograph {n : ℕ} (G : Set (Fin n → ℝ)) (f : (Fin n → ℝ) → ℝ) :
    Set ((Fin n → ℝ) × ℝ) :=
  {p | p.1 ∈ G ∧ 0 < p.2 ∧ p.2 < f p.1}

/-- Strict negative hypograph `G⁻ = {(x, y) ∈ G × ℝ : f(x) < y < 0}` (§2.1, Proposition 8.1). -/
def negHypograph {n : ℕ} (G : Set (Fin n → ℝ)) (f : (Fin n → ℝ) → ℝ) :
    Set ((Fin n → ℝ) × ℝ) :=
  {p | p.1 ∈ G ∧ f p.1 < p.2 ∧ p.2 < 0}

/-- Positive open orthant box `∏_{j=1}^r (0, ε_j) ⊂ ℝ^r` used in the SNC convergence
criterion (2.1). -/
def orthantBox {r : ℕ} (ε : Fin r → ℝ) : Set (Fin r → ℝ) :=
  Set.pi Set.univ (fun j : Fin r => Set.Ioo (0 : ℝ) (ε j))

/-- Local monomial density `∏_{j=1}^r |x_j|^{a_j}` in real analytic SNC coordinates (2.1). -/
noncomputable def orthantMonomial {r : ℕ} (a : Fin r → ℤ) (x : Fin r → ℝ) : ℝ :=
  ∏ j : Fin r, |x j| ^ (a j)

/-- Sum of squares of projective coordinates `∑_{ν=0}^N Z_ν^2` (§2.1). -/
noncomputable def sosNormSq (N : ℕ) : MvPolynomial (Fin (N + 1)) ℝ :=
  ∑ ν : Fin (N + 1), (MvPolynomial.X ν) ^ 2

/-- Exact real sum-of-squares polar removal polynomial
`F(Z) = ∑_a g_a(Z)^2 (∑_{ν=0}^N Z_ν^2)^{M - d_a}` (§2.1). -/
noncomputable def sosPolarRemovalPoly {N k : ℕ}
    (g : Fin k → MvPolynomial (Fin (N + 1)) ℝ) (d : Fin k → ℕ) (M : ℕ) :
    MvPolynomial (Fin (N + 1)) ℝ :=
  ∑ a : Fin k, (g a) ^ 2 * (sosNormSq N) ^ (M - d a)

/-- Row `j` of the Jacobian of the circle-collapse suspension equations
`F_j(x, u, v) = u_j v_j - s_j(x) = 0` (`1 ≤ j ≤ c`) in coordinates
`(x_1, ..., x_n, u_1, ..., u_c, v_1, ..., v_c)` (§2.2, equation (2.2)). -/
def circleCollapseJacRow {K : Type*} [CommRing K] {n c : ℕ}
    (ds : Fin c → (Fin n → K)) (u v : Fin c → K) (j : Fin c) :
    Fin n ⊕ Fin c ⊕ Fin c → K
  | Sum.inl i => -(ds j i)
  | Sum.inr (Sum.inl l) => if l = j then v j else 0
  | Sum.inr (Sum.inr l) => if l = j then u j else 0

/-! ### Section 3: Ordered Affine Čech Stage Splitting, Idempotents, and Subquotient Calculus -/

/-- Commuting idempotent suspension projector `e = ∏_{j=1}^c (1 - τ_j)` in a ring (§3, (3.1)). -/
def suspensionProjector {R : Type*} [Ring R] {c : ℕ} (τ : Fin c → R) : R :=
  ((List.finRange c).map (fun j => 1 - τ j)).prod

/-- Filtered finite column diagram bookkeeping for the ordered affine Čech construction (§3). -/
structure OrderedCechStageData where
  maxCol : ℕ
  stage : ℤ
  col : ℤ
  filtIndex : ℤ → ℤ → ℤ := fun b j => b - j
  h_filt_def : ∀ b j, filtIndex b j = b - j

/-- A `K`-vector space `V` is a subquotient of `W` if there exists a submodule `W₀ ≤ W`
and a surjective `K`-linear map `W₀ →ₗ[K] V` (equivalently `V ≃ₗ[K] W₀ / W₁` for `W₁ ≤ W₀ ≤ W`). -/
def IsSubquotient (K : Type*) [Field K]
    (V W : Type*) [AddCommGroup V] [Module K V] [AddCommGroup W] [Module K W] : Prop :=
  ∃ (W₀ : Submodule K W) (π : W₀ →ₗ[K] V), Function.Surjective π

/-! ### Section 4: Bilinear Polarized Orthogonal Complement and Mod-4 Arithmetic Level -/

/-- Orthogonal complement `W^⊥ = {v ∈ V : ∀ w ∈ W, B(w, v) = 0}` with respect to a
bilinear form `B` (§4.2, Lemma 4.2(4)). -/
def bilinOrth {K V : Type*} [Field K] [AddCommGroup V] [Module K V]
    (B : LinearMap.BilinForm K V) (W : Submodule K V) : Submodule K V where
  carrier := {v | ∀ w ∈ W, B w v = 0}
  zero_mem' w _ := map_zero (B w)
  add_mem' {x y} hx hy w hw := by
    rw [map_add, hx w hw, hy w hw, add_zero]
  smul_mem' c {x} hx w hw := by
    rw [map_smul, hx w hw, smul_zero]

/-- Concrete finite-generator rank and Hodge-index data for the joint PG triple
`V = ℚ(1) ⊕ ⨁_{α : Fin k} H^{r_α}(R_α/S, ℚ)` of Section 4 (`Proposition 4.3`). -/
structure JointPGGeneratorSpec (k : ℕ) where
  relDim : Fin k → ℕ
  bettiRank : Fin k → ℕ
  mod4Image : Subgroup (Matrix.GeneralLinearGroup (Fin (1 + ∑ α : Fin k, bettiRank α)) (ZMod 4))

/-! ### Section 5: Moderateness Bounds, Comparison Torsors, König Trees, Elimination & Format Uniformity -/

/-- Quantitative chart inputs for Lemma 5.1 (automatic moderateness at `g = 0`):
product-formula lower bounds on boundary coordinates `z_j(x)`, uniform regular bounds on
`C_reg`, and nilpotent monodromy logarithm truncation degree `s (N_tot - 1)`. -/
structure LogChartModeratenessData (s : ℕ) where
  totalRank : ℕ
  h_rank_pos : 1 ≤ totalRank
  z : Fin s → ℂ
  d : Fin s → ℝ
  h : Fin s → ℝ
  arg : Fin s → ℝ
  R0 : ℝ
  A0 : ℝ
  M0 : ℝ
  h_d_nonneg : ∀ j, 0 ≤ d j
  h_h_nonneg : ∀ j, 0 ≤ h j
  h_R0 : 1 ≤ R0
  h_A0 : 0 ≤ A0
  h_M0 : 1 ≤ M0
  h_prod_lower : ∀ j, Real.exp (-(d j * h j)) ≤ ‖z j‖
  h_upper : ∀ j, ‖z j‖ ≤ R0
  h_arg : ∀ j, |arg j| ≤ A0

/-- Quantitative dimension & orbit-projection data for Theorem 5.2(3)–(4) and Theorem 1.5,
separating the upper bound (Zariski closure contained in the comparison torsor) from the
lower bound (scale-enlarged tangent-rank / local-dimension inequality `dim T_p Z = dim_p Z ≤ dim Z`). -/
structure TorsorDimensionData where
  dimMT : ℕ
  dimLie : ℕ
  dimTorsor : ℕ
  dimZariski : ℕ
  dimSmoothLocal : ℕ
  dimTpZ : ℕ
  dimTpYNew : ℕ
  h_torsor_eq_mt : dimTorsor = dimMT
  h_lie_eq_mt : dimLie = dimMT
  h_upper_containment : dimZariski ≤ dimTorsor
  h_smooth_subset : dimSmoothLocal ≤ dimZariski
  h_smooth_tangent : dimTpZ = dimSmoothLocal
  h_gap_tangent_lower : dimLie ≤ dimTpYNew
  h_residue_in_Z : dimTpYNew ≤ dimTpZ

/-- Prefix-closed subset of finite binary words (decision tree of Buchberger tests, §5.3). -/
def IsPrefixClosed (T : Set (List Bool)) : Prop :=
  ∀ w₁ w₂ : List Bool, w₁ ++ w₂ ∈ T → w₁ ∈ T

/-- Existence of an infinite path through a binary tree `T`. -/
def HasInfiniteBranch (T : Set (List Bool)) : Prop :=
  ∃ f : ℕ → Bool, ∀ n : ℕ, List.ofFn (fun i : Fin n => f i) ∈ T

/-- Elimination ideal `J_x = I(T_x) + ⟨T_j - ψ_j(σ)⟩ ⊂ K[σ, T]` of Proposition 5.3. -/
noncomputable def elimIdeal {K : Type*} [CommRing K] {N m : ℕ}
    (I_T : Ideal (MvPolynomial (Fin N) K)) (ψ : Fin m → MvPolynomial (Fin N) K) :
    Ideal (MvPolynomial (Fin N ⊕ Fin m) K) :=
  Ideal.map (MvPolynomial.rename Sum.inl) I_T ⊔
    Ideal.span (Set.range fun j : Fin m =>
      MvPolynomial.X (Sum.inr j) - MvPolynomial.rename Sum.inl (ψ j))

/-- Universal finite-stratum format-uniformity interface for Theorem 5.4 / Theorem 1.3:
every convergent tuple `x : Input` falls into one of `numStrata` strata carrying per-stratum
exponents `stratumExp i ≥ 1` bounding reduced Gröbner basis degree, common field degree,
coefficient logarithmic height, and polynomial transcendence separation across all `x` and
all test polynomials `P : Poly`. -/
structure FormatUniformData where
  numStrata : ℕ
  h_nonempty : 0 < numStrata
  Input : Type
  Poly : Type
  stratum : Input → Fin numStrata
  stratumExp : Fin numStrata → ℕ
  h_stratum_pos : ∀ i, 1 ≤ stratumExp i
  B0 : Input → ℕ
  h_B0 : ∀ x, 2 ≤ B0 x
  basisDeg : Input → ℕ
  basisFieldDeg : Input → ℕ
  basisHeight : Input → ℝ
  Bjoint : Input → Poly → ℕ
  h_Bjoint : ∀ x P, 2 ≤ Bjoint x P
  evalVal : Input → Poly → ℂ
  h_stratum_deg : ∀ x : Input, basisDeg x ≤ stratumExp (stratum x)
  h_stratum_field : ∀ x : Input, basisFieldDeg x ≤ (B0 x) ^ (stratumExp (stratum x))
  h_stratum_height : ∀ x : Input, basisHeight x ≤ ((B0 x : ℝ)) ^ (stratumExp (stratum x))
  h_stratum_sep :
    ∀ (x : Input) (P : Poly), evalVal x P ≠ 0 →
      Real.exp (-((Bjoint x P : ℝ) ^ (stratumExp (stratum x)))) ≤ ‖evalVal x P‖

/-! ### Section 7–8: Complex Expansion, Northcott, Gröbner Ideal Recovery, and Decidability -/

/-- Ring homomorphism `T_j ↦ U_j + i V_j` expanding a complex polynomial in `m` variables into
a polynomial in `2m` real/imaginary variables (§8.1, Theorem 1.3 complex case). -/
noncomputable def complexToRealMap (m : ℕ) :
    MvPolynomial (Fin m) ℂ →ₐ[ℂ] MvPolynomial (Fin m ⊕ Fin m) ℂ :=
  MvPolynomial.aeval (fun j : Fin m =>
    MvPolynomial.X (Sum.inl j) + MvPolynomial.C Complex.I * MvPolynomial.X (Sum.inr j))

/-- Interface for Theorem 7.3 / Theorem 1.2 over an algebraic coefficient field `K` equipped
with `[Algebra K ℂ]` (e.g. `K = ℚ̄ ⊂ ℂ`), with a finite Northcott candidate set `superset`,
a generating reduced basis `trueBasis ⊆ superset` of `I_K(p) = ker(MvPolynomial.aeval p)`,
the transcendence separation bound at `B_sep`, and certified approximations of error `< τ/4`. -/
structure GroebnerAlgorithmData (K : Type*) [Field K] [Algebra K ℂ] (m : ℕ) where
  p : Fin m → ℂ
  B0 : ℕ
  C : ℕ
  h_B0 : 2 ≤ B0
  h_C : 1 ≤ C
  d0 : ℕ := B0 ^ C
  H0 : ℕ := B0 ^ C
  H1 : ℕ := 2 * (B0 ^ C) * (B0 ^ C) + 2 * (B0 ^ C)
  Bsep : ℕ := max (max C (B0 * (B0 ^ C))) (max (2 * (B0 ^ C) * (B0 ^ C) + 2 * (B0 ^ C)) 2)
  h_d0 : d0 = B0 ^ C
  h_H0 : H0 = B0 ^ C
  h_H1 : H1 = 2 * d0 * H0 + 2 * d0
  h_Bsep : Bsep = max (max C (B0 * d0)) (max H1 2)
  superset : Finset (MvPolynomial (Fin m) K)
  trueBasis : Finset (MvPolynomial (Fin m) K)
  approxEval : MvPolynomial (Fin m) K → ℂ
  h_basis_generates :
    Ideal.span (trueBasis : Set (MvPolynomial (Fin m) K)) = RingHom.ker (MvPolynomial.aeval p)
  h_basis_subset : trueBasis ⊆ superset
  h_transc_gap :
    ∀ P ∈ superset, MvPolynomial.aeval p P = 0 ∨
      Real.exp (-((Bsep : ℝ) ^ C)) ≤ ‖MvPolynomial.aeval p P‖
  h_approx_err :
    ∀ P ∈ superset,
      ‖approxEval P - MvPolynomial.aeval p P‖ < ((3 : ℝ) ^ (-(Bsep ^ C : ℤ))) / 4

/-- Quantifier-free first-order formula in the ordered-ring language with `m` real period
constants (§7.4, §8.3, Theorem 1.4(4)). -/
inductive QuantFreeFormula (m : ℕ) : Type
  | eq0 (P : MvPolynomial (Fin m) ℤ) : QuantFreeFormula m
  | gt0 (P : MvPolynomial (Fin m) ℤ) : QuantFreeFormula m
  | not (φ : QuantFreeFormula m) : QuantFreeFormula m
  | and (φ ψ : QuantFreeFormula m) : QuantFreeFormula m
  | or (φ ψ : QuantFreeFormula m) : QuantFreeFormula m

/-- Exact truth semantics of a quantifier-free formula evaluated at real periods `p : Fin m → ℝ`. -/
def evalFormula {m : ℕ} (p : Fin m → ℝ) : QuantFreeFormula m → Prop
  | .eq0 P => MvPolynomial.aeval p P = 0
  | .gt0 P => 0 < MvPolynomial.aeval p P
  | .not φ => ¬ evalFormula p φ
  | .and φ ψ => evalFormula p φ ∧ evalFormula p ψ
  | .or φ ψ => evalFormula p φ ∨ evalFormula p ψ

/-- Executable Boolean decision procedure for a quantifier-free formula using an exact zero
oracle `isZero` (normal form modulo `G_ℝ`) and an exact nonzero-positivity oracle `isPos`
(certified interval refinement). -/
def decideFormula {m : ℕ} (isZero isPos : MvPolynomial (Fin m) ℤ → Bool) :
    QuantFreeFormula m → Bool
  | .eq0 P => isZero P
  | .gt0 P => if isZero P then false else isPos P
  | .not φ => !(decideFormula isZero isPos φ)
  | .and φ ψ => decideFormula isZero isPos φ && decideFormula isZero isPos ψ
  | .or φ ψ => decideFormula isZero isPos φ || decideFormula isZero isPos ψ

/-- Interface packaging Tarski–Collins quantifier elimination (`[Tar51, Col75, BPR06]`),
normal-form zero testing modulo `G_ℝ`, and certified numerical interval refinement for
Theorem 7.4 / Theorem 1.4(4). -/
structure FirstOrderPeriodData (m : ℕ) where
  p : Fin m → ℝ
  Sentence : Type
  holds : Sentence → Prop
  tarskiQE : Sentence → QuantFreeFormula m
  isZero : MvPolynomial (Fin m) ℤ → Bool
  isPos : MvPolynomial (Fin m) ℤ → Bool
  h_qe_equiv : ∀ s : Sentence, holds s ↔ evalFormula p (tarskiQE s)
  h_zero_oracle : ∀ P, isZero P = true ↔ MvPolynomial.aeval p P = 0
  h_pos_oracle :
    ∀ P, MvPolynomial.aeval p P ≠ 0 → (isPos P = true ↔ 0 < MvPolynomial.aeval p P)

end KZDec
