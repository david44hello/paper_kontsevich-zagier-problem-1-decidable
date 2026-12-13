-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import KZDec.Defs.Basic
import KZDec.Proofs.C01_HypographTonelli
import KZDec.Proofs.C02_OrthantConvergence
import KZDec.Proofs.C03_SosPolarRemoval
import KZDec.Proofs.C04_CircleCollapse
import KZDec.Proofs.C05_CircleFiberIntegral
import KZDec.Proofs.C06_CechIdempotents
import KZDec.Proofs.C07_SubquotientCalculus
import KZDec.Proofs.C08_LevelBoundHodgeOrth
import KZDec.Proofs.C09_JointPGLevelHodge
import KZDec.Proofs.C10_NilpotentModerateness
import KZDec.Proofs.C11_TorsorOrbitDimension
import KZDec.Proofs.C12_KonigElimIdeal
import KZDec.Proofs.C13_MonomialPullback
import KZDec.Proofs.C14_FormatUniform
import KZDec.Proofs.C15_ComplexToReal
import KZDec.Proofs.C16_NorthcottLandau
import KZDec.Proofs.C17_RationalMoat
import KZDec.Proofs.C18_GroebnerRecovery
import KZDec.Proofs.C19_StrictOrdering
import KZDec.Proofs.C20_AlgebraicityFieldMem
import KZDec.Proofs.C21_FirstOrderReduction
import KZDec.Proofs.C22_NonVacuity

/-!
# Linked Solution Statements for Decidability of Kontsevich–Zagier Periods

All 22 locked target declarations (`c01`–`c22`) covering Theorems 1.1–1.5,
Propositions 2.1, 3.1, 4.3, 5.3, 7.1, 8.1, Lemmas 4.1–4.2, 5.1, 7.2,
Theorems 5.2, 5.4, 7.3, 7.4, and simultaneous non-vacuity witnesses (`c22`).

All 22 proved target declarations (`c01`–`c22`), matching `Challenge.lean`
definitionally with zero placeholders and zero custom postulates (strictly
`[propext, Classical.choice, Quot.sound]`).
-/

@[expose] public section

open scoped BigOperators
open MeasureTheory

namespace KZDec

/-! ### Lane A (Sections 2, 3, 4, 5.1–5.2, 8.1): Geometric Reduction, Measure Theory & Torsors -/

/-- **C01 (Section 2.1 & Proposition 8.1(2)–(3) — Hypograph Tonelli Reduction):**
For any measurable domain `G ⊆ ℝ^n` and measurable real function `f : ℝ^n → ℝ`, the
Lebesgue volumes of the strict positive and negative hypographs `G⁺, G⁻ ⊆ ℝ^{n+1}` equal
the positive- and negative-part integrals of `f`; `f` is integrable on `G` if and only if
both hypograph volumes are finite, in which case `∫_G f = vol(G⁺) - vol(G⁻)`. -/
theorem c01_hypograph_tonelli_reduction :
    ∀ (n : ℕ) (G : Set (Fin n → ℝ)) (f : (Fin n → ℝ) → ℝ),
      MeasurableSet G → Measurable f →
      volume (posHypograph G f) = ∫⁻ x in G, ENNReal.ofReal (max (f x) 0) ∧
      volume (negHypograph G f) = ∫⁻ x in G, ENNReal.ofReal (max (-f x) 0) ∧
      (IntegrableOn f G volume ↔
        volume (posHypograph G f) < ⊤ ∧ volume (negHypograph G f) < ⊤) ∧
      (IntegrableOn f G volume →
        ∫ x in G, f x =
          (volume (posHypograph G f)).toReal - (volume (negHypograph G f)).toReal) := by
  exact KZDec.Proofs.c01_proof

/-- **C02 (Section 2.1, Equation (2.1) — Exact Orthant Monomial Convergence Criterion):**
On any genuine positive open orthant box `∏_{j=1}^r (0, ε_j)` (`r ≥ 1`, `∀ j, 0 < ε_j`),
the box has positive finite Lebesgue volume, and the monomial density `∏_{j=1}^r |x_j|^{a_j}`
(`a_j ∈ ℤ`) is Lebesgue integrable on the box if and only if every exponent satisfies `a_j ≥ 0`. -/
theorem c02_orthant_convergence_criterion :
    ∀ (r : ℕ) (ε : Fin r → ℝ) (a : Fin r → ℤ),
      1 ≤ r → (∀ j, 0 < ε j) →
      0 < volume (orthantBox ε) ∧
      volume (orthantBox ε) < ⊤ ∧
      (IntegrableOn (orthantMonomial a) (orthantBox ε) volume ↔ ∀ j : Fin r, 0 ≤ a j) := by
  exact KZDec.Proofs.c02_proof

/-- **C03 (Section 2.1 — Exact Real Sum-of-Squares Polar Removal):**
For homogeneous equations `g_a` of degrees `d_a ≤ M` cutting out the polar locus `P_∞`,
`F(Z) = ∑_a g_a(Z)^2 (∑_{ν=0}^N Z_ν^2)^{M - d_a}` is homogeneous of degree `2M`, vanishes on
nonzero real projective points if and only if every `g_a` vanishes, and vanishes over any
`ℝ`-algebra (in particular `ℂ`) wherever every `g_a` vanishes. -/
theorem c03_sos_polar_removal :
    ∀ (N k M : ℕ) (g : Fin k → MvPolynomial (Fin (N + 1)) ℝ) (d : Fin k → ℕ),
      (∀ a, (g a).IsHomogeneous (d a)) → (∀ a, d a ≤ M) →
      (sosPolarRemovalPoly g d M).IsHomogeneous (2 * M) ∧
      (∀ z : Fin (N + 1) → ℝ, z ≠ 0 →
        (MvPolynomial.eval z (sosPolarRemovalPoly g d M) = 0 ↔
          ∀ a, MvPolynomial.eval z (g a) = 0)) ∧
      (∀ (R : Type*) [CommRing R] [Algebra ℝ R] (z : Fin (N + 1) → R),
        (∀ a, MvPolynomial.aeval z (g a) = 0) →
          MvPolynomial.aeval z (sosPolarRemovalPoly g d M) = 0) := by
  exact KZDec.Proofs.c03_proof

/-- **C04 (Section 2.2, Equation (2.2) — Circle-Collapse Jacobian, Codimension, and Cleared Form Extension):**
(1) At any point `(x, u, v)` of the suspension `u_j v_j = s_j(x)` where the differentials
`ds_j` of the vanishing pairs `(u_j, v_j) = (0, 0)` are linearly independent, all `c` rows
of the Jacobian are linearly independent.
(2) Over any `r`-fold boundary stratum (`1 ≤ r ≤ min n c`), `(n - r) + (c - r) ≤ n + c - 2`.
(3) On `u v = s` (`ds = v du + u dv`), any alternating 2-form obeys the cleared regular
identity `ω ![ds, du] = u * ω ![dv, du]` everywhere (including `u = 0`), and when `u ≠ 0`
satisfies `ω ![ds, u⁻¹ • du] = ω ![dv, du]`. -/
theorem c04_circle_collapse_jacobian_and_codim :
    (∀ (K : Type*) [Field K] (n c : ℕ) (ds : Fin c → (Fin n → K)) (u v : Fin c → K),
      LinearIndependent K (fun j : {j : Fin c // u j = 0 ∧ v j = 0} => ds j.1) →
      LinearIndependent K (circleCollapseJacRow ds u v)) ∧
    (∀ n c r : ℕ, 1 ≤ r → r ≤ n → r ≤ c → (n - r) + (c - r) ≤ n + c - 2) ∧
    (∀ (K : Type*) [Field K] (M : Type*) [AddCommGroup M] [Module K M]
      (ω : M [⋀^Fin 2]→ₗ[K] K) (u v : K) (du dv ds : M),
      ds = v • du + u • dv →
      ω ![ds, du] = u * ω ![dv, du] ∧
      (u ≠ 0 → ω ![ds, u⁻¹ • du] = ω ![dv, du])) := by
  exact KZDec.Proofs.c04_proof

/-- **C05 (Section 2.2, Equation (2.3) & Theorem 1.1 — Circle-Fiber Integral and Signed Tate Normalization):**
(1) Integrating `du / u` around a circle of radius `r > 0` yields `θ = 2πi`, and the `c`-fold
product yields `θ^c = (2πi)^c`.
(2) For any finite signed collection of volume pieces whose cycle integrals obey the pairing
identity `∫_{Γ̃_ν} Ω_ν = θ^{c_ν} vol_ν`, normalizing by `θ^{-c_ν}` recovers
`∑_ν ε_ν vol_ν = ∑_ν ε_ν (2πi)^{-c_ν} ∫_{Γ̃_ν} Ω_ν`. -/
theorem c05_circle_fiber_integral_and_thm1_1 :
    (∀ (r : ℝ) (c : ℕ), 0 < r →
      (∫ φ in (0 : ℝ)..(2 * Real.pi),
        deriv (fun t : ℝ => (r : ℂ) * Complex.exp (Complex.I * t)) φ /
          ((r : ℂ) * Complex.exp (Complex.I * φ))) = periodTheta ∧
      (∏ _ : Fin c,
        (∫ φ in (0 : ℝ)..(2 * Real.pi),
          deriv (fun t : ℝ => (r : ℂ) * Complex.exp (Complex.I * t)) φ /
            ((r : ℂ) * Complex.exp (Complex.I * φ)))) = periodTheta ^ c) ∧
    (∀ (k : ℕ) (sign : Fin k → ℤ) (divCount : Fin k → ℕ)
      (pieceVol : Fin k → ℝ) (cycleIntegral : Fin k → ℂ),
      (∀ ν, cycleIntegral ν = periodTheta ^ (divCount ν) * (pieceVol ν : ℂ)) →
      ((∑ ν : Fin k, (sign ν : ℝ) * pieceVol ν : ℝ) : ℂ) =
        ∑ ν : Fin k, (sign ν : ℂ) * periodTheta⁻¹ ^ (divCount ν) * cycleIntegral ν) := by
  exact KZDec.Proofs.c05_proof

/-- **C06 (Section 3 — Ordered Čech Stage Shift, Suspension Projector, and Affine-Space Bundle Fiber):**
(1) Every face map decreasing column `j ↦ j - 1` maps stage `b` to stage `b - 1` at the same
filtration index `(b - 1) - (j - 1) = b - j`, with total degree `(b - j) + j = b`.
(2) For commuting idempotents `τ_1, ..., τ_c`, `e = ∏_j (1 - τ_j)` is idempotent and
annihilates every `τ_i` on both sides.
(3) Over any field `K`, the affine replacement fiber `{b : ∑_j b_j g_j = 1}` is nonempty if
and only if some `g_j ≠ 0`, and when nonempty is a translate of the hyperplane
`{w : ∑_j w_j g_j = 0}`. -/
theorem c06_cech_stage_splitting_and_idempotents :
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
  exact KZDec.Proofs.c06_proof

/-- **C07 (Proposition 3.1 & Theorem 1.5(1) — Subquotient Closure Calculus for General Algebraic Pairs):**
(1) `IsSubquotient` is transitive (`V ⪯ U ⪯ W → V ⪯ W`), closed under finite direct products,
realizes the range of any idempotent endomorphism `e` as a subquotient, and realizes any
injective linear image (affine weak Lefschetz slicing) as a subquotient.
(2) Combining these: if `H` is a subquotient of `∀ i : Fin k, U i`, each `U i` embeds into
the range of an idempotent `e i` on `R i`, and each `R i` embeds injectively into a top
cohomology `A i`, then `H` is a subquotient of `∀ i : Fin k, A i`. -/
theorem c07_prop3_1_general_pair_pg_presentation :
    (∀ (K : Type*) [Field K]
      (V U W : Type*) [AddCommGroup V] [Module K V] [AddCommGroup U] [Module K U]
      [AddCommGroup W] [Module K W],
      IsSubquotient K V U → IsSubquotient K U W → IsSubquotient K V W) ∧
    (∀ (K : Type*) [Field K] (k : ℕ)
      (V W : Fin k → Type*) [∀ i, AddCommGroup (V i)] [∀ i, Module K (V i)]
      [∀ i, AddCommGroup (W i)] [∀ i, Module K (W i)],
      (∀ i, IsSubquotient K (V i) (W i)) →
      IsSubquotient K (∀ i, V i) (∀ i, W i)) ∧
    (∀ (K : Type*) [Field K] (k : ℕ)
      (H : Type*) [AddCommGroup H] [Module K H]
      (U R A : Fin k → Type*)
      [∀ i, AddCommGroup (U i)] [∀ i, Module K (U i)]
      [∀ i, AddCommGroup (R i)] [∀ i, Module K (R i)]
      [∀ i, AddCommGroup (A i)] [∀ i, Module K (A i)]
      (e : ∀ i, Module.End K (R i))
      (ι₁ : ∀ i, U i →ₗ[K] LinearMap.range (e i))
      (ι₂ : ∀ i, R i →ₗ[K] A i),
      IsSubquotient K H (∀ i, U i) →
      (∀ i, Function.Injective (ι₁ i)) →
      (∀ i, Function.Injective (ι₂ i)) →
      IsSubquotient K H (∀ i, A i)) := by
  exact KZDec.Proofs.c07_proof

/-- **C08 (Section 4.2 Lemma 4.2(4) & Section 4.3 — Mod-4 Level Bound and Polarized Splitting):**
(1) For every rank `N`, `|GL_N(ℤ/4ℤ)| ≤ 4^{N^2}` (bounding the mod-4 arithmetic level degree).
(2) For a bilinear form `B` on a finite-dimensional space `V` whose restriction to a subspace
`I_p ≤ K_p` is right-nondegenerate, `I_p ⊓ I_p^⊥ = ⊥`, `I_p ⊔ I_p^⊥ = ⊤`, and
`K_p ⊓ I_p^⊥ ≃ₗ K_p / I_p`. -/
theorem c08_level_bound_and_hodge_orth_complement :
    (∀ N : ℕ, Fintype.card (Matrix.GeneralLinearGroup (Fin N) (ZMod 4)) ≤ 4 ^ (N ^ 2)) ∧
    (∀ (K : Type*) [Field K] (V : Type*) [AddCommGroup V] [Module K V] [FiniteDimensional K V]
      (B : LinearMap.BilinForm K V) (I_p K_p : Submodule K V),
      I_p ≤ K_p →
      (∀ v ∈ I_p, (∀ u ∈ I_p, B u v = 0) → v = 0) →
      I_p ⊓ bilinOrth B I_p = ⊥ ∧
      I_p ⊔ bilinOrth B I_p = ⊤ ∧
      Nonempty ((K_p ⊓ bilinOrth B I_p : Submodule K V) ≃ₗ[K] (K_p ⧸ I_p.comap K_p.subtype))) := by
  exact KZDec.Proofs.c08_proof

/-- **C09 (Section 4.3, Proposition 4.3 — Joint PG Generator Mod-4 Arithmetic Level and Hodge Index Interval):**
For any joint generator family `V = ℚ(1) ⊕ ⨁_{α : Fin k} H^{r_α}(R_α/S, ℚ)` of total rank
`N_tot = 1 + ∑ α, N_α`:
(1) The arithmetic mod-4 Galois image subgroup `G_4 ≤ GL_{N_tot}(ℤ/4ℤ)` satisfies
`[E : K_1] = |G_4| ≤ 4^{N_tot^2}`.
(2) Every Hodge index of `ℚ(1)` (`-1`) and of `H^{r_α}(R_α)` (`0 ≤ p ≤ r_α`) lies in the
explicitly computable interval `[-1, Finset.univ.sup relDim]`. -/
theorem c09_prop4_3_finite_record_and_setting_R :
    ∀ (k : ℕ) (S : JointPGGeneratorSpec k),
      let Ntot : ℕ := 1 + ∑ α : Fin k, S.bettiRank α
      let maxDim : ℕ := Finset.univ.sup S.relDim
      Nat.card S.mod4Image ≤ 4 ^ (Ntot ^ 2) ∧
      ((-1 : ℤ) ≤ -1 ∧ (-1 : ℤ) ≤ (maxDim : ℤ)) ∧
      (∀ (α : Fin k) (p : ℤ), 0 ≤ p → p ≤ (S.relDim α : ℤ) →
        (-1 : ℤ) ≤ p ∧ p ≤ (maxDim : ℤ)) := by
  exact KZDec.Proofs.c09_proof

/-- **C10 (Section 5.1, Lemma 5.1 — Nilpotent Monodromy Logarithm Bound and Quantitative Moderateness):**
(1) If `N_1, ..., N_s` are pairwise commuting `r × r` matrices with `N_j^r = 0` (`r ≥ 1`),
then `(∑_{j=1}^s c_j N_j)^{s(r - 1) + 1} = 0`, so the matrix exponential is a polynomial of
degree at most `s(r - 1)`.
(2) On any `LogChartModeratenessData`, every boundary coordinate `z_j` is nonzero and obeys
`|log ‖z_j‖| ≤ max (d_j h_j) (log R_0)` and
`‖(log ‖z_j‖ : ℂ) + i arg_j‖ ≤ max (d_j h_j) (log R_0) + A_0`.
(3) Any truncated exponential polynomial `∑_{k=0}^D B_L^k / k!` (`B_L ≥ 0`) satisfies
`log (M_0 * ∑_{k=0}^D B_L^k / k!) ≤ log M_0 + B_L`. -/
theorem c10_nilpotent_log_exp_and_lem5_1 :
    (∀ (K : Type*) [CommRing K] (s r : ℕ) (N : Fin s → Matrix (Fin r) (Fin r) K) (c : Fin s → K),
      1 ≤ r → (∀ j, (N j) ^ r = 0) → (∀ i j, Commute (N i) (N j)) →
      (∑ j : Fin s, c j • N j) ^ (s * (r - 1) + 1) = 0) ∧
    (∀ (s : ℕ) (D : LogChartModeratenessData s) (j : Fin s),
      0 < ‖D.z j‖ ∧
      |Real.log ‖D.z j‖| ≤ max (D.d j * D.h j) (Real.log D.R0) ∧
      ‖(Real.log ‖D.z j‖ : ℂ) + Complex.I * (D.arg j : ℂ)‖ ≤
        max (D.d j * D.h j) (Real.log D.R0) + D.A0) ∧
    (∀ (D : ℕ) (M0 BL : ℝ), 1 ≤ M0 → 0 ≤ BL →
      Real.log (M0 * ∑ k ∈ Finset.range (D + 1), BL ^ k / (Nat.factorial k : ℝ)) ≤
        Real.log M0 + BL) := by
  exact KZDec.Proofs.c10_proof

/-- **C11 (Section 5.2, Theorem 5.2 & Theorem 1.5 — Coordinate Pinning, Torsor Coset, Local-Dimension Equality & Surjective Orbit Image):**
Abstract algebraic and dimension-theoretic steps of Theorem 5.2 and Theorem 1.5
(scheme-theoretic generation, Zariski closures of period matrices, and realization of
arbitrary algebraic pairs remain outside Lean):
(1) Coordinate pinning (Theorem 5.2(1)): if `gap` holds at `x'` and every coordinate
difference `x'_i - x_i` is low and negligible, then `x' = x`.
(2) Point-level torsor coset (Theorem 5.2(2)): `ρ_a(σ) v_{a,b} = ρ_a(c) v_{a,b}` cuts out `c · M_x`.
(3) Local-dimension equality (Theorem 5.2(3)): combining upper containment (`dim Z_c ≤ dim T_x`)
with scale-enlarged tangent-rank and local smoothness (`dim T_p Z = dim_p Z ≤ dim Z_c`)
forces `dim Z_c = dim MT` (ruling out any strict dimension drop).
(4) Surjective orbit image (Theorem 5.2(4) / Theorem 1.5): for any group homomorphism
`π : G_W →* G_V` mapping a subgroup `M_W` onto `M_V`, the image of the coset `c_W · M_W`
equals the coset `π(c_W) · M_V`. -/
theorem c11_torsor_translation_and_thm5_2_thm1_5 :
    (∀ (K : Type*) [AddGroup K] (d : ℕ) (x x' : Fin d → K) (isLowNeg : K → Prop),
      (∀ z, isLowNeg z → z = 0) →
      (∀ i, isLowNeg (x' i - x i)) →
      x' = x) ∧
    (∀ (G : Type*) [Group G] (L : ℕ) (V : Fin L → Type*) (B : Fin L → Type*)
      (ρ : ∀ a, G →* Equiv.Perm (V a)) (v : ∀ a, B a → V a) (c σ : G),
      (∀ a b, ρ a σ (v a b) = ρ a c (v a b)) ↔ (∀ a b, ρ a (c⁻¹ * σ) (v a b) = v a b)) ∧
    (∀ D : TorsorDimensionData, D.dimZariski = D.dimMT ∧ D.dimSmoothLocal = D.dimMT) ∧
    (∀ (GW GV : Type*) [Group GW] [Group GV] (π : GW →* GV)
      (MW : Subgroup GW) (MV : Subgroup GV) (cW : GW),
      (∀ gV ∈ MV, ∃ gW ∈ MW, π gW = gV) →
      (∀ gW ∈ MW, π gW ∈ MV) →
      ∀ y : GV, (∃ gW ∈ MW, π (cW * gW) = y) ↔ ∃ gV ∈ MV, π cW * gV = y) := by
  exact KZDec.Proofs.c11_proof

/-! ### Lane B (Sections 5.3–5.4, 6, 7, 8.1–8.3): König Trees, Northcott, Decidability & Witnesses -/

/-- **C12 (Section 5.3, Proposition 5.3 — König's Lemma for Binary Trees and Exact Elimination Ideal):**
(1) Every prefix-closed binary tree with no infinite branch has a finite uniform depth bound
and is finite (yielding standard depth and operation count for symbolic Buchberger execution).
(2) For `J_x = I(T_x) + ⟨T_j - ψ_j(σ)⟩ ⊂ K[σ, T]`, a polynomial `P ∈ K[T]` lies in `J_x` if
and only if `P(ψ(σ)) ∈ I(T_x)`. -/
theorem c12_konig_binary_tree_and_elim_ideal :
    (∀ T : Set (List Bool), IsPrefixClosed T → ¬ HasInfiniteBranch T →
      (∃ D : ℕ, ∀ w ∈ T, w.length ≤ D) ∧ T.Finite) ∧
    (∀ (K : Type*) [CommRing K] (N m : ℕ)
      (I_T : Ideal (MvPolynomial (Fin N) K)) (ψ : Fin m → MvPolynomial (Fin N) K)
      (P : MvPolynomial (Fin m) K),
      MvPolynomial.rename Sum.inr P ∈ elimIdeal I_T ψ ↔ MvPolynomial.bind₁ ψ P ∈ I_T) := by
  exact KZDec.Proofs.c12_proof

/-- **C13 (Section 5.4 — Monomial Count and Pulled-Back Polynomial Height Bound):**
(1) The number of monomials of degree `≤ D` in `m` variables obeys `C(D + m, m) ≤ (D + 1)^m`.
(2) The pulled-back height estimate of Section 5.4 is bounded explicitly by a polynomial in
`B`, `H`, and `L` for fixed `m`. -/
theorem c13_monomial_count_and_pullback_height :
    (∀ D m : ℕ, Nat.choose (D + m) m ≤ (D + 1) ^ m) ∧
    (∀ (m D L : ℕ) (B H s : ℝ),
      (D : ℝ) ≤ B → 1 ≤ L → 1 ≤ s → s ≤ (B + 1) ^ m → 0 ≤ H →
      s * H + (D : ℝ) * (m : ℝ) * (L : ℝ) * H + Real.log s + (D : ℝ) * Real.log (L : ℝ) ≤
        (B + 1) ^ m * H + B * (m : ℝ) * (L : ℝ) * H + (m : ℝ) * (B + 1) + B * (L : ℝ)) := by
  exact KZDec.Proofs.c13_proof

/-- **C14 (Propositions 2.1 & 5.3, Theorem 5.4, Theorem 1.3 — Format-Uniform Exponent Across All Inputs and Polynomials):**
For any finite-stratum format decomposition `D`, the single exponent `C = Finset.univ.sup D.stratumExp`
(fixed ahead of all inputs `x` and test polynomials `P`) satisfies `1 ≤ C` and simultaneously
bounds reduced Gröbner basis degree, common field degree `B_0^C`, coefficient height `B_0^C`,
and polynomial transcendence separation `|P(p)| ≥ exp(-B^C)` for EVERY `x : D.Input` and
EVERY `P : D.Poly`. -/
theorem c14_thm5_4_thm1_3_format_uniform_bounds :
    ∀ D : FormatUniformData,
      let C : ℕ := Finset.univ.sup D.stratumExp
      1 ≤ C ∧
      (∀ x : D.Input,
        D.basisDeg x ≤ C ∧
        D.basisFieldDeg x ≤ (D.B0 x) ^ C ∧
        D.basisHeight x ≤ ((D.B0 x : ℝ)) ^ C) ∧
      (∀ (x : D.Input) (P : D.Poly), D.evalVal x P ≠ 0 →
        Real.exp (-((D.Bjoint x P : ℝ) ^ C)) ≤ ‖D.evalVal x P‖) := by
  exact KZDec.Proofs.c14_proof

/-- **C15 (Section 8.1 & Theorem 1.3 — Complex-to-Real Disjoint-Support Expansion and `C_ℂ = 2 C_real`):**
(1) The map `T_j ↦ U_j + i V_j` is injective and preserves evaluation at `a + i b`.
(2) Distinct monomials of `P` expand to disjoint `(α, β)` supports with exact binomial
coefficients `P.coeff (α + β) * i^{∑ β_j} * ∏_j C(α_j + β_j, β_j)`.
(3) For every `B ≥ 2` and `C_real ≥ 1`, `B + B log 2 ≤ 2 B` and
`exp(-B^{2 C_real}) ≤ exp(-(2 B)^{C_real})`, establishing `C_ℂ = 2 C_real`. -/
theorem c15_complex_to_real_expansion_and_2C :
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
      Real.exp (-(B ^ (2 * C_real))) ≤ Real.exp (-((2 * B) ^ C_real))) := by
  exact KZDec.Proofs.c15_proof

/-- **C16 (Section 7.2, Lemma 7.2 — Effective Northcott–Landau Superset Inequalities):**
For positive integers `1 ≤ d ≤ d_0` and `1 ≤ H_0`:
(1) Every integer minimal polynomial coefficient satisfies `C(d, j) exp(d_0 H_0) < 2^{d_0} 3^{d_0 H_0}`.
(2) Every enumerated algebraic number obeys the Landau height bound
`(1/d) log((d_0 + 1) 2^{d_0} 3^{d_0 H_0}) < 2 d_0 H_0 + 2 d_0 = H_1`. -/
theorem c16_northcott_landau_superset_bounds :
    ∀ (d d0 H0 : ℕ), 1 ≤ d → d ≤ d0 → 1 ≤ H0 →
      (∀ j ≤ d,
        (Nat.choose d j : ℝ) * Real.exp ((d0 : ℝ) * (H0 : ℝ)) <
          (2 : ℝ) ^ d0 * (3 : ℝ) ^ (d0 * H0)) ∧
      (1 / (d : ℝ)) * Real.log (((d0 : ℝ) + 1) * (2 : ℝ) ^ d0 * (3 : ℝ) ^ (d0 * H0)) <
        (2 * d0 * H0 + 2 * d0 : ℝ) := by
  exact KZDec.Proofs.c16_proof

/-- **C17 (Section 7.3, Theorem 7.3 Steps 3–5 — Rational Moat, Triangle-Inequality Test, and Ideal Assembly):**
(1) For `B_sep ≥ 2` and `C ≥ 1`, `τ = 3^{-B_sep^C}` satisfies `0 < τ < exp(-B_sep^C)`.
(2) Whenever `v = 0` or `|v| > τ` and `|ṽ - v| < τ / 4`, we have
`v = 0 ↔ |ṽ| < τ / 2 ↔ |ṽ|^2 < (τ / 2)^2`.
(3) If `G ⊆ C_set` generates `I`, then `{P ∈ C_set : P ∈ I}` generates `I`. -/
theorem c17_rational_moat_and_ideal_assembly :
    (∀ (Bsep C : ℕ), 2 ≤ Bsep → 1 ≤ C →
      0 < (3 : ℝ) ^ (-(Bsep ^ C : ℤ)) ∧
      (3 : ℝ) ^ (-(Bsep ^ C : ℤ)) < Real.exp (-((Bsep : ℝ) ^ C))) ∧
    (∀ (τ : ℝ) (v v_tilde : ℂ), 0 < τ → (v = 0 ∨ τ < ‖v‖) → ‖v_tilde - v‖ < τ / 4 →
      (v = 0 ↔ ‖v_tilde‖ < τ / 2) ∧ (‖v_tilde‖ < τ / 2 ↔ ‖v_tilde‖ ^ 2 < (τ / 2) ^ 2)) ∧
    (∀ (R : Type*) [CommRing R] (I : Ideal R) (G Cset : Set R),
      G ⊆ Cset → Ideal.span G = I → Ideal.span {P ∈ Cset | P ∈ I} = I) := by
  exact KZDec.Proofs.c17_proof

/-- **C18 (Proposition 7.1, Theorem 7.3, Theorem 1.2 — Filtered Ideal Recovery over Algebraic Coefficient Fields):**
Over any algebraic coefficient field `K` with `[Algebra K ℂ]` (such as `ℚ̄ ⊂ ℂ`), screening
the finite Northcott superset `D.superset` against the rational moat `τ / 2` using certified
approximations of error `< τ / 4` satisfies `12 ≤ D.Bsep`, recovers the exact vanishing
subset `S = {P ∈ D.superset | P(p) = 0}`, contains `D.trueBasis`, and generates the full
relation ideal `I_K(p) = ker(MvPolynomial.aeval p)`. -/
theorem c18_thm7_3_thm1_2_groebner_algorithm :
    ∀ (K : Type*) [Field K] [Algebra K ℂ] (m : ℕ) (D : GroebnerAlgorithmData K m),
      let τ : ℝ := (3 : ℝ) ^ (-(D.Bsep ^ D.C : ℤ))
      let S : Set (MvPolynomial (Fin m) K) :=
        {P ∈ (D.superset : Set (MvPolynomial (Fin m) K)) | ‖D.approxEval P‖ < τ / 2}
      12 ≤ D.Bsep ∧
      S = {P ∈ (D.superset : Set (MvPolynomial (Fin m) K)) | MvPolynomial.aeval D.p P = 0} ∧
      (D.trueBasis : Set (MvPolynomial (Fin m) K)) ⊆ S ∧
      Ideal.span S = RingHom.ker (MvPolynomial.aeval D.p) := by
  exact KZDec.Proofs.c18_proof

/-- **C19 (Section 7.4 & Section 8.2(2) — Certified Rational Difference Test, Strict Ordering, and Sign Refinement):**
(1) Given certified rational approximations `ã, b̃ : ℚ` within `2^{-N}` of `a, b : ℝ`,
observing the decidable rational inequality `(2 : ℚ)^{1 - N} < |ã - b̃|` certifies `a ≠ b`
and exact strict order `(a < b ↔ ã < b̃) ∧ (b < a ↔ b̃ < ã)`.
(2) Conversely, whenever `a ≠ b`, this certified rational gap is guaranteed for every `N`
with `2^{2 - N} < |a - b|`.
(3) Any interval enclosure `[lo, hi] ∋ v` of width `< |v|` for `v ≠ 0` certifies the exact
sign of `v` via `0 < lo` or `hi < 0`. -/
theorem c19_strict_ordering_and_sign_refinement :
    (∀ (a b : ℝ) (a_tilde b_tilde : ℚ) (N : ℕ),
      |a - (a_tilde : ℝ)| < (2 : ℝ) ^ (-(N : ℤ)) →
      |b - (b_tilde : ℝ)| < (2 : ℝ) ^ (-(N : ℤ)) →
      (2 : ℚ) ^ (1 - (N : ℤ)) < |a_tilde - b_tilde| →
      (a < b ↔ a_tilde < b_tilde) ∧ (b < a ↔ b_tilde < a_tilde) ∧ a ≠ b) ∧
    (∀ (a b : ℝ), a ≠ b → ∀ (N : ℕ), (2 : ℝ) ^ (2 - (N : ℤ)) < |a - b| →
      ∀ (a_tilde b_tilde : ℚ),
        |a - (a_tilde : ℝ)| < (2 : ℝ) ^ (-(N : ℤ)) →
        |b - (b_tilde : ℝ)| < (2 : ℝ) ^ (-(N : ℤ)) →
        (2 : ℚ) ^ (1 - (N : ℤ)) < |a_tilde - b_tilde|) ∧
    (∀ (v lo hi : ℝ), lo ≤ v → v ≤ hi →
      (0 < lo → 0 < v) ∧ (hi < 0 → v < 0) ∧ (v ≠ 0 → hi - lo < |v| → 0 < lo ∨ hi < 0)) := by
  exact KZDec.Proofs.c19_proof

/-- **C20 (Section 8.2(3)–(5) & Theorem 1.4(2)–(3) — Primality, Algebraicity, Algebraic Independence, and Field Membership):**
For any field extension `L / K` and tuple `p : Fin m → L` with relation ideal
`I = ker(MvPolynomial.aeval p)`:
(1) `I` is a prime ideal.
(2) When `K` is algebraically closed, `p_j` is algebraic over `K` if and only if
`T_j - α ∈ I` for some `α ∈ K`.
(3) A subtuple `(p_i)_{i ∈ S}` is algebraically independent over `K` if and only if the
elimination ideal `I ∩ K[T_i : i ∈ S]` is `(0)`.
(4) `p_j ∈ K(p_S)` if and only if there exist `h_0, h_1 ∈ K[T_i : i ∈ S]` with `h_1 ∉ I`
and `h_1 T_j - h_0 ∈ I`. -/
theorem c20_algebraicity_trdeg_and_field_membership :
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
  exact KZDec.Proofs.c20_proof

/-- **C21 (Section 7.4, Section 8.3, Theorem 7.4 & Theorem 1.4(4) — Relative Boolean Truth Reduction):**
Relative Boolean evaluation reduction for quantifier-free real formulas over `ℤ[T_1, ..., T_m]`
(Turing computability of Tarski quantifier elimination and numerical oracles remains outside Lean):
(1) `decideFormula` is sound and complete with respect to `evalFormula p φ` whenever `isZero`
decides `P(p) = 0` and `isPos` decides `P(p) > 0` on nonzero values.
(2) Relative to any truth-preserving translation `tarskiQE` and exact oracles `isZero`/`isPos`,
`decideFormula D.isZero D.isPos (D.tarskiQE s) = true ↔ D.holds s`. -/
theorem c21_thm7_4_thm1_4_first_order_decidability :
    (∀ (m : ℕ) (p : Fin m → ℝ) (isZero isPos : MvPolynomial (Fin m) ℤ → Bool),
      (∀ P, isZero P = true ↔ MvPolynomial.aeval p P = 0) →
      (∀ P, MvPolynomial.aeval p P ≠ 0 → (isPos P = true ↔ 0 < MvPolynomial.aeval p P)) →
      ∀ φ : QuantFreeFormula m, decideFormula isZero isPos φ = true ↔ evalFormula p φ) ∧
    (∀ (m : ℕ) (D : FirstOrderPeriodData m) (s : D.Sentence),
      decideFormula D.isZero D.isPos (D.tarskiQE s) = true ↔ D.holds s) := by
  exact KZDec.Proofs.c21_proof

/-- **C22 (Non-Vacuity Witnesses):**
Every interface structure introduced in `KZDec.Defs.Basic` is inhabited by an explicit,
concrete witness, including a nontrivial `GroebnerAlgorithmData ℚ 1` instance whose
candidate superset simultaneously retains a genuine vanishing relation `P₀` (`aeval p P₀ = 0`)
and rejects a genuine non-vanishing polynomial `P₁` (`aeval p P₁ ≠ 0`). -/
theorem c22_nonvacuity_all_packages :
    Nonempty OrderedCechStageData ∧
    Nonempty (JointPGGeneratorSpec 1) ∧
    Nonempty (LogChartModeratenessData 1) ∧
    Nonempty TorsorDimensionData ∧
    Nonempty FormatUniformData ∧
    (∃ (D : GroebnerAlgorithmData ℚ 1) (P₀ P₁ : MvPolynomial (Fin 1) ℚ),
      P₀ ∈ D.superset ∧ P₁ ∈ D.superset ∧
      MvPolynomial.aeval D.p P₀ = 0 ∧ MvPolynomial.aeval D.p P₁ ≠ 0) ∧
    Nonempty (FirstOrderPeriodData 1) := by
  exact KZDec.Proofs.c22_proof

end KZDec
