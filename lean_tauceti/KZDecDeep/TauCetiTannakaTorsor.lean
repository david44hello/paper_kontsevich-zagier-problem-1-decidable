-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import TauCeti.Algebra.AlgebraicGroup.Representation.Stabilizer
public import TauCeti.Algebra.AlgebraicGroup.Representation.Tannaka.GroupFunctor
public import TauCeti.Algebra.AlgebraicGroup.FunctorOfPoints
public import TauCeti.Algebra.AlgebraicGroup.Smooth.CharZero
public import TauCeti.Algebra.Coalgebra.Comodule.Product
public import TauCeti.Algebra.Coalgebra.Comodule.Evaluation
public import TauCeti.Algebra.Coalgebra.Comodule.PointsAction
public import TauCeti.Algebra.HopfAlgebra.HopfIdeal.Basic
public import TauCeti.Algebra.AlgebraicGroup.HopfIdeal.Points.Naturality
public import TauCeti.AlgebraicGeometry.AffineGroupScheme.Equivalence
public import TauCeti.AlgebraicGeometry.AffineGroupScheme.ClosedImmersion
public import TauCeti.Geometry.Hodge.TensorProduct.Basic
public import TauCeti.Geometry.Hodge.Dual
public import TauCeti.Geometry.Hodge.BaseChange
public import TauCeti.Geometry.Hodge.Tate.Basic
public import TauCeti.Geometry.Hodge.Prod
public import TauCeti.Geometry.Hodge.Substructure

/-!
# Tannakian Hodge-Tensor Stabilizer, Cartier Smoothness & Comparison-Torsor Points via `TauCeti`

This module formalizes Hopf-algebraic Hodge-tensor stabilizers, Cartier smoothness/reducedness,
left-translated comparison-torsor point loci, and functorial torsor surjection directly on
`TauCeti`'s commutative Hopf algebras (`CommHopfAlgCat`, `HopfIdeal`, `Comodule`,
`Submodule.stabilizerHopfIdeal`, `Tannaka.tensorAutFunctor`, `Smooth.CharZero`, `WithConv`) and
pure `HodgeStructure`s:

1. **Ambient Hodge-Tensor Stabilizer Group Scheme, Tannakian Reconstruction & Cartier Smoothness
   over `ℚ` (`mtHopfIdeal`, `mtScheme`, `mtClosedImmersion`, `mtTannakaReconstruction`,
   `mtCoordinate_finiteType_smooth_reduced`, `mtHopfIdeal_le_ker_iff`):**
   Given a commutative Hopf algebra `H` over `ℚ` and a family `B : ι → BettiHodge H` of pure
   rational `TauCeti` Hodge structures carrying an ambient `Comodule ℚ H` action, `mtHopfIdeal H B`
   defines the **preimage inside `Spec(H)` of the ambient pointwise stabilizer of all rational
   `(0, 0)` Hodge tensors** across all weight-`0` tensor-and-dual words `T^w(B)` (polarizability,
   intrinsic Mumford–Tate comparison, mixed realizations, and finite-tensor detection are outside
   this module's scope). We prove:
   - the graph-line sub-Hodge criterion (`graphLine_isHodgeSubstructure_iff`),
   - closed immersion `Spec(mtCoordinate B) ↪ Spec(H)` (`mtClosedImmersion`),
   - full Tannakian reconstruction (`mtTannakaReconstruction`),
   - **finite type, Cartier smoothness, and reducedness of `mtCoordinate B` over `ℚ`** whenever `H`
     is of finite type over `ℚ` (`mtCoordinate_finiteType_smooth_reduced`), and
   - functor-of-points characterization on all commutative `ℚ`-algebras `A` (including `ℂ` and
     rings with nilpotents).
2. **Comparison-Torsor Coset Cut Out by Rational Hodge Tensors
   (`comparison_torsor_hodge_tensor_cutting`):**
   For any comparison point `c : WithConv (H →ₐ[ℚ] A)`, a point `σ : WithConv (H →ₐ[ℚ] A)` lies
   in the left coset `c · MT(B)(A)` (`c⁻¹ * σ` annihilates `mtHopfIdeal H B`) if and only if `σ`
   and `c` map every rational `(0, 0)` Hodge tensor `v ∈ hodgeClasses B w` to the exact same
   element in `A ⊗[ℚ] T^w(B)`.
3. **Closed-Subscheme `A`-Valued Point Characterization of Left-Translated Comparison Torsors
   (`torsorIdeal`, `comparison_torsor_closed_subscheme_points`,
   `mt_torsor_closed_subscheme_points`):**
   Using the left-translation comorphism `leftTranslateComorph c : H →ₐ[ℚ] A ⊗[ℚ] H`, we construct
   the explicit ideal `torsorIdeal I c : Ideal (A ⊗[ℚ] H)` for any `HopfIdeal ℚ H` `I` and prove
   that the `A`-valued points `σ : WithConv (H →ₐ[ℚ] A)` of the closed subscheme defined by
   `torsorIdeal I c` are precisely the left coset `c · G_I(A)`. Specialized to `I = mtHopfIdeal H B`,
   the `A`-valued points of the closed subscheme defined by `torsorIdeal (mtHopfIdeal H B) c` are
   precisely those `σ` matching `c` on every rational `(0, 0)` Hodge tensor.
4. **Functorial Surjection of Comparison Torsors & `A`-Point Vanishing Pullback
   (`comparison_torsor_functorial_surjection`):**
   For any bialgebra homomorphism `φ : HV →ₐc[ℚ] HW` inducing `π : G_W(A) →* G_V(A)` assumed to
   map `G_{I_W}(A)` into and onto `G_{I_V}(A)`, `π` maps the `A`-valued points of the closed
   subscheme `torsorIdeal I_W c_W` onto those of `torsorIdeal I_V (π c_W)`, and an element
   `P ∈ A ⊗[ℚ] HV` vanishes on all `A`-valued points of the latter if and only if `(1 ⊗ φ)(P)`
   vanishes on all `A`-valued points of the former (this does not prove the surjectivity assumption
   or identify scheme-theoretic ideals by radical descent).
-/

@[expose] public section
noncomputable section

open TauCeti TauCeti.Hodge TauCeti.CommHopfAlgCat CategoryTheory TensorProduct
open scoped TensorProduct

namespace KZDecDeep.TannakaTorsor

/-! ### 1. Betti Hodge Comodules & Tensor Words -/

/-- A pure rational `TauCeti` `HodgeStructure` of weight `weight` carrying an ambient
finite-dimensional `Comodule ℚ H` action. -/
structure BettiHodge (H : CommHopfAlgCat.{0} ℚ) where
  V : Type
  [add : AddCommGroup V]
  [mod : Module ℚ V]
  [fin : Module.Finite ℚ V]
  [co : Comodule ℚ H V]
  weight : ℤ
  hs : HodgeStructure (isBaseChange_ratTensorMap ℂ V) weight

attribute [instance] BettiHodge.add BettiHodge.mod BettiHodge.fin BettiHodge.co

namespace BettiHodge

variable {H : CommHopfAlgCat.{0} ℚ}

/-- Transport a lattice Hodge structure to its rational Betti coordinates. -/
abbrev ofLattice {L V W : Type} [AddCommGroup L] [AddCommGroup V] [Module ℚ V]
    [Module.Finite ℚ V] [Comodule ℚ H V] [AddCommGroup W] [Module ℂ W]
    {i : L →ₗ[ℤ] V} {j : L →ₗ[ℤ] W} (hi : IsBaseChange ℚ i)
    (hj : IsBaseChange ℂ j) {n : ℤ} (hs : HodgeStructure hj n) : BettiHodge H where
  V := V
  weight := n
  hs := HodgeStructureOn.comap (rationalToComplexLinearEquiv hi hj) (by
    intro x
    induction x using TensorProduct.inductionOn with
    | add x y hx hy => simp only [map_add, hx, hy]
    | tmul a v =>
      rw [latticeConjugation_toEquiv_apply, latticeConj_ratTensorMap_tmul,
        latticeConjugation_toEquiv_apply, latticeConj_rationalToComplexLinearEquiv_tmul]) hs

theorem tensor_conj (X Y : BettiHodge H) (x : ℂ ⊗[ℚ] (X.V ⊗[ℚ] Y.V)) :
    AlgebraTensorModule.distribBaseChange ℚ ℂ X.V Y.V
        ((latticeConjugation (isBaseChange_ratTensorMap ℂ (X.V ⊗[ℚ] Y.V))).toEquiv x) =
      ((latticeConjugation (isBaseChange_ratTensorMap ℂ X.V)).tensorProduct
        (latticeConjugation (isBaseChange_ratTensorMap ℂ Y.V))).toEquiv
          (AlgebraTensorModule.distribBaseChange ℚ ℂ X.V Y.V x) := by
  induction x using TensorProduct.inductionOn with
  | add x y hx hy => simp only [map_add, hx, hy]
  | tmul a t =>
    induction t using TensorProduct.inductionOn with
    | add x y hx hy => simp only [tmul_add, map_add, hx, hy]
    | tmul v w =>
      simp only [latticeConjugation_toEquiv_apply, latticeConj_ratTensorMap_tmul,
        AlgebraTensorModule.distribBaseChange_tmul, Conjugation.tensorProduct_toEquiv_tmul,
        map_one]

/-- Tensor product of two `BettiHodge` representations. -/
abbrev tensor (X Y : BettiHodge H) : BettiHodge H where
  V := X.V ⊗[ℚ] Y.V
  co := Comodule.tensor ℚ H X.V Y.V
  weight := X.weight + Y.weight
  hs := HodgeStructureOn.comap (AlgebraTensorModule.distribBaseChange ℚ ℂ X.V Y.V)
    (tensor_conj X Y) (HodgeStructureOn.tensorProduct X.hs Y.hs)

theorem dual_conj (X : BettiHodge H) (x : ℂ ⊗[ℚ] Module.Dual ℚ X.V) :
    TauCeti.Module.Dual.baseChangeEvaluationEquiv
        ((latticeConjugation (isBaseChange_ratTensorMap ℂ (Module.Dual ℚ X.V))).toEquiv x) =
      (latticeConjugation (isBaseChange_ratTensorMap ℂ X.V)).dual.toEquiv
        (TauCeti.Module.Dual.baseChangeEvaluationEquiv x) := by
  induction x using TensorProduct.inductionOn with
  | add x y hx hy => simp only [map_add, hx, hy]
  | tmul a f =>
    apply LinearMap.ext
    intro y
    induction y using TensorProduct.inductionOn with
    | add x y hx hy => simp only [map_add, hx, hy]
    | tmul b v =>
      simp [Conjugation.dual_toEquiv_apply, latticeConjugation_toEquiv_apply,
        TauCeti.Module.Dual.baseChangeEvaluation_tmul]

/-- Dual of a `BettiHodge` representation. -/
abbrev dual (X : BettiHodge H) : BettiHodge H where
  V := Module.Dual ℚ X.V
  co := Comodule.dual ℚ H X.V
  weight := -X.weight
  hs := HodgeStructureOn.comap TauCeti.Module.Dual.baseChangeEvaluationEquiv
    (dual_conj X) (HodgeStructureOn.dual X.hs)

/-- Trivial weight-`0` unit `BettiHodge` representation `ℚ(0)`. -/
abbrev unit (H : CommHopfAlgCat.{0} ℚ) : BettiHodge H :=
  letI : Comodule ℚ H ℚ := Comodule.trivial
  ofLattice (IsBaseChange.linearMap ℤ ℚ) isBaseChange_tateLatticeMap (tate 0)

/-- A formal tensor-and-dual word in an indexed family `ι`. -/
inductive TensorWord (ι : Type*) where
  | unit : TensorWord ι
  | gen (i : ι) : TensorWord ι
  | dual (w : TensorWord ι) : TensorWord ι
  | tensor (w₁ w₂ : TensorWord ι) : TensorWord ι

/-- Realization of a formal tensor word on a family `B : ι → BettiHodge H`. -/
def realize {ι : Type*} (B : ι → BettiHodge H) : TensorWord ι → BettiHodge H
  | .unit => unit H
  | .gen i => B i
  | .dual w => (realize B w).dual
  | .tensor w₁ w₂ => (realize B w₁).tensor (realize B w₂)

/-- Weight-zero tensor words over a family `B : ι → BettiHodge H`. -/
abbrev ZeroWord {ι : Type*} (B : ι → BettiHodge H) :=
  {w : TensorWord ι // (realize B w).weight = 0}

/-- Underlying rational vector space of a weight-zero tensor word. -/
abbrev tensorSpace {ι : Type*} (B : ι → BettiHodge H) (w : ZeroWord B) : Type :=
  (realize B w.1).V

/-- The rational `(0, 0)` Hodge tensor subspace of a weight-zero tensor word `w`. -/
def hodgeClasses {ι : Type*} (B : ι → BettiHodge H) (w : ZeroWord B) :
    Submodule ℚ (tensorSpace B w) where
  carrier := {v | (1 : ℂ) ⊗ₜ[ℚ] v ∈ (realize B w.1).hs.piece 0}
  add_mem' {x y} hx hy := by
    change (1 : ℂ) ⊗ₜ[ℚ] (x + y) ∈ (realize B w.1).hs.piece 0
    rw [tmul_add]
    exact Submodule.add_mem _ hx hy
  zero_mem' := by
    change (1 : ℂ) ⊗ₜ[ℚ] (0 : tensorSpace B w) ∈ (realize B w.1).hs.piece 0
    rw [tmul_zero]
    exact Submodule.zero_mem _
  smul_mem' q {x} hx := by
    change (1 : ℂ) ⊗ₜ[ℚ] (q • x) ∈ (realize B w.1).hs.piece 0
    have hsmul : (1 : ℂ) ⊗ₜ[ℚ] (q • x) = (algebraMap ℚ ℂ q) • ((1 : ℂ) ⊗ₜ[ℚ] x) := by
      rw [tmul_smul, algebraMap_smul]
    rw [hsmul]
    exact Submodule.smul_mem _ _ hx

@[simp]
theorem mem_hodgeClasses {ι : Type*} (B : ι → BettiHodge H) (w : ZeroWord B)
    (v : tensorSpace B w) :
    v ∈ hodgeClasses B w ↔ (1 : ℂ) ⊗ₜ[ℚ] v ∈ (realize B w.1).hs.piece 0 :=
  Iff.rfl

end BettiHodge

/-! ### 2. Normalized Graph Lines, Hodge Substructures & Ambient Hodge-Tensor Stabilizer Group -/

section HodgeTensorStabilizer

variable {H : CommHopfAlgCat.{0} ℚ}

/-- Normalized line `ℚ · (1, v) ⊂ ℚ × V` whose stabilizer equals the pointwise stabilizer of `v`. -/
def graphLine {V : Type} [AddCommGroup V] [Module ℚ V] (v : V) : Submodule ℚ (ℚ × V) :=
  Submodule.span ℚ {(1, v)}

/-- Scalar extension of `ℚ × V` to `ℂ × (ℂ ⊗[ℚ] V)`. -/
def splitMap (V : Type) [AddCommGroup V] [Module ℚ V] :
    ℂ ⊗[ℚ] (ℚ × V) →ₗ[ℂ] ℂ × (ℂ ⊗[ℚ] V) :=
  ((AlgebraTensorModule.rid ℚ ℂ ℂ).toLinearMap ∘ₗ (LinearMap.fst ℚ ℚ V).baseChange ℂ).prod
    ((LinearMap.snd ℚ ℚ V).baseChange ℂ)

/-- Direct sum of a weight-`0` `HodgeStructure` with the Tate unit `ℚ(0)`. -/
def withTateUnit {V : Type} [AddCommGroup V] [Module ℚ V]
    (hs : HodgeStructure (isBaseChange_ratTensorMap ℂ V) 0) :=
  HodgeStructureOn.prod (tate 0) hs
    (latticeConjugation_prodMap_toEquiv_apply isBaseChange_tateLatticeMap
      (isBaseChange_ratTensorMap ℂ V))

/-- **Graph-Line Hodge Substructure Criterion:**
For any weight-`0` `TauCeti` `HodgeStructure` `hs`, the complexified graph line `ℂ · (1, 1 ⊗ v)`
is a sub-Hodge structure of `ℚ(0) ⊕ V` if and only if `v` is a `(0, 0)` Hodge tensor. -/
theorem graphLine_isHodgeSubstructure_iff {V : Type} [AddCommGroup V] [Module ℚ V]
    (hs : HodgeStructure (isBaseChange_ratTensorMap ℂ V) 0) (v : V) :
    (withTateUnit hs).IsSubstructure (((graphLine v).baseChange ℂ).map (splitMap V)) ↔
      (1 : ℂ) ⊗ₜ[ℚ] v ∈ hs.piece 0 := by
  have hcmplx : ((graphLine v).baseChange ℂ).map (splitMap V) =
      Submodule.span ℂ {((1 : ℂ), (1 : ℂ) ⊗ₜ[ℚ] v)} := by
    rw [graphLine, Submodule.baseChange_span, Set.image_singleton, TensorProduct.mk_apply,
      Submodule.map_span, Set.image_singleton]
    simp [splitMap]
  rw [hcmplx]
  let t : ℂ × (ℂ ⊗[ℚ] V) := (1, (1 : ℂ) ⊗ₜ[ℚ] v)
  let L := Submodule.span ℂ {t}
  have ht : t ∈ L := Submodule.mem_span_singleton_self _
  have hpiece (p : ℤ) : (withTateUnit hs).piece p = ((tate 0).piece p).prod (hs.piece p) :=
    HodgeStructureOn.prod_piece _ _ _ _
  constructor
  · intro h
    have hle : L ≤ (withTateUnit hs).piece 0 := by
      refine h.le_iSup_inf_piece.trans (iSup_le fun p => ?_)
      by_cases hp : p = 0
      · subst p
        exact inf_le_right
      rintro x ⟨hx, hx'⟩
      obtain ⟨a, rfl⟩ := Submodule.mem_span_singleton.mp hx
      rw [hpiece, tate_piece, neg_zero, ite_eq_right hp] at hx'
      have ha : a = 0 := by simpa [t] using (Submodule.mem_prod.mp hx').1
      rw [ha, zero_smul]
      exact Submodule.zero_mem _
    have h₀ := hle ht
    rw [hpiece] at h₀
    exact (Submodule.mem_prod.mp h₀).2
  · intro h
    constructor
    · intro x hx
      obtain ⟨a, rfl⟩ := Submodule.mem_span_singleton.mp hx
      apply Submodule.mem_span_singleton.mpr
      refine ⟨(starRingEnd ℂ) a, ?_⟩
      rw [map_smulₛₗ, latticeConjugation_prodMap_toEquiv_apply
        isBaseChange_tateLatticeMap (isBaseChange_ratTensorMap ℂ V)]
      simp [latticeConjugation_toEquiv_apply, latticeConj_tateLatticeMap]
    · apply le_iSup_of_le (0 : ℤ)
      apply le_inf le_rfl
      rw [Submodule.span_singleton_le_iff_mem, hpiece, tate_piece, neg_zero, ite_eq_left rfl]
      exact Submodule.mem_prod.mpr ⟨Submodule.mem_top, h⟩

/-- Stabilizer Hopf ideal fixing a single vector `v : V` pointwise over any `ℚ`-algebra `A`. -/
def vectorStabilizerIdeal (H : CommHopfAlgCat.{0} ℚ)
    {V : Type} [AddCommGroup V] [Module ℚ V] [Comodule ℚ H V] (v : V) : HopfIdeal ℚ H :=
  letI : Comodule ℚ H ℚ := Comodule.trivial
  letI : Comodule ℚ H (ℚ × V) := Comodule.Prod
  (graphLine v).stabilizerHopfIdeal H

theorem vectorStabilizerIdeal_le_ker_iff
    {V : Type} [AddCommGroup V] [Module ℚ V] [Comodule ℚ H V]
    {A : Type} [CommRing A] [Algebra ℚ A] (g : WithConv (H →ₐ[ℚ] A)) (v : V) :
    (vectorStabilizerIdeal H v).toIdeal ≤ RingHom.ker g.ofConv ↔
      Comodule.endOfPoint V g.ofConv (1 ⊗ₜ[ℚ] v) = 1 ⊗ₜ[ℚ] v := by
  let _ : Comodule ℚ H ℚ := Comodule.trivial
  let _ : Comodule ℚ H (ℚ × V) := Comodule.Prod
  rw [vectorStabilizerIdeal, (graphLine v).stabilizerHopfIdeal_le_ker_iff g,
    graphLine, Submodule.baseChange_span, Set.image_singleton, TensorProduct.mk_apply,
    Submodule.map_span, Set.image_singleton]
  constructor
  · intro h
    have hmem := h.le (Submodule.mem_span_singleton_self _)
    obtain ⟨a, ha⟩ := Submodule.mem_span_singleton.mp hmem
    have hfst := congrArg ((LinearMap.fst ℚ ℚ V).baseChange A) ha
    have h₁ := Comodule.baseChange_comp_endOfPoint
      (Comodule.prodFst (R := ℚ) (C := H) (M := ℚ) (N := V)) g.ofConv
    rw [Comodule.prodFst_toLinearMap, Comodule.endOfPoint_trivial] at h₁
    rw [map_smul, ← LinearMap.comp_apply, h₁, LinearMap.id_comp,
      LinearMap.baseChange_tmul, LinearMap.fst_apply] at hfst
    have ha1 : a = 1 := by
      simpa using congrArg (AlgebraTensorModule.rid ℚ A A) hfst
    rw [ha1, one_smul] at ha
    have h₂ := Comodule.baseChange_comp_endOfPoint
      (Comodule.prodSnd (R := ℚ) (C := H) (M := ℚ) (N := V)) g.ofConv
    rw [Comodule.prodSnd_toLinearMap] at h₂
    have hsnd := congrArg ((LinearMap.snd ℚ ℚ V).baseChange A) ha.symm
    rw [← LinearMap.comp_apply, h₂, LinearMap.comp_apply,
      LinearMap.baseChange_tmul, LinearMap.snd_apply] at hsnd
    exact hsnd
  · intro hv
    have hl := Comodule.baseChange_comp_endOfPoint
      (Comodule.prodInl (R := ℚ) (C := H) (M := ℚ) (N := V)) g.ofConv
    have hr := Comodule.baseChange_comp_endOfPoint
      (Comodule.prodInr (R := ℚ) (C := H) (M := ℚ) (N := V)) g.ofConv
    rw [Comodule.prodInl_toLinearMap, Comodule.endOfPoint_trivial] at hl
    rw [Comodule.prodInr_toLinearMap] at hr
    have hl' := LinearMap.congr_fun hl ((1 : A) ⊗ₜ[ℚ] (1 : ℚ))
    have hr' := LinearMap.congr_fun hr ((1 : A) ⊗ₜ[ℚ] v)
    simp only [LinearMap.comp_apply, hv, LinearMap.id_apply, LinearMap.baseChange_tmul,
      LinearMap.inl_apply, LinearMap.inr_apply] at hl' hr'
    have he := congrArg₂ (· + ·) hl' hr'
    rw [← map_add, ← tmul_add, Prod.mk_add_mk, add_zero, zero_add] at he
    rw [← he]

/-- **Preimage of the Pointwise Hodge-Tensor Stabilizer Hopf Ideal over `ℚ`:**
The rational Hopf ideal inside `H` cutting out the preimage inside `Spec(H)` of the simultaneous
stabilizer of all rational `(0, 0)` Hodge tensors in all weight-`0` tensor spaces `T^w(B)`. -/
def mtHopfIdeal (H : CommHopfAlgCat.{0} ℚ)
    {ι : Type*} (B : ι → BettiHodge H) : HopfIdeal ℚ H :=
  ⨆ (w : BettiHodge.ZeroWord B) (v : BettiHodge.hodgeClasses B w),
    vectorStabilizerIdeal H v.1

/-- Coordinate Hopf algebra of the stabilizer subgroup scheme over `ℚ`. -/
abbrev mtCoordinate {ι : Type*} (B : ι → BettiHodge H) : CommHopfAlgCat.{0} ℚ :=
  quotient H (mtHopfIdeal H B)

/-- Affine group scheme over `Spec(ℚ)` representing the ambient Hodge-tensor stabilizer. -/
def mtScheme {ι : Type*} (B : ι → BettiHodge H) :
    AffineGroupSchemeCat (CommRingCat.of ℚ) :=
  (commHopfAlgCatOpEquivAffineGroupSchemeCat (CommRingCat.of ℚ)).functor.obj
    (Opposite.op (mtCoordinate B))

/-- The inclusion `mtScheme B ↪ Spec(H)` is a closed immersion of affine group schemes over `ℚ`. -/
theorem mtClosedImmersion {ι : Type*} (B : ι → BettiHodge H) :
    AlgebraicGeometry.IsClosedImmersion
      (((AlgebraicGeometry.hopfSpec (CommRingCat.of ℚ)).map
        (mkQuotient H (mtHopfIdeal H B)).op).hom.hom.left) :=
  (isClosedImmersion_hopfSpec_map_iff (S := CommRingCat.of ℚ) _).mpr
    (mkQuotient_surjective H (mtHopfIdeal H B))

/-- **Full Tannakian Reconstruction (`TauCeti.Tannaka.pointsFunctorIsoTensorAutFunctor`):**
The functor of points of `mtScheme B` is naturally isomorphic to the Tannakian tensor-automorphism
functor of its finite-dimensional representations. -/
def mtTannakaReconstruction {ι : Type*} (B : ι → BettiHodge H) :
    quotientPointsSubgroupFunctor H (mtHopfIdeal H B) ⋙ GrpCat.uliftFunctor.{1, 0} ≅
      Tannaka.tensorAutFunctor ℚ (mtCoordinate B) :=
  Functor.isoWhiskerRight (quotientPointsSubgroupNatIso H (mtHopfIdeal H B)).symm _ ≪≫
    Tannaka.pointsFunctorIsoTensorAutFunctor ℚ (mtCoordinate B)

/-- **Cartier Smoothness, Finite Type & Reducedness over `ℚ` (`TauCeti.Smooth.CharZero`):**
Whenever the ambient Hopf algebra `H` is of finite type over `ℚ`, the quotient coordinate Hopf
algebra `mtCoordinate B` is of finite type over `ℚ`, smooth over `ℚ`, and reduced. -/
theorem mtCoordinate_finiteType_smooth_reduced [Algebra.FiniteType ℚ H]
    {ι : Type*} (B : ι → BettiHodge H) :
    Algebra.FiniteType ℚ (mtCoordinate B) ∧
    Algebra.Smooth ℚ (mtCoordinate B) ∧
    IsReduced (mtCoordinate B) := by
  have hft : Algebra.FiniteType ℚ (mtCoordinate B) :=
    Algebra.FiniteType.of_surjective (mkQuotient H (mtHopfIdeal H B)).hom.toAlgHom
      (mkQuotient_surjective H (mtHopfIdeal H B))
  have hsm : Algebra.Smooth ℚ (mtCoordinate B) :=
    (smoothCommHopfAlgProperty_iff (mtCoordinate B)).mp
      (smoothCommHopfAlgProperty_of_charZero ℚ (mtCoordinate B))
  have hred : IsReduced (mtCoordinate B) :=
    HopfAlgebra.isReduced_of_charZero ℚ (mtCoordinate B)
  exact ⟨hft, hsm, hred⟩

/-- **Functor-of-Points Characterization of the Ambient Hodge-Tensor Stabilizer:**
Over any commutative `ℚ`-algebra `A` (including `ℂ` and rings with nilpotents),
`g : WithConv (H →ₐ[ℚ] A)` annihilates `mtHopfIdeal H B` iff `g` fixes every rational `(0, 0)`
Hodge tensor in every weight-`0` tensor space. -/
theorem mtHopfIdeal_le_ker_iff {ι : Type*} (B : ι → BettiHodge H)
    {A : Type} [CommRing A] [Algebra ℚ A] (g : WithConv (H →ₐ[ℚ] A)) :
    (mtHopfIdeal H B).toIdeal ≤ RingHom.ker g.ofConv ↔
      ∀ (w : BettiHodge.ZeroWord B) (v : BettiHodge.tensorSpace B w),
        v ∈ BettiHodge.hodgeClasses B w →
          Comodule.endOfPoint (BettiHodge.tensorSpace B w) g.ofConv (1 ⊗ₜ[ℚ] v) = 1 ⊗ₜ[ℚ] v := by
  simp only [mtHopfIdeal, HopfIdeal.iSup_toIdeal, iSup_le_iff, Subtype.forall,
    vectorStabilizerIdeal_le_ker_iff]

/-- **Comparison-Torsor Coset Cut Out by Rational Hodge Tensors:**
For any comparison point `c : WithConv (H →ₐ[ℚ] A)` and any `σ`, `c⁻¹ * σ` lies in the ambient
Hodge-tensor stabilizer iff `σ` and `c` map every rational `(0, 0)` Hodge tensor `v` to the same
element of `A ⊗[ℚ] T^w(B)`. -/
theorem comparison_torsor_hodge_tensor_cutting {ι : Type*} (B : ι → BettiHodge H)
    {A : Type} [CommRing A] [Algebra ℚ A] (c σ : WithConv (H →ₐ[ℚ] A)) :
    (mtHopfIdeal H B).toIdeal ≤ RingHom.ker (c⁻¹ * σ).ofConv ↔
      ∀ (w : BettiHodge.ZeroWord B) (v : BettiHodge.tensorSpace B w),
        v ∈ BettiHodge.hodgeClasses B w →
          Comodule.endOfPoint (BettiHodge.tensorSpace B w) σ.ofConv (1 ⊗ₜ[ℚ] v) =
            Comodule.endOfPoint (BettiHodge.tensorSpace B w) c.ofConv (1 ⊗ₜ[ℚ] v) := by
  rw [mtHopfIdeal_le_ker_iff]
  refine forall_congr' fun w => forall_congr' fun v => imp_congr_right fun _ => ?_
  have hmul := LinearMap.congr_fun
    (Comodule.endOfPoint_convMul (BettiHodge.tensorSpace B w) c⁻¹ σ) ((1 : A) ⊗ₜ[ℚ] v)
  have hcompL := Comodule.endOfPoint_comp_inv (BettiHodge.tensorSpace B w) c
  have hcompR := Comodule.endOfPoint_inv_comp (BettiHodge.tensorSpace B w) c
  rw [LinearMap.comp_apply] at hmul
  rw [hmul]
  constructor
  · intro h
    have h' := congrArg (Comodule.endOfPoint (BettiHodge.tensorSpace B w) c.ofConv) h
    have hL := LinearMap.congr_fun hcompL
      (Comodule.endOfPoint (BettiHodge.tensorSpace B w) σ.ofConv (1 ⊗ₜ[ℚ] v))
    rw [LinearMap.comp_apply, LinearMap.id_apply] at hL
    rw [hL] at h'
    exact h'
  · intro h
    rw [h]
    have hR := LinearMap.congr_fun hcompR ((1 : A) ⊗ₜ[ℚ] v)
    rw [LinearMap.comp_apply, LinearMap.id_apply] at hR
    exact hR

end HodgeTensorStabilizer

/-! ### 3. Left-Translation Comorphism & Closed-Subscheme `A`-Valued Points of `c · G_I` -/

section ClosedSubschemeTorsorPoints

variable {H : Type} [CommRing H] [HopfAlgebra ℚ H]
variable {A : Type} [CommRing A] [Algebra ℚ A]

/-- Evaluation homomorphism `A ⊗[ℚ] H →ₐ[ℚ] A` associated to an `A`-point `σ : WithConv (H →ₐ[ℚ] A)`. -/
def evalPoint (σ : WithConv (H →ₐ[ℚ] A)) : A ⊗[ℚ] H →ₐ[ℚ] A :=
  Algebra.TensorProduct.lift (AlgHom.id ℚ A) σ.ofConv (fun _ _ => Commute.all _ _)

/-- Left-translation comorphism `h ↦ ∑ c⁻¹(h_{(1)}) ⊗ h_{(2)} : H →ₐ[ℚ] A ⊗[ℚ] H`. -/
def leftTranslateComorph (c : WithConv (H →ₐ[ℚ] A)) : H →ₐ[ℚ] A ⊗[ℚ] H :=
  (Algebra.TensorProduct.map c⁻¹.ofConv (AlgHom.id ℚ H)).comp (Bialgebra.comulAlgHom ℚ H)

private lemma algHom_convMul_repr_apply {H A : Type} [CommRing H] [HopfAlgebra ℚ H]
    [CommRing A] [Algebra ℚ A] (f g : WithConv (H →ₐ[ℚ] A)) (h : H) {ι : Type*}
    (hr : Coalgebra.Repr ℚ h ι) :
    (f * g).ofConv h = ∑ i ∈ hr.index, f.ofConv (hr.left i) * g.ofConv (hr.right i) := by
  have h1 : (f * g).ofConv h =
      (WithConv.toConv f.ofConv.toLinearMap * WithConv.toConv g.ofConv.toLinearMap).ofConv h :=
    congrArg (fun m : WithConv (H →ₗ[ℚ] A) => m.ofConv h) (AlgHom.toLinearMap_convMul f g)
  rw [h1]
  exact hr.convMul_apply (WithConv.toConv f.ofConv.toLinearMap)
    (WithConv.toConv g.ofConv.toLinearMap)

/-- Evaluating the left-translation comorphism at `σ` recovers the group product `c⁻¹ * σ`. -/
theorem evalPoint_comp_leftTranslateComorph (c σ : WithConv (H →ₐ[ℚ] A)) :
    (evalPoint σ).comp (leftTranslateComorph c) = (c⁻¹ * σ).ofConv := by
  ext h
  simp only [AlgHom.comp_apply, leftTranslateComorph, evalPoint, Bialgebra.comulAlgHom_apply]
  have hr := Coalgebra.Repr.arbitrary (R := ℚ) h
  change Algebra.TensorProduct.lift (AlgHom.id ℚ A) σ.ofConv _
      (Algebra.TensorProduct.map c⁻¹.ofConv (AlgHom.id ℚ H) (Coalgebra.comul (R := ℚ) h)) =
    (c⁻¹ * σ).ofConv h
  rw [← hr.eq, map_sum, map_sum, algHom_convMul_repr_apply c⁻¹ σ h hr]
  refine Finset.sum_congr rfl fun i _ => ?_
  simp [Algebra.TensorProduct.map_tmul, Algebra.TensorProduct.lift_tmul]

/-- **Explicit Ideal of the Left-Translated Closed Subscheme `c · G_I` inside `A ⊗[ℚ] H`:**
The ideal of `A ⊗[ℚ] H` generated by the left-translated image of `I`. -/
def torsorIdeal (I : HopfIdeal ℚ H) (c : WithConv (H →ₐ[ℚ] A)) : Ideal (A ⊗[ℚ] H) :=
  Ideal.map (leftTranslateComorph c : H →+* A ⊗[ℚ] H) I.toIdeal

/-- **`A`-Valued Points of the Closed Subscheme Defined by `torsorIdeal I c`:**
An `A`-point `σ : WithConv (H →ₐ[ℚ] A)` belongs to the `A`-valued points of the closed subscheme
defined by `torsorIdeal I c` if and only if `c⁻¹ * σ` belongs to `G_I(A)`. -/
theorem comparison_torsor_closed_subscheme_points (I : HopfIdeal ℚ H)
    (c σ : WithConv (H →ₐ[ℚ] A)) :
    torsorIdeal I c ≤ RingHom.ker (evalPoint σ : A ⊗[ℚ] H →+* A) ↔
      I.toIdeal ≤ RingHom.ker (c⁻¹ * σ).ofConv := by
  rw [torsorIdeal, Ideal.map_le_iff_le_comap]
  have hker : Ideal.comap (leftTranslateComorph c : H →+* A ⊗[ℚ] H)
      (RingHom.ker (evalPoint σ : A ⊗[ℚ] H →+* A)) =
      RingHom.ker (c⁻¹ * σ).ofConv := by
    ext h
    simp only [Ideal.mem_comap, RingHom.mem_ker]
    have heq := AlgHom.congr_fun (evalPoint_comp_leftTranslateComorph c σ) h
    simpa [AlgHom.comp_apply] using congrArg (· = 0) heq
  rw [hker]

/-- **Combined Hodge-Tensor Characterization of the `A`-Valued Points of `torsorIdeal (mtHopfIdeal H B) c`:**
The `A`-valued points of the closed subscheme defined by `torsorIdeal (mtHopfIdeal H B) c` are
precisely the left coset `c · MT(B)(A)` — equivalently, those `σ` mapping every rational `(0, 0)`
Hodge tensor `v` to `c(v)`. -/
theorem mt_torsor_closed_subscheme_points {H : CommHopfAlgCat.{0} ℚ} {ι : Type*}
    (B : ι → BettiHodge H) (c σ : WithConv (H →ₐ[ℚ] A)) :
    torsorIdeal (mtHopfIdeal H B) c ≤ RingHom.ker (evalPoint σ : A ⊗[ℚ] H →+* A) ↔
      ∀ (w : BettiHodge.ZeroWord B) (v : BettiHodge.tensorSpace B w),
        v ∈ BettiHodge.hodgeClasses B w →
          Comodule.endOfPoint (BettiHodge.tensorSpace B w) σ.ofConv (1 ⊗ₜ[ℚ] v) =
            Comodule.endOfPoint (BettiHodge.tensorSpace B w) c.ofConv (1 ⊗ₜ[ℚ] v) :=
  (comparison_torsor_closed_subscheme_points (mtHopfIdeal H B) c σ).trans
    (comparison_torsor_hodge_tensor_cutting B c σ)

end ClosedSubschemeTorsorPoints

/-! ### 4. Functorial Surjection of Comparison Torsors & `A`-Point Vanishing Pullback -/

section FunctorialTorsorSurjection

variable {HV HW : Type} [CommRing HV] [HopfAlgebra ℚ HV] [CommRing HW] [HopfAlgebra ℚ HW]
variable {A : Type} [CommRing A] [Algebra ℚ A]

/-- Group homomorphism `WithConv (HW →ₐ[ℚ] A) →* WithConv (HV →ₐ[ℚ] A)` induced by a bialgebra
homomorphism `φ : HV →ₐc[ℚ] HW`. -/
def pullbackGroupHom (φ : HV →ₐc[ℚ] HW) :
    WithConv (HW →ₐ[ℚ] A) →* WithConv (HV →ₐ[ℚ] A) where
  toFun g := WithConv.toConv (g.ofConv.comp (φ : HV →ₐ[ℚ] HW))
  map_one' := by
    apply WithConv.ofConv_injective
    ext h
    have h1 : (1 : WithConv (HW →ₐ[ℚ] A)).ofConv (φ h) =
        algebraMap ℚ A (Coalgebra.counit (R := ℚ) (φ h)) := by
      rw [AlgHom.convOne_def]
      rfl
    have h2 : (1 : WithConv (HV →ₐ[ℚ] A)).ofConv h =
        algebraMap ℚ A (Coalgebra.counit (R := ℚ) h) := by
      rw [AlgHom.convOne_def]
      rfl
    have hcu : Coalgebra.counit (R := ℚ) (φ h) = Coalgebra.counit (R := ℚ) h :=
      LinearMap.congr_fun φ.counit_comp h
    change (1 : WithConv (HW →ₐ[ℚ] A)).ofConv (φ h) = (1 : WithConv (HV →ₐ[ℚ] A)).ofConv h
    rw [h1, h2, hcu]
  map_mul' f g := by
    apply WithConv.ofConv_injective
    ext h
    have hr := Coalgebra.Repr.arbitrary (R := ℚ) h
    have hrφ : ∑ i ∈ hr.index, φ (hr.left i) ⊗ₜ[ℚ] φ (hr.right i) =
        Coalgebra.comul (R := ℚ) (φ h) := by
      have hco : (TensorProduct.map φ.toLinearMap φ.toLinearMap) (Coalgebra.comul (R := ℚ) h) =
          Coalgebra.comul (R := ℚ) (φ h) := LinearMap.congr_fun φ.map_comp_comul h
      rw [← hco, ← hr.eq, map_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      rfl
    let hr' : Coalgebra.Repr ℚ (φ h) (HV × HV) :=
      { index := hr.index
        left := fun i => φ (hr.left i)
        right := fun i => φ (hr.right i)
        eq := hrφ }
    have hL : (f * g).ofConv (φ h) =
        ∑ i ∈ hr.index, f.ofConv (φ (hr.left i)) * g.ofConv (φ (hr.right i)) :=
      algHom_convMul_repr_apply f g (φ h) hr'
    have hR : (WithConv.toConv (f.ofConv.comp (φ : HV →ₐ[ℚ] HW)) *
          WithConv.toConv (g.ofConv.comp (φ : HV →ₐ[ℚ] HW))).ofConv h =
        ∑ i ∈ hr.index, f.ofConv (φ (hr.left i)) * g.ofConv (φ (hr.right i)) :=
      algHom_convMul_repr_apply (WithConv.toConv (f.ofConv.comp (φ : HV →ₐ[ℚ] HW)))
        (WithConv.toConv (g.ofConv.comp (φ : HV →ₐ[ℚ] HW))) h hr
    change (f * g).ofConv (φ h) = _
    exact hL.trans hR.symm

@[simp]
theorem pullbackGroupHom_apply (φ : HV →ₐc[ℚ] HW) (g : WithConv (HW →ₐ[ℚ] A)) (h : HV) :
    (pullbackGroupHom φ g).ofConv h = g.ofConv (φ h) :=
  rfl

/-- **Functorial Surjection of Comparison Torsors & `A`-Point Vanishing Pullback:**
Let `φ : HV →ₐc[ℚ] HW` be a bialgebra homomorphism inducing `π := pullbackGroupHom φ : G_W(A) →* G_V(A)`,
and let `I_W : HopfIdeal ℚ HW`, `I_V : HopfIdeal ℚ HV` be subgroup Hopf ideals such that `π` is
assumed to map `G_{I_W}(A)` into and onto `G_{I_V}(A)`. Then for every comparison point
`c_W : G_W(A)`:
(1) `π` maps the `A`-valued points of the closed subscheme defined by `torsorIdeal I_W c_W`
    **onto** the `A`-valued points of the closed subscheme defined by `torsorIdeal I_V (π c_W)`;
(2) an element `P ∈ A ⊗[ℚ] HV` vanishes on every `A`-valued point of `torsorIdeal I_V (π c_W)` if
    and only if `(1 ⊗ φ)(P) ∈ A ⊗[ℚ] HW` vanishes on every `A`-valued point of `torsorIdeal I_W c_W`. -/
theorem comparison_torsor_functorial_surjection (φ : HV →ₐc[ℚ] HW)
    (IW : HopfIdeal ℚ HW) (IV : HopfIdeal ℚ HV) (cW : WithConv (HW →ₐ[ℚ] A))
    (hInto : ∀ gW : WithConv (HW →ₐ[ℚ] A),
      IW.toIdeal ≤ RingHom.ker gW.ofConv → IV.toIdeal ≤ RingHom.ker (pullbackGroupHom φ gW).ofConv)
    (hOnto : ∀ gV : WithConv (HV →ₐ[ℚ] A),
      IV.toIdeal ≤ RingHom.ker gV.ofConv →
        ∃ gW : WithConv (HW →ₐ[ℚ] A), IW.toIdeal ≤ RingHom.ker gW.ofConv ∧ pullbackGroupHom φ gW = gV) :
    (∀ σV : WithConv (HV →ₐ[ℚ] A),
      torsorIdeal IV (pullbackGroupHom φ cW) ≤ RingHom.ker (evalPoint σV : A ⊗[ℚ] HV →+* A) ↔
        ∃ σW : WithConv (HW →ₐ[ℚ] A),
          torsorIdeal IW cW ≤ RingHom.ker (evalPoint σW : A ⊗[ℚ] HW →+* A) ∧
          pullbackGroupHom φ σW = σV) ∧
    (∀ P : A ⊗[ℚ] HV,
      (∀ σV : WithConv (HV →ₐ[ℚ] A),
        torsorIdeal IV (pullbackGroupHom φ cW) ≤ RingHom.ker (evalPoint σV : A ⊗[ℚ] HV →+* A) →
          evalPoint σV P = 0) ↔
      (∀ σW : WithConv (HW →ₐ[ℚ] A),
        torsorIdeal IW cW ≤ RingHom.ker (evalPoint σW : A ⊗[ℚ] HW →+* A) →
          evalPoint σW (Algebra.TensorProduct.map (AlgHom.id ℚ A) (φ : HV →ₐ[ℚ] HW) P) = 0)) := by
  have hSurj : ∀ σV : WithConv (HV →ₐ[ℚ] A),
      torsorIdeal IV (pullbackGroupHom φ cW) ≤ RingHom.ker (evalPoint σV : A ⊗[ℚ] HV →+* A) ↔
        ∃ σW : WithConv (HW →ₐ[ℚ] A),
          torsorIdeal IW cW ≤ RingHom.ker (evalPoint σW : A ⊗[ℚ] HW →+* A) ∧
          pullbackGroupHom φ σW = σV := by
    intro σV
    rw [comparison_torsor_closed_subscheme_points]
    constructor
    · intro hmem
      obtain ⟨gW, hgW, hπgW⟩ := hOnto ((pullbackGroupHom φ cW)⁻¹ * σV) hmem
      refine ⟨cW * gW, ?_, ?_⟩
      · rw [comparison_torsor_closed_subscheme_points]
        simpa [mul_assoc] using hgW
      · rw [map_mul, hπgW, mul_inv_cancel_left]
    · rintro ⟨σW, hσW, rfl⟩
      rw [comparison_torsor_closed_subscheme_points] at hσW
      have hmap := hInto (cW⁻¹ * σW) hσW
      simpa [map_mul, map_inv] using hmap
  refine ⟨hSurj, ?_⟩
  intro P
  have hevalMap : ∀ σW : WithConv (HW →ₐ[ℚ] A),
      evalPoint σW (Algebra.TensorProduct.map (AlgHom.id ℚ A) (φ : HV →ₐ[ℚ] HW) P) =
        evalPoint (pullbackGroupHom φ σW) P := by
    intro σW
    induction P using TensorProduct.inductionOn with
    | tmul a h =>
      simp [evalPoint, Algebra.TensorProduct.map_tmul, Algebra.TensorProduct.lift_tmul,
        pullbackGroupHom_apply]
    | add x y ihx ihy => simp [map_add, ihx, ihy]
  constructor
  · intro hV σW hσW
    rw [hevalMap σW]
    exact hV (pullbackGroupHom φ σW) ((hSurj (pullbackGroupHom φ σW)).2 ⟨σW, hσW, rfl⟩)
  · intro hW σV hσV
    obtain ⟨σW, hσW, rfl⟩ := (hSurj σV).1 hσV
    rw [← hevalMap σW]
    exact hW σW hσW

end FunctorialTorsorSurjection

end KZDecDeep.TannakaTorsor
