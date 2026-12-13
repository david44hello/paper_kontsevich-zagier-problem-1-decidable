-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import TauCeti.Algebra.Homology.OrderedCech
public import TauCeti.Geometry.Hodge.Mixed.Basic
public import TauCeti.Geometry.Hodge.Mixed.DeligneSplitting
public import TauCeti.Geometry.Hodge.Mixed.Strictness
public import TauCeti.Geometry.Hodge.Mixed.Substructure
public import TauCeti.Geometry.Hodge.Mixed.Quotient
public import TauCeti.Geometry.Hodge.Tate.Basic
public import TauCeti.Geometry.Hodge.Tate.Twist
public import TauCeti.Geometry.Hodge.InducedPolarization
public import TauCeti.Geometry.Hodge.Orthogonal
public import TauCeti.Geometry.Hodge.Semisimple
public import Mathlib.Algebra.BigOperators.Ring.Finset

/-!
# Ordered Čech Complexes, Mixed Hodge Strictness & Polarized Splitting via `TauCeti`

This module formalizes chain-level ordered Čech projector identities, mixed Hodge filtration
strictness and interval transport, Tate `ℚ(1)` Hodge data, and polarized Hodge-structure orthogonal
splitting directly on `TauCeti`'s `OrderedCech` and `Geometry.Hodge` libraries:

1. **Chain-level Ordered Čech Complex & Natural Suspension Projector (`orderedCech_suspension_projector`):**
   For any finite cover `ι` and functor `F : (Finset ι)ᵒᵖ ⥤ C` into a preadditive category with
   coproducts, `F.orderedCechComplex` vanishes strictly above `Fintype.card ι`, augments to `F(∅)`
   with `d₁ ≫ ε = 0`, and any family of commuting idempotent natural endomorphisms `τ : Fin c → (F ⟶ F)`
   induces an idempotent chain-map projector `e = ∏ (1 - τ_j)` on `F.orderedCechComplex` that
   annihilates every `orderedCechComplexMap (τ i)` on both sides and commutes with augmentation
   (chain-level diagram result; does not construct a cohomological comparison or spectral-sequence
   degeneration).
2. **Mixed Hodge Strictness and Subquotient Hodge-Index Transport (`mhs_strictness_bundle`,
   `mhs_subquotient_hodge_interval`, `mhs_quotient_hodge_interval`):**
   Every morphism of `TauCeti` `MixedHodgeStructure`s is strictly compatible with `W_k`, `W_k ⊗ ℂ`,
   and `F^p`, and transports Deligne bigrading index intervals `p ∈ [a, b]` across injections,
   surjections, subquotients, and `IsSubstructure` quotients.
3. **Concrete Tate Structure `ℚ(1)` & Joint Hodge-Index Interval (`tate_one_hodge_data`,
   `joint_pg_hodge_index_interval`):**
   `TauCeti.Hodge.tate 1` is polarizable of weight `-2` with unique nonzero Hodge piece at `p = -1`;
   combining it with numerical effective-index bounds `0 ≤ p ≤ relDim α` places every index in
   `[-1, Finset.univ.sup relDim]`.
4. **Polarized Hodge-Structure Orthogonal Complement, Exact Induced Polarization & Canonical
   Quotient Bijection (`polarized_hodge_orthogonal_splitting`, `polarized_hodge_semisimple_biproduct`):**
   For any polarized `HodgeStructure` `(hs, P)` and nested rational Hodge substructures `I_p ≤ K_p`,
   `I_p^⊥` is a genuine `RationalHodgeSubstructure`, `C := K_p ⊓ I_p^⊥` carries the exact induced
   polarization `(C.inducedPolarization P).Qint = C.inducedForm P` and
   `(C.inducedPolarization P).Q = P.Q.restrict (rationalToComplexSubmodule hℚ hℂ C.WQ)`,
   `I_p ⊓ C = ⊥` and `I_p ⊔ C = K_p` in `RationalHodgeSubstructure hℚ hs` (over `ℚ` and `ℂ`),
   and the canonical composition `C.WQ ↪ K_p.WQ ↠ K_p.WQ ⧸ I_p.WQ.comap K_p.WQ.subtype` is
   bijective (rational linear quotient isomorphism; does not assert a Hodge isomorphism of quotient
   objects).
-/

@[expose] public section

open CategoryTheory Limits Opposite TauCeti TauCeti.Hodge
open scoped BigOperators

namespace KZDecDeep.MixedHodgeCech

/-! ### 1. Section 3 Ordered Čech Complex & Natural Suspension Projector -/

section OrderedCechProjector

variable {C : Type*} [Category C] [Preadditive C] [HasCoproducts C]
variable {ι : Type*} [LinearOrder ι]

/-- Noncommutative ordered product of `𝟙 F - τ_j` in the preadditive endomorphism hom-set `F ⟶ F`. -/
noncomputable def endSuspensionProjector {F : (Finset ι)ᵒᵖ ⥤ C} :
    ∀ {c : ℕ}, (Fin c → (F ⟶ F)) → (F ⟶ F)
  | 0, _ => 𝟙 F
  | _ + 1, τ => (𝟙 F - τ 0) ≫ endSuspensionProjector (fun j => τ j.succ)

omit [HasCoproducts C] [LinearOrder ι] in
private lemma endSuspensionProjector_commute {F : (Finset ι)ᵒᵖ ⥤ C} :
    ∀ {c : ℕ} (τ : Fin c → (F ⟶ F)) (x : F ⟶ F),
      (∀ j, τ j ≫ x = x ≫ τ j) →
      endSuspensionProjector τ ≫ x = x ≫ endSuspensionProjector τ
  | 0, _, x, _ => by simp [endSuspensionProjector]
  | _ + 1, τ, x, hx => by
    have ih := endSuspensionProjector_commute (fun j => τ j.succ) x (fun j => hx j.succ)
    change ((𝟙 F - τ 0) ≫ endSuspensionProjector (fun j => τ j.succ)) ≫ x =
      x ≫ ((𝟙 F - τ 0) ≫ endSuspensionProjector (fun j => τ j.succ))
    rw [Category.assoc, ih, ← Category.assoc, ← Category.assoc]
    congr 1
    simp [Preadditive.sub_comp, Preadditive.comp_sub, hx 0]

omit [HasCoproducts C] [LinearOrder ι] in
private lemma endSuspensionProjector_comp_eq_zero {F : (Finset ι)ᵒᵖ ⥤ C} :
    ∀ {c : ℕ} (τ : Fin c → (F ⟶ F)),
      (∀ j, τ j ≫ τ j = τ j) → (∀ i j, τ i ≫ τ j = τ j ≫ τ i) →
      ∀ i : Fin c, endSuspensionProjector τ ≫ τ i = 0
  | 0, _, _, _, i => Fin.elim0 i
  | _ + 1, τ, hidem, hcomm, i => by
    refine Fin.cases ?_ ?_ i
    · have hc := endSuspensionProjector_commute (fun j => τ j.succ) (τ 0) (fun j => hcomm j.succ 0)
      change ((𝟙 F - τ 0) ≫ endSuspensionProjector (fun j => τ j.succ)) ≫ τ 0 = 0
      rw [Category.assoc, hc, ← Category.assoc]
      have h0 : (𝟙 F - τ 0) ≫ τ 0 = 0 := by
        rw [Preadditive.sub_comp, Category.id_comp, hidem 0, sub_self]
      rw [h0, Limits.zero_comp]
    · intro j
      change ((𝟙 F - τ 0) ≫ endSuspensionProjector (fun k => τ k.succ)) ≫ τ j.succ = 0
      rw [Category.assoc,
        endSuspensionProjector_comp_eq_zero (fun k => τ k.succ)
          (fun k => hidem k.succ) (fun a b => hcomm a.succ b.succ) j,
        Limits.comp_zero]

omit [HasCoproducts C] [LinearOrder ι] in
private lemma endSuspensionProjector_idem {F : (Finset ι)ᵒᵖ ⥤ C} :
    ∀ {c : ℕ} (τ : Fin c → (F ⟶ F)),
      (∀ j, τ j ≫ τ j = τ j) → (∀ i j, τ i ≫ τ j = τ j ≫ τ i) →
      endSuspensionProjector τ ≫ endSuspensionProjector τ = endSuspensionProjector τ
  | 0, _, _, _ => by simp [endSuspensionProjector]
  | _ + 1, τ, hidem, hcomm => by
    let e' := endSuspensionProjector (fun j => τ j.succ)
    have h1 : (𝟙 F - τ 0) ≫ (𝟙 F - τ 0) = 𝟙 F - τ 0 := by
      rw [Preadditive.comp_sub, Category.comp_id, Preadditive.sub_comp, Category.id_comp,
        hidem 0, sub_self, sub_zero]
    have h2 : e' ≫ e' = e' :=
      endSuspensionProjector_idem (fun j => τ j.succ)
        (fun j => hidem j.succ) (fun a b => hcomm a.succ b.succ)
    have hc : e' ≫ (𝟙 F - τ 0) = (𝟙 F - τ 0) ≫ e' := by
      have hc0 := endSuspensionProjector_commute (fun j => τ j.succ) (τ 0) (fun j => hcomm j.succ 0)
      rw [Preadditive.comp_sub, Preadditive.sub_comp, Category.comp_id, Category.id_comp, hc0]
    change ((𝟙 F - τ 0) ≫ e') ≫ ((𝟙 F - τ 0) ≫ e') = (𝟙 F - τ 0) ≫ e'
    calc
      ((𝟙 F - τ 0) ≫ e') ≫ ((𝟙 F - τ 0) ≫ e')
        = (𝟙 F - τ 0) ≫ (e' ≫ (𝟙 F - τ 0)) ≫ e' := by simp only [Category.assoc]
      _ = (𝟙 F - τ 0) ≫ ((𝟙 F - τ 0) ≫ e') ≫ e' := by rw [hc]
      _ = ((𝟙 F - τ 0) ≫ (𝟙 F - τ 0)) ≫ (e' ≫ e') := by simp only [Category.assoc]
      _ = (𝟙 F - τ 0) ≫ e' := by rw [h1, h2]

/-- **Section 3 Ordered Čech Complex Vanishing, Augmentation & Natural Suspension Projector:**
For any finite cover `ι` (`[Fintype ι]`), functor `F : (Finset ι)ᵒᵖ ⥤ C`, and commuting idempotent
natural endomorphisms `τ : Fin c → (F ⟶ F)`, the induced chain map
`P := NatTrans.orderedCechComplexMap (endSuspensionProjector τ)` on `F.orderedCechComplex`:
(1) lives on a complex vanishing strictly in all degrees `p ≥ Fintype.card ι`;
(2) satisfies `d₁ ≫ ε = 0` for the augmentation `ε : X 0 ⟶ F(∅)`;
(3) is an idempotent chain-map projector (`P ≫ P = P`);
(4) annihilates every `NatTrans.orderedCechComplexMap (τ i)` on both sides;
(5) commutes with the ordered Čech augmentation to `F(∅)`. -/
theorem orderedCech_suspension_projector [Fintype ι] (F : (Finset ι)ᵒᵖ ⥤ C)
    {c : ℕ} (τ : Fin c → (F ⟶ F))
    (hidem : ∀ j, τ j ≫ τ j = τ j) (hcomm : ∀ i j, τ i ≫ τ j = τ j ≫ τ i) :
    let e : F ⟶ F := endSuspensionProjector τ
    let P : F.orderedCechComplex ⟶ F.orderedCechComplex := NatTrans.orderedCechComplexMap e
    (∀ p : ℕ, Fintype.card ι ≤ p → IsZero (F.orderedCechComplex.X p)) ∧
    (F.orderedCechComplex.d 1 0 ≫ F.orderedCechAugmentation = 0) ∧
    (P ≫ P = P) ∧
    (∀ i : Fin c, NatTrans.orderedCechComplexMap (τ i) ≫ P = 0 ∧
      P ≫ NatTrans.orderedCechComplexMap (τ i) = 0) ∧
    (P.f 0 ≫ F.orderedCechAugmentation = F.orderedCechAugmentation ≫ e.app (op ∅)) := by
  intro e P
  have he_idem : e ≫ e = e := endSuspensionProjector_idem τ hidem hcomm
  have he_annR : ∀ i, e ≫ τ i = 0 := endSuspensionProjector_comp_eq_zero τ hidem hcomm
  have he_annL : ∀ i, τ i ≫ e = 0 := fun i => by
    rw [← endSuspensionProjector_commute τ (τ i) (fun j => hcomm j i), he_annR i]
  have hzeroMap : NatTrans.orderedCechComplexMap (0 : F ⟶ F) = 0 := by
    ext p s
    simp
  refine ⟨fun p hp => F.isZero_orderedCechComplex_X hp,
    F.orderedCechComplex_d_comp_orderedCechAugmentation, ?_, ?_, ?_⟩
  · change NatTrans.orderedCechComplexMap e ≫ NatTrans.orderedCechComplexMap e =
      NatTrans.orderedCechComplexMap e
    rw [← NatTrans.orderedCechComplexMap_comp, he_idem]
  · intro i
    constructor
    · rw [← NatTrans.orderedCechComplexMap_comp, he_annL i]
      exact hzeroMap
    · rw [← NatTrans.orderedCechComplexMap_comp, he_annR i]
      exact hzeroMap
  · exact NatTrans.orderedCechComplexMap_f_zero_comp_orderedCechAugmentation e

end OrderedCechProjector

/-! ### 2. Proposition 3.1 & 4.3 — Mixed Hodge Strictness & Subquotient Hodge-Index Intervals -/

section MixedHodgeStrictness

variable {Vℤ Vℚ Vℂ V'ℤ V'ℚ V'ℂ V''ℤ V''ℚ V''ℂ : Type*}
variable [AddCommGroup Vℤ] [AddCommGroup Vℚ] [Module ℚ Vℚ] [AddCommGroup Vℂ] [Module ℂ Vℂ]
variable [AddCommGroup V'ℤ] [AddCommGroup V'ℚ] [Module ℚ V'ℚ] [AddCommGroup V'ℂ] [Module ℂ V'ℂ]
variable [AddCommGroup V''ℤ] [AddCommGroup V''ℚ] [Module ℚ V''ℚ] [AddCommGroup V''ℂ] [Module ℂ V''ℂ]
variable {ιℚ : Vℤ →ₗ[ℤ] Vℚ} {ιℂ : Vℤ →ₗ[ℤ] Vℂ}
variable {ι'ℚ : V'ℤ →ₗ[ℤ] V'ℚ} {ι'ℂ : V'ℤ →ₗ[ℤ] V'ℂ}
variable {ι''ℚ : V''ℤ →ₗ[ℤ] V''ℚ} {ι''ℂ : V''ℤ →ₗ[ℤ] V''ℂ}
variable {hℚ : IsBaseChange ℚ ιℚ} {hℂ : IsBaseChange ℂ ιℂ}
variable {h'ℚ : IsBaseChange ℚ ι'ℚ} {h'ℂ : IsBaseChange ℂ ι'ℂ}
variable {h''ℚ : IsBaseChange ℚ ι''ℚ} {h''ℂ : IsBaseChange ℂ ι''ℂ}

/-- All nontrivial Deligne bigrading pieces `I^{p,q}` of a `MixedHodgeStructure` have Hodge
index `p ∈ [a, b]`. -/
def MHSHodgeIndicesIn (mhs : MixedHodgeStructure hℚ hℂ) (a b : ℤ) : Prop :=
  ∀ p q : ℤ, mhs.deligneSplitting p q ≠ ⊥ → a ≤ p ∧ p ≤ b

/-- **Strictness Bundle (`TauCeti.Hodge.Mixed.Strictness`):**
Every morphism `f : M₁.Hom M₂` of `TauCeti` `MixedHodgeStructure`s has mixed Hodge substructures
`ker f` and `range f`, and is strictly compatible with `W_k` (over `ℚ` and `ℂ`), `F^p`, and every
individual Deligne bigrading piece `I^{p,q}`. -/
theorem mhs_strictness_bundle
    {M₁ : MixedHodgeStructure hℚ hℂ} {M₂ : MixedHodgeStructure h'ℚ h'ℂ}
    (f : M₁.Hom M₂) :
    M₁.IsSubstructure (LinearMap.ker f.toRatLinearMap) ∧
    M₂.IsSubstructure (LinearMap.range f.toRatLinearMap) ∧
    (∀ k : ℤ, LinearMap.range f.toRatLinearMap ⊓ M₂.WQ k = (M₁.WQ k).map f.toRatLinearMap) ∧
    (∀ k : ℤ, LinearMap.range f.toLinearMap ⊓ M₂.WC k = (M₁.WC k).map f.toLinearMap) ∧
    (∀ p : ℤ, LinearMap.range f.toLinearMap ⊓ M₂.F p = (M₁.F p).map f.toLinearMap) ∧
    (∀ p q : ℤ, LinearMap.range f.toLinearMap ⊓ M₂.deligneSplitting p q =
      (M₁.deligneSplitting p q).map f.toLinearMap) := by
  refine ⟨f.isSubstructure_ker, f.isSubstructure_range,
    f.range_inf_WQ_eq_map_WQ, f.range_inf_WC_eq_map_WC, f.range_inf_F_eq_map_F, ?_⟩
  intro p q
  have h := f.range_inf_iSup_deligneSplittingFamily_eq_map_iSup (fun pq => pq = (p, q))
  simpa [MixedHodgeStructure.deligneSplittingFamily_apply] using h

/-- **Proposition 3.1 / 4.3 Surjective Preservation of Mixed Hodge Intervals:**
If `f : M₁.Hom M₂` is surjective on `ℂ` (equivalently on `ℚ`), then every Deligne bigrading piece
`I^{p,q}(M₂)` is the exact image of `I^{p,q}(M₁)`, so `MHSHodgeIndicesIn M₁ a b` transfers to `M₂`. -/
theorem mhs_hodge_interval_of_surjective
    {M₁ : MixedHodgeStructure hℚ hℂ} {M₂ : MixedHodgeStructure h'ℚ h'ℂ}
    (f : M₁.Hom M₂) (hsurj : Function.Surjective f.toLinearMap)
    {a b : ℤ} (hM₁ : MHSHodgeIndicesIn M₁ a b) :
    MHSHodgeIndicesIn M₂ a b := by
  intro p q hne
  have hstrict := (mhs_strictness_bundle f).2.2.2.2.2 p q
  have hrange : LinearMap.range f.toLinearMap = ⊤ := LinearMap.range_eq_top.mpr hsurj
  rw [hrange, top_inf_eq] at hstrict
  apply hM₁ p q
  intro hbot
  apply hne
  rw [hstrict, hbot, Submodule.map_bot]

/-- **Proposition 3.1 / 4.3 Injective Preservation of Mixed Hodge Intervals:**
If `f : M₁.Hom M₂` is injective on `ℂ`, then `MHSHodgeIndicesIn M₂ a b` transfers to `M₁`. -/
theorem mhs_hodge_interval_of_injective
    {M₁ : MixedHodgeStructure hℚ hℂ} {M₂ : MixedHodgeStructure h'ℚ h'ℂ}
    (f : M₁.Hom M₂) (hinj : Function.Injective f.toLinearMap)
    {a b : ℤ} (hM₂ : MHSHodgeIndicesIn M₂ a b) :
    MHSHodgeIndicesIn M₁ a b := by
  intro p q hne
  apply hM₂ p q
  intro hbot
  apply hne
  rw [eq_bot_iff]
  intro x hx
  have hfx : f.toLinearMap x ∈ M₂.deligneSplitting p q := f.map_mem_deligneSplitting p q hx
  rw [hbot, Submodule.mem_bot] at hfx
  exact hinj (hfx.trans (map_zero f.toLinearMap).symm)

/-- **Proposition 3.1 Mixed Hodge Subquotient Interval Theorem:**
If `H` is realized as a `MixedHodgeStructure` subquotient of `M` (`U ↪ M` injective, `U ↠ H`
surjective), then any Hodge-index interval `[a, b]` bounding `M` also bounds `H`. -/
theorem mhs_subquotient_hodge_interval
    {M : MixedHodgeStructure hℚ hℂ} {U : MixedHodgeStructure h'ℚ h'ℂ}
    {H : MixedHodgeStructure h''ℚ h''ℂ}
    (ιM : U.Hom M) (qH : U.Hom H)
    (hinj : Function.Injective ιM.toLinearMap)
    (hsurj : Function.Surjective qH.toLinearMap)
    {a b : ℤ} (hM : MHSHodgeIndicesIn M a b) :
    MHSHodgeIndicesIn H a b :=
  mhs_hodge_interval_of_surjective qH hsurj (mhs_hodge_interval_of_injective ιM hinj hM)

/-- **Quotient Mixed Hodge Structure Interval Preservation:**
For any `MixedHodgeStructure.IsSubstructure` `U ≤ M`, the canonical `TauCeti` quotient
`hU.quotient` inherits `MHSHodgeIndicesIn M a b`. -/
theorem mhs_quotient_hodge_interval
    {M : MixedHodgeStructure hℚ hℂ} {U : Submodule ℚ Vℚ}
    (hU : M.IsSubstructure U) {a b : ℤ} (hM : MHSHodgeIndicesIn M a b) :
    MHSHodgeIndicesIn hU.quotient a b := by
  intro p q hne
  apply hM p q
  intro hbot
  apply hne
  rw [hU.quotient_deligneSplitting p q, hbot, Submodule.map_bot]

end MixedHodgeStrictness

/-! ### 3. Proposition 4.3 Concrete Tate Structure `ℚ(1)` & Joint PG Generator Interval -/

section TateAndPGInterval

/-- **Concrete `ℚ(1)` Tate Structure in `TauCeti.Hodge` (Proposition 4.3):**
`TauCeti.Hodge.tate 1` is polarizable, has Hodge weight `-2`, has Hodge number `1` at `p = -1`,
and `0` at every `p ≠ -1`. -/
theorem tate_one_hodge_data :
    IsPolarizable isBaseChange_tateLatticeMap (tate 1) ∧
    (tateHodgeType 1).weight = -2 ∧
    (tate 1).hodgeNumber (-1) = 1 ∧
    (∀ p : ℤ, p ≠ -1 → (tate 1).hodgeNumber p = 0) := by
  refine ⟨isPolarizable_tate 1, ?_, ?_, ?_⟩
  · simp [tateHodgeType_weight]
  · simp [tate_hodgeNumber]
  · intro p hp
    simp [tate_hodgeNumber, hp]

/-- **Proposition 4.3 Joint PG Generator Hodge-Index Interval with Actual `ℚ(1)`:**
Combining `TauCeti.Hodge.tate 1` (Hodge index `-1`) with a finite family of effective pure Hodge
indices `0 ≤ p ≤ relDim α` places every Hodge index in the computable interval
`[-1, Finset.univ.sup relDim]`. -/
theorem joint_pg_hodge_index_interval {k : ℕ} (relDim : Fin k → ℕ) :
    let maxDim : ℕ := Finset.univ.sup relDim
    (∀ p : ℤ, (tate 1).hodgeNumber p ≠ 0 → (-1 : ℤ) ≤ p ∧ p ≤ (maxDim : ℤ)) ∧
    (∀ (α : Fin k) (p : ℤ), 0 ≤ p → p ≤ (relDim α : ℤ) → (-1 : ℤ) ≤ p ∧ p ≤ (maxDim : ℤ)) := by
  intro maxDim
  constructor
  · intro p hp
    have hpeq : p = -1 := by
      by_contra hne
      exact hp ((tate_one_hodge_data.2.2.2 p) hne)
    subst hpeq
    exact ⟨le_rfl, by omega⟩
  · intro α p hp0 hple
    have hle : relDim α ≤ maxDim := Finset.le_sup (f := relDim) (Finset.mem_univ α)
    exact ⟨by omega, le_trans hple (Int.ofNat_le.mpr hle)⟩

end TateAndPGInterval

/-! ### 4. Lemma 4.2(4) & Section 4.3 — Polarized Hodge-Structure Orthogonal Splitting -/

section PolarizedSplitting

variable {Vℤ Vℚ Vℂ : Type*}
variable [AddCommGroup Vℤ] [AddCommGroup Vℚ] [Module ℚ Vℚ] [AddCommGroup Vℂ] [Module ℂ Vℂ]
variable {ιℚ : Vℤ →ₗ[ℤ] Vℚ} {ιℂ : Vℤ →ₗ[ℤ] Vℂ}
variable {hℚ : IsBaseChange ℚ ιℚ} {hℂ : IsBaseChange ℂ ιℂ}

/-- **Lemma 4.2(4) Polarized Hodge-Structure Orthogonal Complement, Exact Induced Polarization &
Canonical Quotient Bijection:**
For any pure polarized `TauCeti` `HodgeStructure` `(hs, P)` and any nested rational Hodge
substructures `I_p ≤ K_p` (`RationalHodgeSubstructure hℚ hs`):
(1) `I_p^⊥ := RationalHodgeSubstructure.orthogonal P I_p` is a genuine `RationalHodgeSubstructure`
    complementary to `I_p` in the lattice of rational Hodge substructures (and over `ℚ` and `ℂ`);
(2) `C := K_p ⊓ I_p^⊥` carries the exact induced polarization `C.inducedPolarization P` satisfying
    `(C.inducedPolarization P).Qint = C.inducedForm P` and
    `(C.inducedPolarization P).Q = P.Q.restrict (rationalToComplexSubmodule hℚ hℂ C.WQ)`;
(3) `I_p ⊓ C = ⊥` and `I_p ⊔ C = K_p` in `RationalHodgeSubstructure hℚ hs` (and over `ℚ` and `ℂ`);
(4) The canonical rational linear map `C.WQ ↪ K_p.WQ ↠ K_p.WQ ⧸ I_p.WQ.comap K_p.WQ.subtype`
    is bijective. -/
theorem polarized_hodge_orthogonal_splitting [Module.Finite ℚ Vℚ] {n : ℤ} {hs : HodgeStructure hℂ n}
    (P : Polarization hℂ hs) (I_p K_p : RationalHodgeSubstructure hℚ hs)
    (hIK : I_p ≤ K_p) :
    let I_orth : RationalHodgeSubstructure hℚ hs := RationalHodgeSubstructure.orthogonal P I_p
    let C : RationalHodgeSubstructure hℚ hs := K_p ⊓ I_orth
    let hCK : C.WQ ≤ K_p.WQ := by
      change (K_p ⊓ I_orth).WQ ≤ K_p.WQ
      rw [RationalHodgeSubstructure.inf_WQ]
      exact inf_le_left
    IsCompl I_p I_orth ∧
    (C.inducedPolarization P).Qint = C.inducedForm P ∧
    (C.inducedPolarization P).Q = P.Q.restrict (rationalToComplexSubmodule hℚ hℂ C.WQ) ∧
    I_p ⊓ C = ⊥ ∧
    I_p ⊔ C = K_p ∧
    (I_p.WQ ⊓ C.WQ = ⊥ ∧ I_p.WQ ⊔ C.WQ = K_p.WQ) ∧
    (I_p.WC ⊓ C.WC = ⊥ ∧ I_p.WC ⊔ C.WC = K_p.WC) ∧
    Function.Bijective
      ((I_p.WQ.comap K_p.WQ.subtype).mkQ.comp (Submodule.inclusion hCK)) := by
  intro I_orth C hCK
  have hCompl : IsCompl I_p I_orth := RationalHodgeSubstructure.isCompl_orthogonal P I_p
  have hComplQ : IsCompl I_p.WQ I_orth.WQ := RationalHodgeSubstructure.isCompl_WQ_orthogonal_WQ P I_p
  have hComplC : IsCompl I_p.WC I_orth.WC := RationalHodgeSubstructure.isCompl_WC_orthogonal_WC P I_p
  have hIKQ : I_p.WQ ≤ K_p.WQ := RationalHodgeSubstructure.le_def.1 hIK
  have hIKC : I_p.WC ≤ K_p.WC := by
    rw [RationalHodgeSubstructure.WC_def, RationalHodgeSubstructure.WC_def]
    exact rationalToComplexSubmodule_mono hℚ hℂ hIKQ
  have hInfQ : I_p.WQ ⊓ C.WQ = ⊥ := by
    change I_p.WQ ⊓ (K_p ⊓ I_orth).WQ = ⊥
    rw [RationalHodgeSubstructure.inf_WQ, ← inf_assoc, inf_eq_left.2 hIKQ, hComplQ.inf_eq_bot]
  have hSupQ : I_p.WQ ⊔ C.WQ = K_p.WQ := by
    change I_p.WQ ⊔ (K_p ⊓ I_orth).WQ = K_p.WQ
    rw [RationalHodgeSubstructure.inf_WQ, inf_comm K_p.WQ I_orth.WQ,
      ← sup_inf_assoc_of_le I_orth.WQ hIKQ, hComplQ.sup_eq_top, top_inf_eq]
  have hInfC : I_p.WC ⊓ C.WC = ⊥ := by
    change I_p.WC ⊓ (K_p ⊓ I_orth).WC = ⊥
    rw [RationalHodgeSubstructure.inf_WC, ← inf_assoc, inf_eq_left.2 hIKC, hComplC.inf_eq_bot]
  have hSupC : I_p.WC ⊔ C.WC = K_p.WC := by
    change I_p.WC ⊔ (K_p ⊓ I_orth).WC = K_p.WC
    rw [RationalHodgeSubstructure.inf_WC, inf_comm K_p.WC I_orth.WC,
      ← sup_inf_assoc_of_le I_orth.WC hIKC, hComplC.sup_eq_top, top_inf_eq]
  have hInf : I_p ⊓ C = ⊥ := by
    apply RationalHodgeSubstructure.ext
    rw [RationalHodgeSubstructure.inf_WQ, RationalHodgeSubstructure.bot_WQ]
    exact hInfQ
  have hSup : I_p ⊔ C = K_p := by
    apply RationalHodgeSubstructure.ext
    rw [RationalHodgeSubstructure.sup_WQ]
    exact hSupQ
  refine ⟨hCompl, C.inducedPolarization_Qint P, C.inducedPolarization_Q P,
    hInf, hSup, ⟨hInfQ, hSupQ⟩, ⟨hInfC, hSupC⟩, ?_⟩
  let ιCK : C.WQ →ₗ[ℚ] K_p.WQ := Submodule.inclusion hCK
  constructor
  · rw [← LinearMap.ker_eq_bot, eq_bot_iff]
    intro x hx
    rw [LinearMap.mem_ker] at hx
    have hmemI : (x : Vℚ) ∈ I_p.WQ := by
      have hq : ιCK x ∈ I_p.WQ.comap K_p.WQ.subtype :=
        (Submodule.Quotient.mk_eq_zero _).1 hx
      exact hq
    have hboth : (x : Vℚ) ∈ I_p.WQ ⊓ C.WQ := ⟨hmemI, x.2⟩
    rw [hInfQ, Submodule.mem_bot] at hboth
    exact Subtype.ext hboth
  · intro q
    obtain ⟨y, rfl⟩ := Submodule.Quotient.mk_surjective _ q
    have hy : (y : Vℚ) ∈ I_p.WQ ⊔ C.WQ := hSupQ.symm ▸ y.2
    obtain ⟨u, hu, w, hw, huw⟩ := Submodule.mem_sup.1 hy
    refine ⟨⟨w, hw⟩, ?_⟩
    change Submodule.Quotient.mk (ιCK ⟨w, hw⟩) = Submodule.Quotient.mk y
    rw [Submodule.Quotient.eq]
    change (w - (y : Vℚ)) ∈ I_p.WQ
    have heq : w - (y : Vℚ) = -u := by
      rw [← huw]
      abel
    rw [heq]
    exact I_p.WQ.neg_mem hu

/-- **Semisimple Decomposition of Polarizable Pure Hodge Structures (`TauCeti.Hodge.Semisimple`):**
Every polarizable pure rational Hodge structure of weight `n` is isomorphic in
`PolarizableHodgeStructureCat n` to a finite biproduct of simple polarizable Hodge structures. -/
theorem polarized_hodge_semisimple_biproduct {n : ℤ}
    (X : PolarizableHodgeStructureCat n) :
    ∃ s : Finset (RationalHodgeSubstructure X.isBaseChangeRat X.hs),
      (∀ U ∈ s, Simple (X.ofSubstructure U)) ∧
      Nonempty ((⨁ fun U : s => X.ofSubstructure U.1) ≅ X) :=
  PolarizableHodgeStructureCat.exists_iso_biproduct_simple X

end PolarizedSplitting

end KZDecDeep.MixedHodgeCech
