-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import Mathlib.RingTheory.MvPolynomial.MonomialOrder
public import Mathlib.NumberTheory.MahlerMeasure
public import Mathlib.RingTheory.Ideal.Height
public import Mathlib.Analysis.Complex.Exponential
public import Mathlib.Analysis.Normed.Group.Constructions

import Mathlib.RingTheory.MvPolynomial.Groebner
import Mathlib.RingTheory.Ideal.KrullsHeightTheorem
import Mathlib.RingTheory.MvPolynomial.Ideal
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Analysis.Real.Cardinality
import Mathlib.Algebra.AlgebraicCard
import Mathlib.Tactic.FinCases

/-!
# Bounded recovery of relation ideals without a separation oracle

A supplement to the basis recovery argument of §§7.2–7.3. Given arithmetic
bounds for individual reduced rows, construct a finite search with an explicit
size bound. For a tuple of known relation-ideal height, use successively tighter
coordinate enclosures and an ideal-height test. No lower bound on nonzero
polynomial evaluations is required. This is a mathematical stopping criterion.
-/

@[expose] public section

namespace KZDecRegistry

open MvPolynomial Filter Topology
open scoped NNReal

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


/-- An integer polynomial certificate of degree at most d and Mahler measure
at most M for a coefficient in the chosen embedding. -/
def certified [Algebra K ℂ] (d M : ℕ) (a : K) : Prop :=
  ∃ f : Polynomial ℤ, f ≠ 0 ∧ f.natDegree ≤ d ∧
    (f.map (Int.castRingHom ℂ)).mahlerMeasure ≤ (M : ℝ) ∧
    (f.map (Int.castRingHom ℂ)).IsRoot (algebraMap K ℂ a)

def alphabetBound (d M : ℕ) : ℕ :=
  d * ∏ i : Fin (d + 1), (2 * (d.choose (i : ℕ) * M) + 1)

def poolBound (m D d M : ℕ) : ℕ := (alphabetBound d M + 1) ^ ((D + 1) ^ m)

/-- No dependence on the unknown tuple or its relations. -/
def candidate [Algebra K ℂ] (o : MonomialOrder (Fin m)) (D d M : ℕ)
    (g : MvPolynomial (Fin m) K) : Prop :=
  o.Monic g ∧ g.totalDegree ≤ D ∧ ∀ e ∈ g.support, certified d M (g.coeff e)

def center (sample : Fin m → ℚ × ℚ) (i : Fin m) : ℂ :=
  ((sample i).1 : ℂ) + ((sample i).2 : ℂ) * Complex.I

/-- A bound for the variation per unit distance on the sup-norm ball
of radius R ≥ 1. The product is over all coordinates, including unused ones. -/
noncomputable def lip [Algebra K ℂ] (f : MvPolynomial (Fin m) K) (R : ℝ) : ℝ :=
  ∑ e ∈ f.support, ‖algebraMap K ℂ (f.coeff e)‖ *
    ((∑ i, (e i : ℝ)) * ∏ i, R ^ e i)

/-- A single point evaluation per polynomial at stage n. The first sample
fixes a radius containing all centers and the true tuple. -/
noncomputable def possible [Algebra K ℂ] (pool : Finset (MvPolynomial (Fin m) K))
    (x : ℕ → Fin m → ℚ × ℚ) (n : ℕ) : Finset (MvPolynomial (Fin m) K) :=
  open scoped Classical in
  pool.filter fun f =>
    ‖aeval (center (x n)) f‖ ≤ lip f (‖center (x 0)‖ + 2) * (1 / ((n : ℝ)+1))

/-- Keep exactly the minimal heads with standard tails among the survivors. -/
noncomputable def selectRows (o : MonomialOrder (Fin m))
    (S : Finset (MvPolynomial (Fin m) K)) : Finset (MvPolynomial (Fin m) K) :=
  open scoped Classical in
  S.filter fun g => ∀ h ∈ S, ¬ o.degree h < o.degree g ∧
    ∀ d ∈ g.support, d ≠ o.degree g → ¬ o.degree h ≤ d

noncomputable def generated (S : Finset (MvPolynomial (Fin m) K)) : Ideal (MvPolynomial (Fin m) K) :=
  Ideal.span (S : Set (MvPolynomial (Fin m) K))

/-- Input bounds on individual reduced rows and the exact codimension h. -/
def admissible (K : Type) [Field K] [Algebra K ℂ] (o : MonomialOrder (Fin m)) (D d M h : ℕ)
    (p : Fin m → ℂ) : Prop :=
  let I := RingHom.ker (aeval p : MvPolynomial (Fin m) K →ₐ[K] ℂ)
  I.height = h ∧ ∀ g, reducedRow o I g →
    g.totalDegree ≤ D ∧ ∀ e ∈ g.support, certified d M (g.coeff e)

private theorem alphabet_size [Algebra K ℂ] (d M : ℕ) :
    {a : K | certified d M a}.Finite ∧ {a : K | certified d M a}.ncard ≤ alphabetBound d M := by
  classical
  let F := (Polynomial.finite_mahlerMeasure_le d (M : ℝ≥0)).toFinset
  let roots (f : Polynomial ℤ) := (f.map (Int.castRingHom ℂ)).roots.toFinset
  let A := F.biUnion roots
  have hm : Set.MapsTo (algebraMap K ℂ) {a : K | certified d M a} (A : Set ℂ) := by
    rintro a ⟨f,hf,hd,hM,ha⟩
    refine Finset.mem_biUnion.mpr ⟨f, ?_, ?_⟩
    · simpa only [F, Set.Finite.mem_toFinset, Set.mem_ofPred_eq, NNReal.coe_natCast] using
        And.intro hd hM
    · apply Multiset.mem_toFinset.mpr
      exact (Polynomial.mem_roots (Polynomial.map_ne_zero_iff
        (Int.castRingHom ℂ).injective_int |>.mpr hf)).mpr ha
  have hinj := (algebraMap K ℂ).injective.injOn (s := {a : K | certified d M a})
  refine ⟨Set.Finite.of_injOn hm hinj A.finite_toSet, ?_⟩
  refine (Set.ncard_le_ncard_of_injOn _ hm hinj A.finite_toSet).trans ?_
  rw [Set.ncard_coe_finset]
  refine (Finset.card_biUnion_le_card_mul F roots d ?_).trans ?_
  · intro f hf
    have hd : f.natDegree ≤ d := by
      unfold F at hf
      rw [Set.Finite.mem_toFinset] at hf
      exact hf.1
    exact (Multiset.toFinset_card_le _).trans
      ((Polynomial.card_roots' _).trans (Polynomial.natDegree_map_le.trans hd))
  · rw [mul_comm]
    apply Nat.mul_le_mul_left
    have bound := Polynomial.card_mahlerMeasure_le_prod d (M : ℝ≥0)
    rw [Set.ncard_eq_toFinset_card _ (Polynomial.finite_mahlerMeasure_le d (M : ℝ≥0))] at bound
    change F.card ≤ _ at bound
    simpa only [← Nat.cast_mul, Nat.floor_natCast] using bound

private theorem search_space [Algebra K ℂ] (o : MonomialOrder (Fin m)) (D d M : ℕ) :
    ∃ pool : Finset (MvPolynomial (Fin m) K),
      (∀ g, g ∈ pool ↔ candidate o D d M g) ∧ pool.card ≤ poolBound m D d M := by
  classical
  let A := {a : K | certified d M a}
  obtain ⟨hA, hcard⟩ := alphabet_size (K := K) d M
  let B := insert (0 : K) A
  let : Fintype B := (hA.insert 0).fintype
  let S := {g : MvPolynomial (Fin m) K | candidate o D d M g}
  let exponent (i : Fin m → Fin (D+1)) : Fin m →₀ ℕ :=
    Finsupp.equivFunOnFinite.symm (fun j => (i j : ℕ))
  have mem (g : S) (e : Fin m →₀ ℕ) : g.val.coeff e ∈ B := by
    by_cases he : e ∈ g.val.support
    · exact Or.inr (g.property.2.2 e he)
    · exact Or.inl (notMem_support_iff.mp he)
  let table (g : S) (i : Fin m → Fin (D+1)) : B := ⟨_, mem g (exponent i)⟩
  have inj : Function.Injective table := by
    intro g h he
    apply Subtype.ext
    ext e
    by_cases small : ∀ i, e i ≤ D
    · let j : Fin m → Fin (D+1) := fun i => ⟨e i, Nat.lt_succ_of_le (small i)⟩
      have hj : exponent j = e := by ext; rfl
      exact hj ▸ (show g.val.coeff (exponent j) = h.val.coeff (exponent j) from
        congrArg Subtype.val (congrFun he j))
    · have van (f : S) : f.val.coeff e = 0 := by
        apply notMem_support_iff.mp
        exact fun hs => small (fun i => (le_degreeOf_of_mem_support i hs).trans
          ((degreeOf_le_totalDegree _ _).trans f.property.2.1))
      exact (van g).trans (van h).symm
  let : Fintype S := Fintype.ofInjective table inj
  refine ⟨(Set.toFinite S).toFinset, fun g => Set.Finite.mem_toFinset _, ?_⟩
  have hb : Fintype.card B ≤ alphabetBound d M + 1 := by
    rw [← Nat.card_eq_fintype_card, Nat.card_coe_set_eq]
    exact (Set.ncard_insert_le _ _).trans (Nat.add_le_add_right hcard 1)
  rw [← Set.ncard_eq_toFinset_card S (Set.toFinite S), ← Nat.card_coe_set_eq, Nat.card_eq_fintype_card]
  refine (Fintype.card_le_of_injective table inj).trans ?_
  rw [Fintype.card_fun, Fintype.card_fun, Fintype.card_fin, Fintype.card_fin]
  exact Nat.pow_le_pow_left hb _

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


private theorem ambient_le (o : MonomialOrder (Fin m)) (I : Ideal (MvPolynomial (Fin m) K))
    (S : Finset (MvPolynomial (Fin m) K))
    (incl : ∀ g, reducedRow o I g → g ∈ S) : I ≤ generated S := by
  classical
  let G := S.filter (reducedRow o I)
  have hG : ∀ g, g ∈ G ↔ reducedRow o I g := fun g =>
    Finset.mem_filter.trans ⟨And.right, fun h => ⟨incl g h, h⟩⟩
  exact (basis_of_rows hG).1.ge.trans
    (Ideal.span_mono (fun _ hx => (Finset.mem_filter.mp (show _ ∈ G from hx)).1))

private theorem select_correct (o : MonomialOrder (Fin m)) (I : Ideal (MvPolynomial (Fin m) K))
    (S : Finset (MvPolynomial (Fin m) K)) (monic : ∀ g ∈ S, o.Monic g)
    (incl : ∀ g, reducedRow o I g → g ∈ S) (valid : ∀ g ∈ S, g ∈ I) :
    ∀ G, reducedBasis o I G ↔ G = selectRows o S := by
  classical
  have hR : ∀ g, g ∈ selectRows o S ↔ reducedRow o I g := by
    intro g
    rw [selectRows, Finset.mem_filter]
    constructor
    · rintro ⟨hg, tests⟩
      refine ⟨valid g hg, monic g hg, ?_, ?_⟩
      · intro f hf hn hlt
        obtain ⟨b, hb, hle⟩ := row_divides (o := o) hf hn
        exact (tests b (incl b hb)).1 (lt_of_le_of_lt hle hlt)
      · intro e he hne f hf hn hle
        obtain ⟨b, hb, hdiv⟩ := row_divides (o := o) hf hn
        exact (tests b (incl b hb)).2 e he hne (hdiv.trans hle)
    · intro hg
      refine ⟨incl g hg, fun h hh => ?_⟩
      have hn := (monic h hh).ne_zero
      exact ⟨hg.2.2.1 h (valid h hh) hn, fun e he he' => hg.2.2.2 e he he' h (valid h hh) hn⟩
  intro G
  constructor
  · intro hb
    exact Finset.ext fun g => (rows_of_basis hb g).trans (hR g).symm
  · rintro rfl
    exact basis_of_rows hR


private theorem mul_diff {a b u v : ℂ} {A B s t δ : ℝ}
    (ha : ‖a‖ ≤ A) (hv : ‖v‖ ≤ B)
    (h1 : ‖a-b‖ ≤ s * A * δ) (h2 : ‖u-v‖ ≤ t * B * δ) :
    ‖a*u-b*v‖ ≤ (s+t) * (A*B) * δ := by
  have hA := (norm_nonneg _).trans ha
  calc
    _ = ‖a * (u-v) + (a-b)*v‖ := by congr 1; ring
    _ ≤ ‖a * (u-v)‖ + ‖(a-b)*v‖ := norm_add_le _ _
    _ ≤ A * (t * B * δ) + (s * A * δ) * B := by
      rw [norm_mul, norm_mul]
      exact add_le_add (mul_le_mul ha h2 (norm_nonneg _) hA)
        (mul_le_mul h1 hv (norm_nonneg _) ((norm_nonneg _).trans h1))
    _ = _ := by ring

private theorem monomial_diff (p q : Fin m → ℂ) (R δ : ℝ) (hR : 1 ≤ R)
    (hp : ‖p‖ ≤ R) (hq : ‖q‖ ≤ R) (hd : dist p q ≤ δ)
    (e : Fin m →₀ ℕ) (s : Finset (Fin m)) :
    ‖(∏ i ∈ s, p i ^ e i) - ∏ i ∈ s, q i ^ e i‖ ≤
      (∑ i ∈ s, (e i : ℝ)) * (∏ i ∈ s, R ^ e i) * δ := by
  have hp' (i) := (norm_le_pi_norm p i).trans hp
  have hq' (i) := (norm_le_pi_norm q i).trans hq
  have bound (i) (n : ℕ) : ‖p i ^ n - q i ^ n‖ ≤ (n : ℝ) * R ^ n * δ := by
    induction n with
    | zero => simp
    | succ n ih =>
      rw [pow_succ, pow_succ, pow_succ, Nat.cast_succ]
      refine mul_diff ?_ (hq' i) ih ?_
      · rw [norm_pow]
        exact pow_le_pow_left₀ (norm_nonneg _) (hp' i) _
      · rw [one_mul, ← dist_eq_norm]
        exact ((dist_le_pi_dist p q i).trans hd).trans
          (le_mul_of_one_le_left ((dist_nonneg).trans hd) hR)
  induction s using Finset.induction_on with
  | empty => simp
  | @insert i s hi ih =>
    rw [Finset.prod_insert hi, Finset.prod_insert hi, Finset.sum_insert hi, Finset.prod_insert hi]
    apply mul_diff _ _ (bound i _) ih
    · rw [norm_pow]
      exact pow_le_pow_left₀ (norm_nonneg _) (hp' i) _
    · rw [norm_prod]
      apply Finset.prod_le_prod₀ (fun _ _ => norm_nonneg _)
      intro j _
      rw [norm_pow]
      exact pow_le_pow_left₀ (norm_nonneg _) (hq' j) _

private theorem eval_error [Algebra K ℂ] (p : Fin m → ℂ)
    (x : ℕ → Fin m → ℚ × ℚ) (hx : ∀ n, dist p (center (x n)) ≤ 1 / ((n : ℝ)+1))
    (f : MvPolynomial (Fin m) K) (n : ℕ) :
    ‖aeval p f - aeval (center (x n)) f‖ ≤ lip f (‖center (x 0)‖ + 2) * (1 / ((n : ℝ)+1)) := by
  let R := ‖center (x 0)‖ + 2
  have hp : ‖p‖ ≤ ‖center (x 0)‖ + 1 := by
    have he := norm_sub_norm_le p (center (x 0))
    rw [← dist_eq_norm] at he
    have h0 := hx 0
    norm_num at h0
    linarith
  have hq : ‖center (x n)‖ ≤ R := by
    have he := norm_sub_norm_le (center (x n)) p
    rw [← dist_eq_norm, dist_comm] at he
    have hn : 1 / ((n : ℝ) + 1) ≤ 1 := by
      rw [div_le_iff₀ (by positivity)]
      simp
    unfold R
    linarith [hx n]
  rw [aeval_def, aeval_def, eval₂_eq', eval₂_eq', lip, Finset.sum_mul, ← Finset.sum_sub_distrib]
  apply (norm_sum_le _ _).trans
  apply Finset.sum_le_sum
  intro e _
  rw [← mul_sub, norm_mul, mul_assoc]
  exact mul_le_mul_of_nonneg_left
    (monomial_diff p (center (x n)) R _ (by unfold R; linarith [norm_nonneg (center (x 0))])
      (by unfold R; linarith) hq (hx n) e Finset.univ) (norm_nonneg _)

private theorem final_screen [Algebra K ℂ] (p : Fin m → ℂ)
    (x : ℕ → Fin m → ℚ × ℚ) (hx : ∀ n, dist p (center (x n)) ≤ 1 / ((n : ℝ)+1))
    (pool : Finset (MvPolynomial (Fin m) K)) :
    ∀ᶠ n in atTop, ∀ f ∈ possible pool x n, aeval p f = 0 := by
  classical
  have hs : ∀ᶠ n in atTop, ∀ f ∈ pool, f ∈ possible pool x n → aeval p f = 0 := by
    apply (eventually_all_finset pool).mpr
    intro f _
    by_cases hf : aeval p f = 0
    · exact Eventually.of_forall fun _ _ => hf
    let L := lip f (‖center (x 0)‖ + 2)
    have ht : Tendsto (fun n : ℕ => L * (1 / ((n : ℝ)+1))) atTop (𝓝 0) := by
      simpa only [mul_zero] using (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).const_mul L
    filter_upwards [ht.eventually_lt_const (half_pos (norm_pos_iff.mpr hf))] with n hn
    intro hm
    have hl := (Finset.mem_filter.mp hm).2
    have hu := (norm_sub_norm_le _ _).trans (eval_error p x hx f n)
    unfold L at hn
    linarith
  filter_upwards [hs] with n hn
  exact fun f hf => hn f (Finset.mem_filter.mp hf).1 hf

private theorem tiny (N : ℕ) :
    ∃ t : ℝ, 0 < t ∧ t < 1 / ((N : ℝ) + 1) ∧ Transcendental ℚ (t : ℂ) := by
  by_contra! h
  have hc := (Algebraic.countable ℚ ℂ).preimage Complex.ofReal_injective
  have hs : Set.Ioo (0 : ℝ) (1 / ((N : ℝ)+1)) ⊆
      Complex.ofReal ⁻¹' {z : ℂ | IsAlgebraic ℚ z} := by
    exact fun x hx => by simpa [Transcendental] using h x hx.1 hx.2
  exact (not_le.mpr (by positivity : (0 : ℝ) < 1 / ((N : ℝ)+1)))
    (Cardinal.Real.Ioo_countable_iff.mp (hc.mono hs))

private theorem cert_one : certified 1 1 (1 : ℚ) := by
  refine ⟨Polynomial.X - Polynomial.C 1, Polynomial.X_sub_C_ne_zero (1 : ℤ), ?_, ?_, ?_⟩
  · rw [Polynomial.natDegree_X_sub_C]
  · simpa using (Polynomial.mahlerMeasure_X_sub_C (1 : ℂ)).le
  · simp [Polynomial.IsRoot]

private theorem variable_candidate (o : MonomialOrder (Fin 2)) (i : Fin 2) :
    candidate o 1 1 1 (X i : MvPolynomial (Fin 2) ℚ) := by
  refine ⟨MonomialOrder.monic_X,(totalDegree_X i).le, ?_⟩
  intro e he
  have h := mem_support_iff.mp he
  rw [coeff_X] at h ⊢
  split <;> first | exact cert_one | simp_all

private theorem axis_kernel {i j : Fin 2} (hij : i ≠ j) {t : ℂ}
    (ht : Transcendental ℚ t) :
    RingHom.ker (aeval (Pi.single i t : Fin 2 → ℂ) : MvPolynomial (Fin 2) ℚ →ₐ[ℚ] ℂ) =
      Ideal.span {X j} := by
  let P : Fin 2 → ℂ := Pi.single i t
  let J := Ideal.span ({X j} : Set (MvPolynomial (Fin 2) ℚ))
  have dec (f : MvPolynomial (Fin 2) ℚ) :
      ∃ q : Polynomial ℚ, aeval P f = Polynomial.aeval t q ∧
        f - Polynomial.aeval (X i) q ∈ J := by
    induction f using MvPolynomial.induction_on with
    | C a => exact ⟨Polynomial.C a, by simp, by simp⟩
    | add f g hf hg =>
      obtain ⟨p,hp,fp⟩ := hf
      obtain ⟨q,hq,gq⟩ := hg
      refine ⟨p+q, by rw [map_add, hp, hq, map_add], ?_⟩
      rw [map_add, add_sub_add_comm]
      exact J.add_mem fp gq
    | mul_X f l hf =>
      obtain ⟨p,hp,fp⟩ := hf
      by_cases hl : l = i
      · subst l
        refine ⟨p * Polynomial.X, by simp [hp, P], ?_⟩
        rw [map_mul, Polynomial.aeval_X, ← sub_mul]
        exact Ideal.mul_mem_right _ _ fp
      · have hv : l = j := by revert hl hij; fin_cases l <;> fin_cases i <;> fin_cases j <;> decide
        subst l
        refine ⟨0, by simp [P, Pi.single_eq_of_ne hij.symm], ?_⟩
        rw [map_zero, sub_zero]
        exact J.mul_mem_left _ (Ideal.subset_span (Set.mem_singleton _))
  apply le_antisymm
  · intro f hf
    obtain ⟨p,hp,fp⟩ := dec f
    have hz : Polynomial.aeval t p = 0 := hp.symm.trans (RingHom.mem_ker.mp hf)
    have he : p = 0 := by by_contra hn; exact ht ⟨p,hn,hz⟩
    rw [he,map_zero,sub_zero] at fp
    exact fp
  · rw [Ideal.span_singleton_le_iff_mem, RingHom.mem_ker, aeval_X]
    simp [Pi.single_eq_of_ne hij.symm]

private theorem axis_basis (o : MonomialOrder (Fin 2)) (j : Fin 2) :
    reducedBasis o (Ideal.span {X j}) ({X j} : Finset (MvPolynomial (Fin 2) ℚ)) := by
  refine ⟨by simp, ?_, ?_⟩
  · intro f hf hn
    obtain ⟨q,rfl⟩ := Ideal.mem_span_singleton.mp hf
    refine ⟨X j, Finset.mem_singleton_self _, ?_⟩
    rw [MonomialOrder.degree_mul (X_ne_zero j) (right_ne_zero_of_mul hn)]
    exact le_self_add
  · intro f hf
    obtain rfl := Finset.mem_singleton.mp hf
    exact ⟨MonomialOrder.monic_X, fun g hg h => (h (Finset.mem_singleton.mp hg)).elim⟩

private theorem axis_height (j : Fin 2) :
    (Ideal.span ({X j} : Set (MvPolynomial (Fin 2) ℚ))).height = 1 := by
  refine Ideal.height_span_singleton_eq_one_of_mem_nonZeroDivisors
    (mem_nonZeroDivisors_of_ne_zero (X_ne_zero _)) ?_
  intro h
  have hu := h.map (aeval (fun _ => (0 : ℚ)))
  simp at hu

private theorem samples (i : Fin 2) {N : ℕ} {t : ℝ} (ht : 0 < t)
    (hu : t < 1 / ((N : ℝ)+1)) :
    ∃ x : ℕ → Fin 2 → ℚ × ℚ, (∀ n ≤ N, x n = 0) ∧
      ∀ n, dist (Pi.single i (t : ℂ)) (center (x n)) ≤ 1 / ((n : ℝ)+1) := by
  have app (n : ℕ) : ∃ a : ℚ, (n ≤ N → a = 0) ∧ |t - (a : ℝ)| ≤ 1 / ((n : ℝ)+1) := by
    by_cases hn : n ≤ N
    · refine ⟨0, fun _ => rfl, ?_⟩
      rw [Rat.cast_zero, sub_zero, abs_of_pos ht]
      exact hu.le.trans (one_div_le_one_div_of_le (by positivity)
        (add_le_add_left (by exact_mod_cast hn) _))
    · obtain ⟨a,ha,hb⟩ := exists_rat_btwn
        (show t - 1 / ((n : ℝ)+1) < t from sub_lt_self _ (by positivity))
      exact ⟨a, fun he => (hn he).elim, by rw [abs_of_pos (sub_pos.mpr hb)]; linarith⟩
  choose a ha hb using app
  refine ⟨fun n j => (if j = i then a n else 0, 0), ?_, ?_⟩
  · intro n hn
    funext j
    simp [ha n hn]
  · intro n
    apply (dist_pi_le_iff (by positivity)).mpr
    intro j
    by_cases hj : j = i
    · subst j
      simp only [center, Pi.single_eq_same, ite_true, Rat.cast_zero, zero_mul, add_zero,
        dist_eq_norm, ← Complex.ofReal_ratCast, ← Complex.ofReal_sub, Complex.norm_real,
        Real.norm_eq_abs]
      exact hb n
    · simp [center, hj]
      positivity

private theorem axis_input (o : MonomialOrder (Fin 2)) {i j : Fin 2} (hij : i ≠ j)
    {t : ℂ} (ht : Transcendental ℚ t) :
    admissible ℚ o 1 1 1 1 (Pi.single i t) := by
  unfold admissible
  rw [axis_kernel hij ht]
  refine ⟨by simpa using axis_height j, ?_⟩
  intro g hg
  obtain rfl := Finset.mem_singleton.mp ((rows_of_basis (axis_basis o j) g).mpr hg)
  exact (variable_candidate o j).2

private theorem delay (o : MonomialOrder (Fin 2)) {i j : Fin 2} (hij : i ≠ j)
    {t : ℂ} (ht : Transcendental ℚ t)
    (pool : Finset (MvPolynomial (Fin 2) ℚ)) (hpool : ∀ g, g ∈ pool ↔ candidate o 1 1 1 g)
    (x : ℕ → Fin 2 → ℚ × ℚ) (n : ℕ) (hx : x n = 0) :
    1 < (generated (possible pool x n)).height := by
  let I := RingHom.ker (aeval (Pi.single i t : Fin 2 → ℂ) : MvPolynomial (Fin 2) ℚ →ₐ[ℚ] ℂ)
  have prime : I.IsPrime := RingHom.ker_isPrime _
  have keep (l : Fin 2) : (X l : MvPolynomial (Fin 2) ℚ) ∈ generated (possible pool x n) := by
    apply Ideal.subset_span
    change X l ∈ possible pool x n
    apply Finset.mem_filter.mpr
    refine ⟨(hpool _).mpr (variable_candidate o l), ?_⟩
    rw [aeval_X, hx]
    have cz : center (0 : Fin 2 → ℚ × ℚ) l = 0 := by simp [center]
    rw [cz, norm_zero]
    apply mul_nonneg _ (by positivity)
    exact Finset.sum_nonneg fun _ _ => by positivity
  have hlt : I < generated (possible pool x n) := by
    refine lt_iff_le_not_ge.mpr ⟨?_, ?_⟩
    · unfold I
      rw [axis_kernel hij ht, Ideal.span_singleton_le_iff_mem]
      exact keep j
    · intro he
      have hzero : aeval (Pi.single i t : Fin 2 → ℂ) (X i : MvPolynomial (Fin 2) ℚ) = 0 :=
        he (keep i)
      exact ht.ne_zero (by simpa using hzero)
  have hheight : I.height = 1 := by unfold I; rw [axis_kernel hij ht, axis_height]
  exact hheight ▸ (Ideal.height_strict_mono_of_isPrime hlt)
end Relations

/-- Uniform finite search, sound stopping, eventual success and unbounded delay.
For any field acting on ℂ, assume bounds D, d, M on the degrees and coefficient
certificates of individual reduced rows, and the exact height h of the evaluation
kernel. At stage n a rational complex tuple approximates the unknown tuple within
1/(n+1) in the sup metric. A point evaluation with a variation bound selects the
survivors. The height test succeeds exactly when they generate the true kernel,
and then the finite divisibility filter returns its unique reduced Gröbner basis.
Even for two variables over ℚ and all four bounds equal to one, two different
kernels can have identical sample prefixes and arbitrarily late success. -/
theorem bounded_relation_recovery :
    (∀ (m : ℕ) (K : Type) [Field K] [Algebra K ℂ] (o : MonomialOrder (Fin m)) (D d M : ℕ),
      ∃ pool : Finset (MvPolynomial (Fin m) K),
        (∀ g, g ∈ pool ↔ candidate o D d M g) ∧ pool.card ≤ poolBound m D d M ∧
        ∀ (p : Fin m → ℂ) (h : ℕ), admissible K o D d M h p →
          ∀ x : ℕ → Fin m → ℚ × ℚ, (∀ n, dist p (center (x n)) ≤ 1 / ((n : ℝ)+1)) →
            let S := fun n => possible pool x n
            (∃ N : ℕ, ∀ n ≥ N, (generated (S n)).height ≤ h) ∧
            ∀ n : ℕ,
              ((generated (S n)).height ≤ h ↔ generated (S n) = RingHom.ker (aeval p)) ∧
              ((generated (S n)).height ≤ h →
                ∀ G : Finset (MvPolynomial (Fin m) K),
                  reducedBasis o (RingHom.ker (aeval p)) G ↔ G = selectRows o (S n))) ∧
    (∀ (o : MonomialOrder (Fin 2)) (N : ℕ),
      ∃ (p q : Fin 2 → ℂ) (x y : ℕ → Fin 2 → ℚ × ℚ),
        admissible ℚ o 1 1 1 1 p ∧ admissible ℚ o 1 1 1 1 q ∧
        RingHom.ker (aeval p : MvPolynomial (Fin 2) ℚ →ₐ[ℚ] ℂ) ≠ RingHom.ker (aeval q) ∧
        (∀ n, dist p (center (x n)) ≤ 1 / ((n : ℝ)+1)) ∧
        (∀ n, dist q (center (y n)) ≤ 1 / ((n : ℝ)+1)) ∧
        (∀ n ≤ N, x n = y n) ∧
        ∀ pool : Finset (MvPolynomial (Fin 2) ℚ), (∀ g, g ∈ pool ↔ candidate o 1 1 1 g) →
          ∀ n ≤ N, 1 < (generated (possible pool x n)).height ∧
                    1 < (generated (possible pool y n)).height) := by
  constructor
  · intro m K _ _ o D d M
    classical
    obtain ⟨pool,hpool,hcard⟩ := search_space (K := K) o D d M
    refine ⟨pool,hpool,hcard,?_⟩
    intro p h hdata x hx S
    obtain ⟨hh,hr⟩ := hdata
    let I := RingHom.ker (aeval p : MvPolynomial (Fin m) K →ₐ[K] ℂ)
    have hprime : I.IsPrime := RingHom.ker_isPrime _
    have inc (n) (g) (hg : reducedRow o I g) : g ∈ S n :=
      by
        have hz : aeval p g = 0 := hg.1
        exact Finset.mem_filter.mpr ⟨(hpool g).mpr ⟨hg.2.1,hr g hg⟩,
          by simpa only [hz, zero_sub, norm_neg] using eval_error p x hx g n⟩
    have sub (n) : I ≤ generated (S n) := ambient_le o I _ (inc n)
    have hit (n) : (generated (S n)).height ≤ h ↔ generated (S n) = I := by
      change I.height = _ at hh
      rw [← hh]
      exact ⟨fun hle => (I.eq_of_le_of_height_le (sub n) hle).symm, fun he => by rw [he]⟩
    constructor
    · obtain ⟨N,hN⟩ := eventually_atTop.1 (final_screen p x hx pool)
      refine ⟨N, fun n hn => (hit n).mpr (le_antisymm (Ideal.span_le.mpr ?_) (sub n))⟩
      exact fun f hf => hN n hn f hf
    · refine fun n => ⟨hit n, fun hstop => select_correct o I _ ?_ (inc n) ?_⟩
      · exact fun g hg => ((hpool g).mp (Finset.mem_filter.mp hg).1).1
      · intro g hg
        rw [← (hit n).mp hstop]
        exact Ideal.subset_span hg
  · intro o N
    obtain ⟨t,ht,hu,htr⟩ := tiny N
    obtain ⟨x,hx,hpx⟩ := samples 0 ht hu
    obtain ⟨y,hy,hqy⟩ := samples 1 ht hu
    have h01 : (0 : Fin 2) ≠ 1 := zero_ne_one
    refine ⟨_,_,x,y,axis_input o h01 htr,axis_input o h01.symm htr,
      ?_, hpx, hqy, fun n hn => (hx n hn).trans (hy n hn).symm, ?_⟩
    · intro he
      have hm : (X 0 : MvPolynomial (Fin 2) ℚ) ∈
          RingHom.ker (aeval (Pi.single 0 (t : ℂ) : Fin 2 → ℂ)) := by
        rw [he, RingHom.mem_ker, aeval_X]
        simp
      rw [RingHom.mem_ker, aeval_X, Pi.single_eq_same] at hm
      exact htr.ne_zero hm
    · intro pool hpool n hn
      exact ⟨delay o h01 htr pool hpool x n (hx n hn),
        delay o h01.symm htr pool hpool y n (hy n hn)⟩

end KZDecRegistry
