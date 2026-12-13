-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import TauCeti.RingTheory.Nullstellensatz
public import TauCeti.Order.Northcott.Basic
public import TauCeti.Algebra.Polynomial.Sturm.Tarski
public import TauCeti.FieldTheory.IsRealClosed.Real
public import Mathlib.Algebra.MvPolynomial.Basic
public import Mathlib.Algebra.MvPolynomial.CommRing
public import Mathlib.Algebra.Polynomial.AlgebraMap
public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.RingTheory.Localization.Away.Basic
import Mathlib.RingTheory.Localization.Ideal
import Mathlib.Analysis.Complex.Polynomial.Basic

/-!
# Nullstellensatz, Northcott Finiteness, and Sturm–Tarski Bridges

Formalizes three mathematical layers over `TauCeti`:
- **Northcott finiteness** (`TauCeti.Order.Northcott.Basic`): explicit cardinality bounds and
  noncomputable finite carriers for integer polynomials of bounded degree and coefficient
  magnitude, their union of roots in a characteristic-zero field, and the unfiltered pool of
  multivariate candidate polynomials of bounded total degree with coefficients in `{0}` together
  with that root pool (prior to primitive, irreducible, monic, or common-field filtering).
- **Hilbert Nullstellensatz bridges** (`TauCeti.RingTheory.Nullstellensatz`): weak consistency
  over an algebraically closed extension, contraction/elimination-ideal consistency and
  fiber-lift soundness, and strong Nullstellensatz radical recovery via Rabinowitsch.
- **Sturm–Tarski root isolation and sign certification** (`TauCeti.Algebra.Polynomial.Sturm.Tarski`):
  exact root counting, zero-root closed-interval sign constancy, unique-root isolation, and
  certified polynomial sign evaluation at an isolated real algebraic root under explicit
  nonvanishing endpoint guards.
-/

@[expose] public section

namespace KZDecDeep.NullstellensatzNorthcott

open Polynomial MvPolynomial

/-! ## Part 1: Northcott Finiteness and Explicit Cardinality Bounds -/

/-- Combined degree-and-height Northcott measure on `ℤ[X]`. -/
def intPolyHeight (P : ℤ[X]) : ℕ :=
  max P.natDegree (P.support.sup fun k => (P.coeff k).natAbs)

/-- Integer polynomials with degree at most `d₀` and all coefficients of absolute value at most `M`. -/
def boundedIntPolys (d₀ M : ℕ) : Set ℤ[X] :=
  {P : ℤ[X] | P.natDegree ≤ d₀ ∧ ∀ k, (P.coeff k).natAbs ≤ M}

private def intPolyToCoeffVec (d₀ : ℕ) (P : ℤ[X]) : Fin (d₀ + 1) → ℤ :=
  fun i => P.coeff i.val

private def coeffBox (d₀ M : ℕ) : Finset (Fin (d₀ + 1) → ℤ) :=
  Fintype.piFinset fun _ : Fin (d₀ + 1) => Finset.Icc (-(M : ℤ)) (M : ℤ)

private theorem card_coeffBox (d₀ M : ℕ) :
    (coeffBox d₀ M).card = (2 * M + 1) ^ (d₀ + 1) := by
  rw [coeffBox, Fintype.card_piFinset]
  have hIcc : (Finset.Icc (-(M : ℤ)) (M : ℤ)).card = 2 * M + 1 := by
    rw [Int.card_Icc]
    omega
  simp [hIcc]

private theorem intPolyToCoeffVec_mapsTo (d₀ M : ℕ) :
    Set.MapsTo (intPolyToCoeffVec d₀) (boundedIntPolys d₀ M) (coeffBox d₀ M : Set _) := by
  intro P hP
  simp only [Finset.mem_coe, coeffBox, Fintype.mem_piFinset, Finset.mem_Icc, intPolyToCoeffVec]
  intro i
  have hi := hP.2 i.val
  constructor <;> omega

private theorem intPolyToCoeffVec_injOn (d₀ M : ℕ) :
    Set.InjOn (intPolyToCoeffVec d₀) (boundedIntPolys d₀ M) := by
  intro P hP Q hQ hEq
  ext k
  by_cases hk : k ≤ d₀
  · exact congrFun hEq ⟨k, Nat.lt_succ_of_le hk⟩
  · have hPk : P.coeff k = 0 := Polynomial.coeff_eq_zero_of_natDegree_lt (lt_of_le_of_lt hP.1 (by omega))
    have hQk : Q.coeff k = 0 := Polynomial.coeff_eq_zero_of_natDegree_lt (lt_of_le_of_lt hQ.1 (by omega))
    rw [hPk, hQk]

private theorem boundedIntPolys_finite_aux (d₀ M : ℕ) : (boundedIntPolys d₀ M).Finite :=
  ((coeffBox d₀ M).finite_toSet.subset
    (Set.image_subset_iff.mpr (intPolyToCoeffVec_mapsTo d₀ M))).of_finite_image
    (intPolyToCoeffVec_injOn d₀ M)

/-- `intPolyHeight` satisfies the `Northcott` property. -/
instance northcott_intPolyHeight : Northcott intPolyHeight := by
  refine ⟨fun B => (boundedIntPolys_finite_aux B B).subset ?_⟩
  intro P hP
  simp only [Set.mem_ofPred_eq, intPolyHeight, max_le_iff] at hP
  refine ⟨hP.1, fun k => ?_⟩
  by_cases hk : k ∈ P.support
  · exact le_trans (Finset.le_sup (f := fun j => (P.coeff j).natAbs) hk) hP.2
  · rw [Polynomial.notMem_support_iff.mp hk]
    simp

/-- Noncomputable finite carrier of `boundedIntPolys d₀ M` carved from `TauCeti.normLE intPolyHeight`. -/
noncomputable def boundedIntPolysFinset (d₀ M : ℕ) : Finset ℤ[X] :=
  (TauCeti.normLE intPolyHeight ((max d₀ M : ℕ) : ℝ)).filter
    (fun P => P.natDegree ≤ d₀ ∧ ∀ k ∈ P.support, (P.coeff k).natAbs ≤ M)

/-- **Northcott finiteness for bounded integer polynomials:**
`boundedIntPolys d₀ M` is finite, coincides with the noncomputable finite carrier
`boundedIntPolysFinset d₀ M`, and has cardinality at most `(2 * M + 1) ^ (d₀ + 1)`. -/
theorem t2_01_northcott_boundedIntPolys (d₀ M : ℕ) :
    (boundedIntPolys d₀ M).Finite ∧
      (∀ P : ℤ[X], P ∈ boundedIntPolysFinset d₀ M ↔ P ∈ boundedIntPolys d₀ M) ∧
      (boundedIntPolysFinset d₀ M).card ≤ (2 * M + 1) ^ (d₀ + 1) := by
  have hmem : ∀ P : ℤ[X], P ∈ boundedIntPolysFinset d₀ M ↔ P ∈ boundedIntPolys d₀ M := by
    intro P
    simp only [boundedIntPolysFinset, Finset.mem_filter, TauCeti.mem_normLE_natCast,
      boundedIntPolys, Set.mem_ofPred_eq]
    constructor
    · rintro ⟨_, hdeg, hsupp⟩
      refine ⟨hdeg, fun k => ?_⟩
      by_cases hk : k ∈ P.support
      · exact hsupp k hk
      · rw [Polynomial.notMem_support_iff.mp hk]
        simp
    · rintro ⟨hdeg, hcoeff⟩
      refine ⟨?_, hdeg, fun k _ => hcoeff k⟩
      simp only [intPolyHeight, max_le_iff]
      refine ⟨le_trans hdeg (le_max_left d₀ M), Finset.sup_le fun k _ =>
        le_trans (hcoeff k) (le_max_right d₀ M)⟩
  refine ⟨boundedIntPolys_finite_aux d₀ M, hmem, ?_⟩
  rw [← card_coeffBox d₀ M]
  refine Finset.card_le_card_of_injOn (intPolyToCoeffVec d₀) ?_ ?_
  · intro P hP
    exact intPolyToCoeffVec_mapsTo d₀ M ((hmem P).mp hP)
  · intro P hP Q hQ hEq
    exact intPolyToCoeffVec_injOn d₀ M ((hmem P).mp hP) ((hmem Q).mp hQ) hEq

/-- Union of roots in `K` of nonzero integer polynomials with degree `≤ d₀` and height `≤ M`. -/
def boundedAlgRoots (K : Type*) [Field K] (d₀ M : ℕ) : Set K :=
  {α : K | ∃ P : ℤ[X], P ≠ 0 ∧ P ∈ boundedIntPolys d₀ M ∧ Polynomial.aeval α P = 0}

/-- Noncomputable finite carrier of `boundedAlgRoots K d₀ M` as the union of root finsets over
nonzero polynomials in `boundedIntPolysFinset d₀ M`. -/
noncomputable def boundedAlgRootsFinset (K : Type*) [Field K] [DecidableEq K] (d₀ M : ℕ) :
    Finset K :=
  ((boundedIntPolysFinset d₀ M).filter (fun P => P ≠ 0)).biUnion
    (fun P => (P.map (Int.castRingHom K)).roots.toFinset)

/-- **Northcott finiteness for the union of bounded algebraic roots:**
In any field `K` of characteristic `0`, the union of roots `boundedAlgRoots K d₀ M` is finite,
coincides with `boundedAlgRootsFinset K d₀ M`, and has cardinality at most
`d₀ * (2 * M + 1) ^ (d₀ + 1)`. -/
theorem t2_02_boundedAlgRoots_finite (K : Type*) [Field K] [CharZero K] [DecidableEq K]
    (d₀ M : ℕ) :
    (boundedAlgRoots K d₀ M).Finite ∧
      (∀ α : K, α ∈ boundedAlgRootsFinset K d₀ M ↔ α ∈ boundedAlgRoots K d₀ M) ∧
      (boundedAlgRootsFinset K d₀ M).card ≤ d₀ * (2 * M + 1) ^ (d₀ + 1) := by
  have h1 := t2_01_northcott_boundedIntPolys d₀ M
  have hmem : ∀ α : K, α ∈ boundedAlgRootsFinset K d₀ M ↔ α ∈ boundedAlgRoots K d₀ M := by
    intro α
    simp only [boundedAlgRootsFinset, Finset.mem_biUnion, Finset.mem_filter,
      Multiset.mem_toFinset, boundedAlgRoots, Set.mem_ofPred_eq]
    constructor
    · rintro ⟨P, ⟨hPmem, hPne⟩, hroot⟩
      have hmapne : P.map (Int.castRingHom K) ≠ 0 := by
        intro hzero
        exact hPne ((Polynomial.map_eq_zero_iff Int.cast_injective).mp hzero)
      have hIsRoot : (P.map (Int.castRingHom K)).IsRoot α :=
        (Polynomial.mem_roots hmapne).mp hroot
      refine ⟨P, hPne, (h1.2.1 P).mp hPmem, ?_⟩
      simpa [Polynomial.aeval_def, Polynomial.IsRoot, Polynomial.eval_map] using hIsRoot
    · rintro ⟨P, hPne, hPbd, haeval⟩
      have hmapne : P.map (Int.castRingHom K) ≠ 0 := by
        intro hzero
        exact hPne ((Polynomial.map_eq_zero_iff Int.cast_injective).mp hzero)
      refine ⟨P, ⟨(h1.2.1 P).mpr hPbd, hPne⟩, (Polynomial.mem_roots hmapne).mpr ?_⟩
      simpa [Polynomial.aeval_def, Polynomial.IsRoot, Polynomial.eval_map] using haeval
  have hfin : (boundedAlgRoots K d₀ M).Finite := by
    have hset : boundedAlgRoots K d₀ M = (boundedAlgRootsFinset K d₀ M : Set K) := by
      ext α
      exact (hmem α).symm
    rw [hset]
    exact (boundedAlgRootsFinset K d₀ M).finite_toSet
  refine ⟨hfin, hmem, ?_⟩
  calc
    (boundedAlgRootsFinset K d₀ M).card
      ≤ ∑ P ∈ (boundedIntPolysFinset d₀ M).filter (fun P => P ≠ 0),
          ((P.map (Int.castRingHom K)).roots.toFinset).card := Finset.card_biUnion_le
    _ ≤ ∑ _P ∈ (boundedIntPolysFinset d₀ M).filter (fun P => P ≠ 0), d₀ := by
        refine Finset.sum_le_sum fun P hP => ?_
        have hPbd : P ∈ boundedIntPolys d₀ M := (h1.2.1 P).mp (Finset.mem_filter.mp hP).1
        calc
          ((P.map (Int.castRingHom K)).roots.toFinset).card
            ≤ (P.map (Int.castRingHom K)).roots.card := Multiset.toFinset_card_le _
          _ ≤ (P.map (Int.castRingHom K)).natDegree := Polynomial.card_roots' _
          _ ≤ P.natDegree := Polynomial.natDegree_map_le
          _ ≤ d₀ := hPbd.1
    _ = ((boundedIntPolysFinset d₀ M).filter (fun P => P ≠ 0)).card * d₀ := by
        simp
    _ ≤ (boundedIntPolysFinset d₀ M).card * d₀ :=
        Nat.mul_le_mul_right d₀ (Finset.card_filter_le _ _)
    _ ≤ (2 * M + 1) ^ (d₀ + 1) * d₀ := Nat.mul_le_mul_right d₀ h1.2.2
    _ = d₀ * (2 * M + 1) ^ (d₀ + 1) := Nat.mul_comm _ _

/-- Noncomputable finite set of `m`-variable exponent vectors of total degree at most `D`. -/
noncomputable def boundedMonomials (m D : ℕ) : Finset (Fin m →₀ ℕ) :=
  ((Fintype.piFinset fun _ : Fin m => Finset.range (D + 1)).image
    (Finsupp.equivFunOnFinite.symm)).filter (fun e => e.sum (fun _ k => k) ≤ D)

private theorem mem_boundedMonomials {m D : ℕ} (e : Fin m →₀ ℕ) :
    e ∈ boundedMonomials m D ↔ e.sum (fun _ k => k) ≤ D := by
  simp only [boundedMonomials, Finset.mem_filter, Finset.mem_image, Fintype.mem_piFinset,
    Finset.mem_range]
  constructor
  · exact fun h => h.2
  · intro hsum
    refine ⟨⟨fun i => e i, ?_, ?_⟩, hsum⟩
    · intro i
      dsimp only
      have hi : e i ≤ e.sum (fun _ k => k) := by
        by_cases hmem : i ∈ e.support
        · exact Finset.single_le_sum (f := fun j => e j) (fun _ _ => Nat.zero_le _) hmem
        · rw [Finsupp.notMem_support_iff.mp hmem]
          exact Nat.zero_le _
      omega
    · ext i
      simp

/-- Explicit map sending a coefficient table on `boundedMonomials m D` to a multivariate
polynomial in `MvPolynomial (Fin m) K`. -/
noncomputable def mvPolyOfCoeffTable {K : Type*} [CommSemiring K] {m D : ℕ}
    (f : boundedMonomials m D → K) : MvPolynomial (Fin m) K :=
  ∑ e : boundedMonomials m D, MvPolynomial.monomial e.val (f e)

private theorem coeff_mvPolyOfCoeffTable {K : Type*} [CommSemiring K] {m D : ℕ}
    (f : boundedMonomials m D → K) (d : Fin m →₀ ℕ) :
    (mvPolyOfCoeffTable f).coeff d =
      if hd : d ∈ boundedMonomials m D then f ⟨d, hd⟩ else 0 := by
  classical
  rw [mvPolyOfCoeffTable, MvPolynomial.coeff_sum]
  simp only [MvPolynomial.coeff_monomial]
  split_ifs with hd
  · rw [Finset.sum_eq_single ⟨d, hd⟩]
    · simp
    · intro b _ hne
      have hval : b.val ≠ d := fun h => hne (Subtype.ext h)
      simp [hval]
    · intro hnot
      exact absurd (Finset.mem_univ _) hnot
  · refine Finset.sum_eq_zero fun b _ => ?_
    have hval : b.val ≠ d := fun h => hd (h ▸ b.property)
    simp [hval]

/-- Unfiltered pool of multivariate candidate polynomials of total degree `≤ D` whose nonzero
coefficients lie in `boundedAlgRoots K d₀ M` (zero coefficients remain allowed even when
`boundedAlgRoots K d₀ M` is empty). -/
def boundedMvPolyCandidates (K : Type*) [Field K] (m D d₀ M : ℕ) :
    Set (MvPolynomial (Fin m) K) :=
  {Q : MvPolynomial (Fin m) K | Q.totalDegree ≤ D ∧ ∀ e ∈ Q.support, Q.coeff e ∈ boundedAlgRoots K d₀ M}

/-- Noncomputable finite carrier of the unfiltered multivariate candidate pool, obtained as the
image of `mvPolyOfCoeffTable` over coefficient tables taking values in
`{0} ∪ boundedAlgRootsFinset K d₀ M`. -/
noncomputable def boundedMvPolyCandidatesFinset (K : Type*) [Field K] [DecidableEq K]
    (m D d₀ M : ℕ) : Finset (MvPolynomial (Fin m) K) :=
  (Fintype.piFinset fun _ : boundedMonomials m D =>
    insert (0 : K) (boundedAlgRootsFinset K d₀ M)).image mvPolyOfCoeffTable

/-- **Northcott finiteness for the unfiltered multivariate candidate pool:**
In any field `K` of characteristic `0`, the set `boundedMvPolyCandidates K m D d₀ M` is finite,
coincides with the image `boundedMvPolyCandidatesFinset K m D d₀ M` under `mvPolyOfCoeffTable`,
and has cardinality at most
`((boundedAlgRootsFinset K d₀ M).card + 1) ^ (boundedMonomials m D).card`. -/
theorem t2_03_boundedMvPolyCandidates_finite (K : Type*) [Field K] [CharZero K] [DecidableEq K]
    (m D d₀ M : ℕ) :
    (boundedMvPolyCandidates K m D d₀ M).Finite ∧
      (∀ Q : MvPolynomial (Fin m) K,
        Q ∈ boundedMvPolyCandidatesFinset K m D d₀ M ↔ Q ∈ boundedMvPolyCandidates K m D d₀ M) ∧
      (boundedMvPolyCandidatesFinset K m D d₀ M).card ≤
        ((boundedAlgRootsFinset K d₀ M).card + 1) ^ (boundedMonomials m D).card := by
  have h2 := t2_02_boundedAlgRoots_finite K d₀ M
  have hmem : ∀ Q : MvPolynomial (Fin m) K,
      Q ∈ boundedMvPolyCandidatesFinset K m D d₀ M ↔ Q ∈ boundedMvPolyCandidates K m D d₀ M := by
    intro Q
    simp only [boundedMvPolyCandidatesFinset, Finset.mem_image, Fintype.mem_piFinset,
      Finset.mem_insert, boundedMvPolyCandidates, Set.mem_ofPred_eq]
    constructor
    · rintro ⟨f, hf, rfl⟩
      refine ⟨?_, ?_⟩
      · rw [MvPolynomial.totalDegree]
        refine Finset.sup_le fun d hd => ?_
        have hne : (mvPolyOfCoeffTable f).coeff d ≠ 0 := MvPolynomial.mem_support_iff.mp hd
        rw [coeff_mvPolyOfCoeffTable] at hne
        by_cases hdm : d ∈ boundedMonomials m D
        · exact (mem_boundedMonomials d).mp hdm
        · simp [hdm] at hne
      · intro d hd
        have hne : (mvPolyOfCoeffTable f).coeff d ≠ 0 := MvPolynomial.mem_support_iff.mp hd
        rw [coeff_mvPolyOfCoeffTable] at hne ⊢
        by_cases hdm : d ∈ boundedMonomials m D
        · simp only [hdm, ↓reduceDIte] at hne ⊢
          rcases hf ⟨d, hdm⟩ with hzero | hroot
          · exact absurd hzero hne
          · exact (h2.2.1 _).mp hroot
        · simp [hdm] at hne
    · rintro ⟨hdeg, hsupp⟩
      refine ⟨fun e => Q.coeff e.val, ?_, ?_⟩
      · intro e
        by_cases hzero : Q.coeff e.val = 0
        · exact Or.inl hzero
        · exact Or.inr ((h2.2.1 _).mpr (hsupp e.val (MvPolynomial.mem_support_iff.mpr hzero)))
      · ext d
        rw [coeff_mvPolyOfCoeffTable]
        split_ifs with hd
        · rfl
        · symm
          by_contra hne
          have hsupp_d : d ∈ Q.support := MvPolynomial.mem_support_iff.mpr hne
          have hle : d.sum (fun _ k => k) ≤ D :=
            le_trans (Finset.le_sup (f := fun s : Fin m →₀ ℕ => s.sum fun _ k => k) hsupp_d) hdeg
          exact hd ((mem_boundedMonomials d).mpr hle)
  have hfin : (boundedMvPolyCandidates K m D d₀ M).Finite := by
    have hset : boundedMvPolyCandidates K m D d₀ M =
        (boundedMvPolyCandidatesFinset K m D d₀ M : Set _) := by
      ext Q
      exact (hmem Q).symm
    rw [hset]
    exact (boundedMvPolyCandidatesFinset K m D d₀ M).finite_toSet
  refine ⟨hfin, hmem, ?_⟩
  calc
    (boundedMvPolyCandidatesFinset K m D d₀ M).card
      ≤ (Fintype.piFinset fun _ : boundedMonomials m D =>
          insert (0 : K) (boundedAlgRootsFinset K d₀ M)).card := Finset.card_image_le
    _ = ∏ _e : boundedMonomials m D, (insert (0 : K) (boundedAlgRootsFinset K d₀ M)).card :=
        Fintype.card_piFinset _
    _ ≤ ∏ _e : boundedMonomials m D, ((boundedAlgRootsFinset K d₀ M).card + 1) :=
        Finset.prod_le_prod fun _ _ => Finset.card_insert_le _ _
    _ = ((boundedAlgRootsFinset K d₀ M).card + 1) ^ (boundedMonomials m D).card := by
        simp

/-! ## Part 2: Hilbert Nullstellensatz Bridges -/

/-- Contraction / elimination ideal `J ∩ k[T]` via the canonical inclusion `Sum.inl : τ → τ ⊕ ι`. -/
noncomputable def elimIdeal {k τ ι : Type*} [CommRing k] (J : Ideal (MvPolynomial (τ ⊕ ι) k)) :
    Ideal (MvPolynomial τ k) :=
  J.comap (MvPolynomial.rename (Sum.inl : τ → τ ⊕ ι)).toRingHom

/-- Polynomial relation ideal `I_k(p) = ker(aeval p)` of a tuple `p : σ → K`. -/
noncomputable def relIdeal (k : Type*) {K σ : Type*} [CommRing k] [CommRing K] [Algebra k K]
    (p : σ → K) : Ideal (MvPolynomial σ k) :=
  RingHom.ker (MvPolynomial.aeval (R := k) p).toRingHom

/-- **Weak Nullstellensatz consistency bridge via `TauCeti.RingTheory.Nullstellensatz`:**
Over an algebraically closed extension `K/k`, an ideal (or generated ideal) contains `1` if and
only if its zero locus in `K^σ` is empty. -/
theorem t2_04_nullstellensatz_zeroLocus_empty_and_consistency
    {k K σ : Type*} [Field k] [Field K] [Algebra k K] [IsAlgClosed K] [Finite σ] :
    (∀ I : Ideal (MvPolynomial σ k),
      (1 : MvPolynomial σ k) ∈ I ↔ MvPolynomial.zeroLocus K I = ∅) ∧
    (∀ S : Set (MvPolynomial σ k),
      (1 : MvPolynomial σ k) ∈ Ideal.span S ↔ ∀ x : σ → K, ∃ f ∈ S, MvPolynomial.aeval x f ≠ 0) := by
  constructor
  · intro I
    rw [← Ideal.eq_top_iff_one, MvPolynomial.zeroLocus_eq_empty_iff (K := K)]
  · intro S
    rw [← Ideal.eq_top_iff_one, MvPolynomial.span_eq_top_iff_forall_exists_aeval_ne_zero (K := K)]

/-- **Elimination-ideal consistency and fiber-lift soundness:**
The contraction `elimIdeal J = J ∩ k[T]` contains `1` if and only if `J` has no common zero
in `K^{τ ⊕ ι}`; and both lift clauses give soundness (`elimIdeal J ≤ relIdeal k p` whenever a
tuple `p : τ → K` lifts to a zero of `J`). -/
theorem t2_05_nullstellensatz_elimIdeal_fiber_lift
    {k K τ ι : Type*} [Field k] [Field K] [Algebra k K] [IsAlgClosed K] [Finite τ] [Finite ι]
    (J : Ideal (MvPolynomial (τ ⊕ ι) k)) :
    ((1 : MvPolynomial τ k) ∈ elimIdeal J ↔ MvPolynomial.zeroLocus K J = ∅) ∧
    (∀ (p : τ → K) (x : τ ⊕ ι → K),
      x ∘ Sum.inl = p → x ∈ MvPolynomial.zeroLocus K J → elimIdeal J ≤ relIdeal k p) ∧
    (∀ p : τ → K,
      (∃ y : ι → K, Sum.elim p y ∈ MvPolynomial.zeroLocus K J) → elimIdeal J ≤ relIdeal k p) := by
  have h1 : (1 : MvPolynomial τ k) ∈ elimIdeal J ↔ MvPolynomial.zeroLocus K J = ∅ := by
    change (MvPolynomial.rename (Sum.inl : τ → τ ⊕ ι) 1) ∈ J ↔ MvPolynomial.zeroLocus K J = ∅
    rw [map_one]
    exact (t2_04_nullstellensatz_zeroLocus_empty_and_consistency (k := k) (K := K)).1 J
  have h2 : ∀ (p : τ → K) (x : τ ⊕ ι → K),
      x ∘ Sum.inl = p → x ∈ MvPolynomial.zeroLocus K J → elimIdeal J ≤ relIdeal k p := by
    intro p x hxp hx f hf
    change MvPolynomial.aeval p f = 0
    rw [← hxp, ← MvPolynomial.aeval_rename]
    exact hx (rename Sum.inl f) hf
  refine ⟨h1, h2, ?_⟩
  rintro p ⟨y, hy⟩
  exact h2 p (Sum.elim p y) (by ext t; simp) hy

/-- **Strong Nullstellensatz via Rabinowitsch and radical equality under ideal/locus inclusions:**
Over an algebraically closed extension `K/k`, a polynomial vanishes on `zeroLocus K I` if and
only if it lies in `I.radical`; consequently, any ideal `I ≤ relIdeal k p` satisfying
`zeroLocus K I ⊆ zeroLocus K (relIdeal k p)` satisfies `I.radical = relIdeal k p`. -/
theorem t2_06_nullstellensatz_radical_and_relIdeal
    {k K σ : Type*} [Field k] [Field K] [Algebra k K] [IsAlgClosed K] [Finite σ] :
    (∀ (I : Ideal (MvPolynomial σ k)) (f : MvPolynomial σ k),
      (∀ x ∈ MvPolynomial.zeroLocus K I, MvPolynomial.aeval x f = 0) ↔ f ∈ I.radical) ∧
    (∀ (p : σ → K) (I : Ideal (MvPolynomial σ k)),
      I ≤ relIdeal k p →
      MvPolynomial.zeroLocus K I ⊆ MvPolynomial.zeroLocus K (relIdeal k p) →
      I.radical = relIdeal k p) := by
  have hstrong : ∀ (I : Ideal (MvPolynomial σ k)) (f : MvPolynomial σ k),
      (∀ x ∈ MvPolynomial.zeroLocus K I, MvPolynomial.aeval x f = 0) ↔ f ∈ I.radical := by
    intro I f
    constructor
    · intro hvan
      let S : Set (MvPolynomial (Option σ) k) :=
        insert (1 - MvPolynomial.X none * MvPolynomial.rename some f)
          ((MvPolynomial.rename some) '' (I : Set (MvPolynomial σ k)))
      have hzero : MvPolynomial.zeroLocus K (Ideal.span S) = ∅ := by
        rw [MvPolynomial.zeroLocus_span, Set.eq_empty_iff_forall_notMem]
        intro y hy
        have hyI : (y ∘ some) ∈ MvPolynomial.zeroLocus K I := by
          intro g hg
          have hmem : MvPolynomial.rename some g ∈ S := Set.mem_insert_of_mem _ ⟨g, hg, rfl⟩
          have heval := hy _ hmem
          simpa [MvPolynomial.aeval_rename] using heval
        have hfy : MvPolynomial.aeval (y ∘ some) f = 0 := hvan _ hyI
        have h10 : MvPolynomial.aeval y (1 - MvPolynomial.X none * MvPolynomial.rename some f) = 0 :=
          hy _ (Set.mem_insert _ _)
        simp only [map_sub, map_one, map_mul, MvPolynomial.aeval_X, MvPolynomial.aeval_rename,
          hfy, mul_zero, sub_zero] at h10
        exact one_ne_zero h10
      have hone : (1 : MvPolynomial (Option σ) k) ∈ Ideal.span S :=
        ((t2_04_nullstellensatz_zeroLocus_empty_and_consistency (k := k) (K := K)).1
          (Ideal.span S)).mpr hzero
      let Φ : MvPolynomial (Option σ) k →ₐ[k] Localization.Away f :=
        MvPolynomial.aeval (R := k) (fun o => Option.casesOn o (IsLocalization.Away.invSelf f)
          (fun i => algebraMap (MvPolynomial σ k) (Localization.Away f) (MvPolynomial.X i)))
      have hΦ_rename : ∀ g : MvPolynomial σ k,
          Φ (MvPolynomial.rename some g) = algebraMap (MvPolynomial σ k) (Localization.Away f) g := by
        intro g
        rw [MvPolynomial.aeval_rename]
        change MvPolynomial.aeval
          (fun i => algebraMap (MvPolynomial σ k) (Localization.Away f) (MvPolynomial.X i)) g = _
        have hEq : (MvPolynomial.aeval (R := k)
            (fun i => algebraMap (MvPolynomial σ k) (Localization.Away f) (MvPolynomial.X i))) =
            (IsScalarTower.toAlgHom k (MvPolynomial σ k) (Localization.Away f)) := by
          ext i
          simp
        rw [hEq]
        rfl
      have hS_le : Ideal.span S ≤
          (Ideal.map (algebraMap (MvPolynomial σ k) (Localization.Away f)) I).comap Φ.toRingHom := by
        rw [Ideal.span_le]
        intro g hg
        change Φ g ∈ Ideal.map (algebraMap (MvPolynomial σ k) (Localization.Away f)) I
        rcases Set.mem_insert_iff.mp hg with rfl | ⟨q, hqI, rfl⟩
        · have hzeroΦ : Φ (1 - MvPolynomial.X none * MvPolynomial.rename some f) = 0 := by
            simp only [map_sub, map_one, map_mul, hΦ_rename, Φ, MvPolynomial.aeval_X]
            rw [mul_comm, IsLocalization.Away.mul_invSelf, sub_self]
          rw [hzeroΦ]
          exact Submodule.zero_mem _
        · rw [hΦ_rename]
          exact Ideal.mem_map_of_mem _ hqI
      have hone_loc : (1 : Localization.Away f) ∈
          Ideal.map (algebraMap (MvPolynomial σ k) (Localization.Away f)) I := by
        have hmem := hS_le hone
        simpa using hmem
      rw [IsLocalization.mem_map_algebraMap_iff (Submonoid.powers f) (Localization.Away f)] at hone_loc
      rcases hone_loc with ⟨⟨a, s⟩, hs_eq⟩
      rcases s with ⟨_, ⟨n, rfl⟩⟩
      simp only [one_mul] at hs_eq
      have hpow : (algebraMap (MvPolynomial σ k) (Localization.Away f)) (f ^ n) =
          (algebraMap (MvPolynomial σ k) (Localization.Away f)) (a : MvPolynomial σ k) := by
        simpa [map_pow] using hs_eq
      rw [IsLocalization.eq_iff_exists (Submonoid.powers f)] at hpow
      rcases hpow with ⟨⟨_, ⟨m, rfl⟩⟩, hm⟩
      refine ⟨m + n, ?_⟩
      have haI : (a : MvPolynomial σ k) ∈ I := a.2
      rw [pow_add]
      have : f ^ m * f ^ n = f ^ m * (a : MvPolynomial σ k) := hm
      rw [this]
      exact I.mul_mem_left (f ^ m) haI
    · rintro ⟨n, hn⟩ x hx
      have hpow : (MvPolynomial.aeval x f) ^ n = 0 := by
        rw [← map_pow]
        exact hx (f ^ n) hn
      exact eq_zero_of_pow_eq_zero hpow
  refine ⟨hstrong, ?_⟩
  intro p I hIle hZsub
  apply le_antisymm
  · intro f hf
    rcases hf with ⟨n, hn⟩
    have hpow : (MvPolynomial.aeval p f) ^ n = 0 := by
      rw [← map_pow]
      exact hIle hn
    exact eq_zero_of_pow_eq_zero hpow
  · intro f hf
    rw [← hstrong I f]
    intro x hx
    exact hZsub hx f hf

/-! ## Part 3: Sturm–Tarski Root Counting, Isolation, and Sign Certification -/

/-- **Sturm root counting, zero-root sign constancy, and unique-root isolation:**
Under explicit endpoint guards `a < b`, `p.eval a ≠ 0`, `p.eval b ≠ 0` over any real closed
ordered field `R`, the Sturm variation difference counts distinct roots of `p` in `(a, b)`,
certifies nonvanishing and constant sign on `[a, b]` when equal to `0`, and certifies a unique
distinct root in `(a, b)` when equal to `1`. -/
theorem t2_07_sturm_root_count_and_isolation
    {R : Type*} [Field R] [LinearOrder R] [IsStrictOrderedRing R] [IsRealClosed R]
    (p : R[X]) {a b : R} (hab : a < b) (ha : p.eval a ≠ 0) (hb : p.eval b ≠ 0) :
    ((TauCeti.Sturm.signVariationsAt (Polynomial.sturmSeq p p.derivative) a : ℤ) -
        TauCeti.Sturm.signVariationsAt (Polynomial.sturmSeq p p.derivative) b =
      (p.roots.toFinset.filter (fun r => a < r ∧ r < b)).card) ∧
    ((TauCeti.Sturm.signVariationsAt (Polynomial.sturmSeq p p.derivative) a : ℤ) -
        TauCeti.Sturm.signVariationsAt (Polynomial.sturmSeq p p.derivative) b = 0 →
      ∀ x ∈ Set.Icc a b, p.eval x ≠ 0 ∧ SignType.sign (p.eval x) = SignType.sign (p.eval a)) ∧
    ((TauCeti.Sturm.signVariationsAt (Polynomial.sturmSeq p p.derivative) a : ℤ) -
        TauCeti.Sturm.signVariationsAt (Polynomial.sturmSeq p p.derivative) b = 1 →
      ∃! r : R, a < r ∧ r < b ∧ p.eval r = 0) := by
  have hp : p ≠ 0 := fun h => ha (by simp [h])
  have hcount := TauCeti.Sturm.card_roots_toFinset p hab ha hb
  refine ⟨hcount, ?_, ?_⟩
  · intro hzero
    have hcard0 : (p.roots.toFinset.filter (fun r => a < r ∧ r < b)).card = 0 := by
      omega
    have hempty : p.roots.toFinset.filter (fun r => a < r ∧ r < b) = ∅ :=
      Finset.card_eq_zero.mp hcard0
    have hne : ∀ y ∈ Set.Icc a b, p.eval y ≠ 0 := by
      intro y hy hy0
      rcases eq_or_lt_of_le hy.1 with rfl | hay
      · exact ha hy0
      rcases eq_or_lt_of_le hy.2 with rfl | hyb
      · exact hb hy0
      have hmem : y ∈ p.roots.toFinset.filter (fun r => a < r ∧ r < b) := by
        simp [Polynomial.mem_roots hp, Polynomial.IsRoot, hy0, hay, hyb]
      rw [hempty] at hmem
      simp at hmem
    intro x hx
    refine ⟨hne x hx, ?_⟩
    exact (p.sign_eval_const hx.1 fun z hz => hne z ⟨hz.1, hz.2.trans hx.2⟩).symm
  · intro hone
    have hcard1 : (p.roots.toFinset.filter (fun r => a < r ∧ r < b)).card = 1 := by
      omega
    rcases Finset.card_eq_one.mp hcard1 with ⟨r, hr⟩
    have hr_mem : r ∈ p.roots.toFinset.filter (fun x => a < x ∧ x < b) := by
      rw [hr]
      simp
    simp only [Finset.mem_filter, Multiset.mem_toFinset, Polynomial.mem_roots hp,
      Polynomial.IsRoot] at hr_mem
    refine ⟨r, ⟨hr_mem.2.1, hr_mem.2.2, hr_mem.1⟩, ?_⟩
    rintro y ⟨hay, hyb, hpy⟩
    have hy_mem : y ∈ p.roots.toFinset.filter (fun x => a < x ∧ x < b) := by
      simp [Polynomial.mem_roots hp, Polynomial.IsRoot, hpy, hay, hyb]
    rw [hr, Finset.mem_singleton] at hy_mem
    exact hy_mem

/-- **Sturm–Tarski certified sign evaluation at a supplied isolated algebraic root:**
Under explicit endpoint guards `a < b`, `p.eval a ≠ 0`, `p.eval b ≠ 0` and Sturm isolation
count `1`, for the unique root `r ∈ (a, b)` of `p` and any query polynomial `f : R[X]`, the
Sturm–Tarski variation difference of `(p, f * p')` on `[a, b]` equals `(SignType.sign (f.eval r) : ℤ)`,
giving exact positivity, zero, and negativity certificates for `f.eval r`. -/
theorem t2_08_sturm_tarski_sign_at_isolated_root
    {R : Type*} [Field R] [LinearOrder R] [IsStrictOrderedRing R] [IsRealClosed R]
    (p f : R[X]) {a b : R} (hab : a < b) (ha : p.eval a ≠ 0) (hb : p.eval b ≠ 0)
    (hiso : (TauCeti.Sturm.signVariationsAt (Polynomial.sturmSeq p p.derivative) a : ℤ) -
        TauCeti.Sturm.signVariationsAt (Polynomial.sturmSeq p p.derivative) b = 1)
    {r : R} (hra : a < r) (hrb : r < b) (hpr : p.eval r = 0) :
    ((TauCeti.Sturm.signVariationsAt (Polynomial.sturmSeq p (f * p.derivative)) a : ℤ) -
        TauCeti.Sturm.signVariationsAt (Polynomial.sturmSeq p (f * p.derivative)) b =
      (SignType.sign (f.eval r) : ℤ)) ∧
    (0 < f.eval r ↔
      (TauCeti.Sturm.signVariationsAt (Polynomial.sturmSeq p (f * p.derivative)) a : ℤ) -
        TauCeti.Sturm.signVariationsAt (Polynomial.sturmSeq p (f * p.derivative)) b = 1) ∧
    (f.eval r = 0 ↔
      (TauCeti.Sturm.signVariationsAt (Polynomial.sturmSeq p (f * p.derivative)) a : ℤ) -
        TauCeti.Sturm.signVariationsAt (Polynomial.sturmSeq p (f * p.derivative)) b = 0) ∧
    (f.eval r < 0 ↔
      (TauCeti.Sturm.signVariationsAt (Polynomial.sturmSeq p (f * p.derivative)) a : ℤ) -
        TauCeti.Sturm.signVariationsAt (Polynomial.sturmSeq p (f * p.derivative)) b = -1) := by
  have hp : p ≠ 0 := fun h => ha (by simp [h])
  have hcount := TauCeti.Sturm.card_roots_toFinset p hab ha hb
  have hcard1 : (p.roots.toFinset.filter (fun x => a < x ∧ x < b)).card = 1 := by
    omega
  have hr_mem : r ∈ p.roots.toFinset.filter (fun x => a < x ∧ x < b) := by
    simp [Polynomial.mem_roots hp, Polynomial.IsRoot, hpr, hra, hrb]
  rcases Finset.card_eq_one.mp hcard1 with ⟨r₀, hr₀⟩
  have hrr₀ : r = r₀ := by
    rw [hr₀, Finset.mem_singleton] at hr_mem
    exact hr_mem
  subst hrr₀
  have hst := TauCeti.Sturm.sum_sign_sturmSeq p f hab ha hb
  rw [hr₀, Finset.sum_singleton] at hst
  refine ⟨hst, ?_, ?_, ?_⟩
  · rw [hst]
    rcases lt_trichotomy (f.eval r) 0 with hlt | heq | hgt
    · rw [sign_neg hlt]; simp [hlt.not_gt]
    · simp [heq]
    · rw [sign_pos hgt]; simp [hgt]
  · rw [hst]
    rcases lt_trichotomy (f.eval r) 0 with hlt | heq | hgt
    · rw [sign_neg hlt]; simp [hlt.ne]
    · simp [heq]
    · rw [sign_pos hgt]; simp [hgt.ne']
  · rw [hst]
    rcases lt_trichotomy (f.eval r) 0 with hlt | heq | hgt
    · rw [sign_neg hlt]; simp [hlt]
    · simp [heq]
    · rw [sign_pos hgt]; simp [hgt.not_gt]

/-! ## Part 4: Concrete Non-Vacuity Witnesses -/

/-- **Non-vacuity across Northcott, Nullstellensatz, and Sturm–Tarski:**
Concrete witnesses instantiating `boundedIntPolysFinset`, `boundedAlgRoots`,
`boundedMvPolyCandidatesFinset`, rational-coefficient radical membership via `t2_06`, and
Sturm–Tarski isolation and positivity certification for `X^2 - 2` and `X - 1` on `(1, 2)`. -/
theorem t2_09_nonvacuity :
    ((Polynomial.X ^ 2 - Polynomial.C 2 : ℤ[X]) ∈ boundedIntPolysFinset 2 2) ∧
    (Real.sqrt 2 ∈ boundedAlgRoots ℝ 2 2) ∧
    ((MvPolynomial.X (0 : Fin 1) - 1 : MvPolynomial (Fin 1) ℚ) ∈
      boundedMvPolyCandidatesFinset ℚ 1 1 1 1) ∧
    ((MvPolynomial.X (0 : Fin 1) - 1 : MvPolynomial (Fin 1) ℚ) ∈
      (Ideal.span {(MvPolynomial.X (0 : Fin 1) - 1 : MvPolynomial (Fin 1) ℚ) ^ 2}).radical) ∧
    (let p : ℝ[X] := Polynomial.X ^ 2 - Polynomial.C 2
     let f : ℝ[X] := Polynomial.X - 1
     (TauCeti.Sturm.signVariationsAt (Polynomial.sturmSeq p p.derivative) 1 : ℤ) -
        TauCeti.Sturm.signVariationsAt (Polynomial.sturmSeq p p.derivative) 2 = 1 ∧
     (TauCeti.Sturm.signVariationsAt (Polynomial.sturmSeq p (f * p.derivative)) 1 : ℤ) -
        TauCeti.Sturm.signVariationsAt (Polynomial.sturmSeq p (f * p.derivative)) 2 = 1) := by
  have hp_bd : (Polynomial.X ^ 2 - Polynomial.C 2 : ℤ[X]) ∈ boundedIntPolys 2 2 := by
    refine ⟨?_, ?_⟩
    · calc
        (Polynomial.X ^ 2 - Polynomial.C 2 : ℤ[X]).natDegree
          ≤ max (Polynomial.X ^ 2 : ℤ[X]).natDegree (Polynomial.C 2 : ℤ[X]).natDegree :=
            Polynomial.natDegree_sub_le _ _
        _ = 2 := by simp
    · intro k
      rw [Polynomial.coeff_sub, Polynomial.coeff_X_pow, Polynomial.coeff_C]
      rcases k with _ | _ | _ | k <;> simp
  have hp_ne : (Polynomial.X ^ 2 - Polynomial.C 2 : ℤ[X]) ≠ 0 := by
    intro h
    have := congrArg (fun q : ℤ[X] => q.coeff 0) h
    norm_num at this
  have h1 : (Polynomial.X ^ 2 - Polynomial.C 2 : ℤ[X]) ∈ boundedIntPolysFinset 2 2 :=
    ((t2_01_northcott_boundedIntPolys 2 2).2.1 _).mpr hp_bd
  have h2 : Real.sqrt 2 ∈ boundedAlgRoots ℝ 2 2 := by
    refine ⟨Polynomial.X ^ 2 - Polynomial.C 2, hp_ne, hp_bd, ?_⟩
    simp [map_sub, map_pow, map_ofNat, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]
  have h3 : (MvPolynomial.X (0 : Fin 1) - 1 : MvPolynomial (Fin 1) ℚ) ∈
      boundedMvPolyCandidatesFinset ℚ 1 1 1 1 := by
    rw [(t2_03_boundedMvPolyCandidates_finite ℚ 1 1 1 1).2.1]
    refine ⟨?_, ?_⟩
    · calc
        (MvPolynomial.X (0 : Fin 1) - 1 : MvPolynomial (Fin 1) ℚ).totalDegree
          ≤ max (MvPolynomial.X (0 : Fin 1) : MvPolynomial (Fin 1) ℚ).totalDegree
              (1 : MvPolynomial (Fin 1) ℚ).totalDegree := MvPolynomial.totalDegree_sub _ _
        _ ≤ 1 := by simp [MvPolynomial.totalDegree_X]
    · intro e he
      have hsub : (MvPolynomial.X (0 : Fin 1) - 1 : MvPolynomial (Fin 1) ℚ).coeff e =
          (MvPolynomial.X (0 : Fin 1) : MvPolynomial (Fin 1) ℚ).coeff e -
            (1 : MvPolynomial (Fin 1) ℚ).coeff e := by
        rw [MvPolynomial.coeff_sub]
      have hroot1 : (1 : ℚ) ∈ boundedAlgRoots ℚ 1 1 := by
        refine ⟨Polynomial.X - 1, ?_, ⟨?_, ?_⟩, by simp⟩
        · intro h
          have := congrArg (fun q : ℤ[X] => q.coeff 0) h
          norm_num at this
        · calc
            (Polynomial.X - 1 : ℤ[X]).natDegree
              ≤ max (Polynomial.X : ℤ[X]).natDegree (1 : ℤ[X]).natDegree :=
                Polynomial.natDegree_sub_le _ _
            _ ≤ 1 := by simp
        · intro k
          rw [Polynomial.coeff_sub, Polynomial.coeff_X, Polynomial.coeff_one]
          rcases k with _ | _ | k <;> simp
      have hrootm1 : (-1 : ℚ) ∈ boundedAlgRoots ℚ 1 1 := by
        refine ⟨Polynomial.X + 1, ?_, ⟨?_, ?_⟩, by simp⟩
        · intro h
          have := congrArg (fun q : ℤ[X] => q.coeff 0) h
          norm_num at this
        · calc
            (Polynomial.X + 1 : ℤ[X]).natDegree
              ≤ max (Polynomial.X : ℤ[X]).natDegree (1 : ℤ[X]).natDegree :=
                Polynomial.natDegree_add_le _ _
            _ ≤ 1 := by simp
        · intro k
          rw [Polynomial.coeff_add, Polynomial.coeff_X, Polynomial.coeff_one]
          rcases k with _ | _ | k <;> simp
      by_cases h1e : e = Finsupp.single 0 1
      · subst h1e
        have hne01 : (0 : Fin 1 →₀ ℕ) ≠ Finsupp.single 0 1 :=
          (Finsupp.single_ne_zero.mpr one_ne_zero).symm
        have hcoeff : (MvPolynomial.X (0 : Fin 1) - 1 : MvPolynomial (Fin 1) ℚ).coeff
            (Finsupp.single 0 1) = 1 := by
          rw [hsub, MvPolynomial.coeff_X, MvPolynomial.coeff_one]
          simp [hne01]
        rw [hcoeff]
        exact hroot1
      · by_cases h0e : e = 0
        · subst h0e
          have hcoeff : (MvPolynomial.X (0 : Fin 1) - 1 : MvPolynomial (Fin 1) ℚ).coeff 0 = -1 := by
            rw [hsub, MvPolynomial.coeff_X, MvPolynomial.coeff_one]
            simp [Finsupp.single_ne_zero.mpr one_ne_zero]
          rw [hcoeff]
          exact hrootm1
        · exfalso
          have hzero : (MvPolynomial.X (0 : Fin 1) - 1 : MvPolynomial (Fin 1) ℚ).coeff e = 0 := by
            rw [hsub, MvPolynomial.coeff_X, MvPolynomial.coeff_one]
            simp [Ne.symm h1e, Ne.symm h0e]
          exact MvPolynomial.mem_support_iff.mp he hzero
  have h4 : (MvPolynomial.X (0 : Fin 1) - 1 : MvPolynomial (Fin 1) ℚ) ∈
      (Ideal.span {(MvPolynomial.X (0 : Fin 1) - 1 : MvPolynomial (Fin 1) ℚ) ^ 2}).radical := by
    rw [← (t2_06_nullstellensatz_radical_and_relIdeal (k := ℚ) (K := ℂ)).1]
    intro x hx
    have hsq : MvPolynomial.aeval x
        ((MvPolynomial.X (0 : Fin 1) - 1 : MvPolynomial (Fin 1) ℚ) ^ 2) = 0 :=
      hx _ (Ideal.subset_span rfl)
    rw [map_pow] at hsq
    exact eq_zero_of_pow_eq_zero hsq
  have h5 : let p : ℝ[X] := Polynomial.X ^ 2 - Polynomial.C 2
      let f : ℝ[X] := Polynomial.X - 1
      (TauCeti.Sturm.signVariationsAt (Polynomial.sturmSeq p p.derivative) 1 : ℤ) -
          TauCeti.Sturm.signVariationsAt (Polynomial.sturmSeq p p.derivative) 2 = 1 ∧
      (TauCeti.Sturm.signVariationsAt (Polynomial.sturmSeq p (f * p.derivative)) 1 : ℤ) -
          TauCeti.Sturm.signVariationsAt (Polynomial.sturmSeq p (f * p.derivative)) 2 = 1 := by
    dsimp only
    set p : ℝ[X] := Polynomial.X ^ 2 - Polynomial.C 2
    set f : ℝ[X] := Polynomial.X - 1
    have hab : (1 : ℝ) < 2 := by norm_num
    have ha : p.eval 1 ≠ 0 := by simp [p]; norm_num
    have hb : p.eval 2 ≠ 0 := by simp [p]; norm_num
    have hp_neR : p ≠ 0 := fun h => ha (by simp [h])
    have hsqrt_gt1 : (1 : ℝ) < Real.sqrt 2 := by
      have : (1 : ℝ) = Real.sqrt 1 := by simp
      rw [this]
      exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
    have hsqrt_lt2 : Real.sqrt 2 < (2 : ℝ) := by
      have : (2 : ℝ) = Real.sqrt 4 := by
        rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
      rw [this]
      exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
    have hsqrt_root : p.eval (Real.sqrt 2) = 0 := by
      simp [p, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]
    have hroots : p.roots.toFinset.filter (fun r => (1 : ℝ) < r ∧ r < 2) = {Real.sqrt 2} := by
      ext r
      simp only [Finset.mem_filter, Multiset.mem_toFinset, Polynomial.mem_roots hp_neR,
        Polynomial.IsRoot, Finset.mem_singleton]
      constructor
      · rintro ⟨hr0, hr1, _⟩
        have hsq : r ^ 2 = 2 := by
          simp [p] at hr0
          linarith
        have hpos : 0 ≤ r := by linarith
        rw [← Real.sqrt_sq hpos, hsq]
      · rintro rfl
        exact ⟨hsqrt_root, hsqrt_gt1, hsqrt_lt2⟩
    have hiso : (TauCeti.Sturm.signVariationsAt (Polynomial.sturmSeq p p.derivative) 1 : ℤ) -
        TauCeti.Sturm.signVariationsAt (Polynomial.sturmSeq p p.derivative) 2 = 1 := by
      rw [(t2_07_sturm_root_count_and_isolation p hab ha hb).1, hroots]
      simp
    refine ⟨hiso, ?_⟩
    have hsign := (t2_08_sturm_tarski_sign_at_isolated_root p f hab ha hb hiso
      hsqrt_gt1 hsqrt_lt2 hsqrt_root).2.1
    exact hsign.mp (by simp [f]; linarith)
  exact ⟨h1, h2, h3, h4, h5⟩

end KZDecDeep.NullstellensatzNorthcott
