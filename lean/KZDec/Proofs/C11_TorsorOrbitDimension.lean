-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import KZDec.Defs.Basic

@[expose] public section

namespace KZDec.Proofs

theorem c11_proof :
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
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro K _ d x x' isLowNeg hgap hdiff
    funext i
    exact sub_eq_zero.mp (hgap (x' i - x i) (hdiff i))
  · intro G _ L V B ρ v c σ
    constructor
    · intro h a b
      rw [map_mul, map_inv, Equiv.Perm.mul_apply, h a b]
      exact (ρ a c).symm_apply_apply (v a b)
    · intro h a b
      have h1 := h a b
      rw [map_mul, map_inv, Equiv.Perm.mul_apply] at h1
      have h2 := congr_arg (ρ a c) h1
      simpa using h2
  · intro D
    have h1 := D.h_torsor_eq_mt
    have h2 := D.h_lie_eq_mt
    have h3 := D.h_upper_containment
    have h4 := D.h_smooth_subset
    have h5 := D.h_smooth_tangent
    have h6 := D.h_gap_tangent_lower
    have h7 := D.h_residue_in_Z
    omega
  · intro GW GV _ _ π MW MV cW hsurj hmap y
    constructor
    · rintro ⟨gW, hgW, rfl⟩
      exact ⟨π gW, hmap gW hgW, (map_mul π cW gW).symm⟩
    · rintro ⟨gV, hgV, rfl⟩
      rcases hsurj gV hgV with ⟨gW, hgW, rfl⟩
      exact ⟨gW, hgW, map_mul π cW gW⟩

end KZDec.Proofs
