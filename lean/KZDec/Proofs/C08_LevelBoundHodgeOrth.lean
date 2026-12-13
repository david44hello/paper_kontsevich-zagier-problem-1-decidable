-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import KZDec.Defs.Basic
import Mathlib.LinearAlgebra.Dual.Defs
import Mathlib.LinearAlgebra.Dual.Lemmas
import Mathlib.LinearAlgebra.FiniteDimensional.Defs
import Mathlib.LinearAlgebra.Dimension.Finrank

@[expose] public section

namespace KZDec.Proofs

theorem c08_proof :
    (∀ N : ℕ, Fintype.card (Matrix.GeneralLinearGroup (Fin N) (ZMod 4)) ≤ 4 ^ (N ^ 2)) ∧
    (∀ (K : Type*) [Field K] (V : Type*) [AddCommGroup V] [Module K V] [FiniteDimensional K V]
      (B : LinearMap.BilinForm K V) (I_p K_p : Submodule K V),
      I_p ≤ K_p →
      (∀ v ∈ I_p, (∀ u ∈ I_p, B u v = 0) → v = 0) →
      I_p ⊓ bilinOrth B I_p = ⊥ ∧
      I_p ⊔ bilinOrth B I_p = ⊤ ∧
      Nonempty ((K_p ⊓ bilinOrth B I_p : Submodule K V) ≃ₗ[K] (K_p ⧸ I_p.comap K_p.subtype))) := by
  refine ⟨?_, ?_⟩
  · intro N
    have hinj : Function.Injective
        (fun g : Matrix.GeneralLinearGroup (Fin N) (ZMod 4) =>
          (g : Matrix (Fin N) (Fin N) (ZMod 4))) := fun _ _ h => Units.ext h
    calc
      Fintype.card (Matrix.GeneralLinearGroup (Fin N) (ZMod 4))
        ≤ Fintype.card (Matrix (Fin N) (Fin N) (ZMod 4)) := Fintype.card_le_of_injective _ hinj
      _ = 4 ^ (N ^ 2) := by
        have hcard : Fintype.card (Matrix (Fin N) (Fin N) (ZMod 4)) =
            Fintype.card (Fin N → Fin N → ZMod 4) :=
          Fintype.card_congr Matrix.of.symm
        rw [hcard, Fintype.card_fun, Fintype.card_fun, Fintype.card_fin, ZMod.card,
          ← pow_mul, pow_two]
  · intro K _ V _ _ _ B I_p K_p hIK hnd
    have hinf : I_p ⊓ bilinOrth B I_p = ⊥ := by
      rw [eq_bot_iff]
      intro v hv
      exact (Submodule.mem_bot K).mpr (hnd v hv.1 hv.2)
    let φ : V →ₗ[K] Module.Dual K I_p :=
      { toFun := fun v => (B.flip v).comp I_p.subtype
        map_add' := fun v₁ v₂ => by ext u; simp
        map_smul' := fun c v => by ext u; simp }
    let φI : I_p →ₗ[K] Module.Dual K I_p := φ.comp I_p.subtype
    have hφI_inj : Function.Injective φI := by
      rw [injective_iff_map_eq_zero]
      intro v hv
      apply Subtype.ext
      apply hnd v.1 v.2
      intro u hu
      have hvu := LinearMap.congr_fun hv ⟨u, hu⟩
      simpa [φI, φ] using hvu
    have hfin : Module.finrank K I_p = Module.finrank K (Module.Dual K I_p) :=
      (Subspace.dual_finrank_eq (K := K) (V := I_p)).symm
    have hφI_surj : Function.Surjective φI :=
      (LinearMap.injective_iff_surjective_of_finrank_eq_finrank hfin).mp hφI_inj
    have hdecomp : ∀ x : V, ∃ u ∈ I_p, x - u ∈ bilinOrth B I_p := by
      intro x
      rcases hφI_surj (φ x) with ⟨⟨u, hu⟩, hux⟩
      refine ⟨u, hu, fun w hw => ?_⟩
      have hEq := LinearMap.congr_fun hux ⟨w, hw⟩
      have hEq' : B w u = B w x := by simpa [φI, φ] using hEq
      rw [map_sub, hEq', sub_self]
    have hsup : I_p ⊔ bilinOrth B I_p = ⊤ := by
      rw [eq_top_iff]
      intro x _
      rcases hdecomp x with ⟨u, hu, hxu⟩
      have hx : x = u + (x - u) := by abel
      rw [hx]
      exact Submodule.add_mem_sup hu hxu
    refine ⟨hinf, hsup, ?_⟩
    let ψ : (K_p ⊓ bilinOrth B I_p : Submodule K V) →ₗ[K] (K_p ⧸ I_p.comap K_p.subtype) :=
      (I_p.comap K_p.subtype).mkQ.comp (Submodule.inclusion inf_le_left)
    have hψ_inj : Function.Injective ψ := by
      rw [injective_iff_map_eq_zero]
      intro x hx
      have hxI : x.1 ∈ I_p := by
        have hq := (Submodule.Quotient.mk_eq_zero (I_p.comap K_p.subtype)).mp hx
        exact hq
      apply Subtype.ext
      exact hnd x.1 hxI x.2.2
    have hψ_surj : Function.Surjective ψ := by
      intro q
      rcases Submodule.Quotient.mk_surjective _ q with ⟨⟨x, hxK⟩, rfl⟩
      rcases hdecomp x with ⟨u, hu, hxu⟩
      have hxuK : x - u ∈ K_p := K_p.sub_mem hxK (hIK hu)
      refine ⟨⟨x - u, hxuK, hxu⟩, ?_⟩
      change Submodule.Quotient.mk (⟨x - u, hxuK⟩ : K_p) = Submodule.Quotient.mk (⟨x, hxK⟩ : K_p)
      rw [Submodule.Quotient.eq]
      change (x - u) - x ∈ I_p
      have hneg : (x - u) - x = -u := by abel
      rw [hneg]
      exact I_p.neg_mem hu
    exact ⟨LinearEquiv.ofBijective ψ ⟨hψ_inj, hψ_surj⟩⟩

end KZDec.Proofs
