-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import KZDec.Defs.Basic
import KZDec.Proofs.C08_LevelBoundHodgeOrth
import Mathlib.SetTheory.Cardinal.Finite

@[expose] public section

open scoped BigOperators

namespace KZDec.Proofs

theorem c09_proof :
    ∀ (k : ℕ) (S : JointPGGeneratorSpec k),
      let Ntot : ℕ := 1 + ∑ α : Fin k, S.bettiRank α
      let maxDim : ℕ := Finset.univ.sup S.relDim
      Nat.card S.mod4Image ≤ 4 ^ (Ntot ^ 2) ∧
      ((-1 : ℤ) ≤ -1 ∧ (-1 : ℤ) ≤ (maxDim : ℤ)) ∧
      (∀ (α : Fin k) (p : ℤ), 0 ≤ p → p ≤ (S.relDim α : ℤ) →
        (-1 : ℤ) ≤ p ∧ p ≤ (maxDim : ℤ)) := by
  intro k S
  dsimp only
  refine ⟨?_, ⟨le_rfl, by omega⟩, ?_⟩
  · have hle : Nat.card S.mod4Image ≤
        Nat.card (Matrix.GeneralLinearGroup (Fin (1 + ∑ α : Fin k, S.bettiRank α)) (ZMod 4)) :=
      Nat.card_le_card_of_injective Subtype.val Subtype.val_injective
    have hcard : Nat.card (Matrix.GeneralLinearGroup (Fin (1 + ∑ α : Fin k, S.bettiRank α)) (ZMod 4)) =
        Fintype.card (Matrix.GeneralLinearGroup (Fin (1 + ∑ α : Fin k, S.bettiRank α)) (ZMod 4)) :=
      Nat.card_eq_fintype_card
    rw [hcard] at hle
    exact le_trans hle (c08_proof.{0, 0}.1 (1 + ∑ α : Fin k, S.bettiRank α))
  · intro α p hp0 hpr
    have hsup : S.relDim α ≤ Finset.univ.sup S.relDim :=
      Finset.le_sup (f := S.relDim) (Finset.mem_univ α)
    omega

end KZDec.Proofs
