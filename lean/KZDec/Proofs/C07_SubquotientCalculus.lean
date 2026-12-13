-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import KZDec.Defs.Basic

@[expose] public section

namespace KZDec.Proofs

private lemma isSubquotient_trans
    (K : Type*) [Field K]
    (V U W : Type*) [AddCommGroup V] [Module K V] [AddCommGroup U] [Module K U]
    [AddCommGroup W] [Module K W]
    (h1 : IsSubquotient K V U) (h2 : IsSubquotient K U W) :
    IsSubquotient K V W := by
  rcases h1 with ⟨U₀, π₁, hπ₁⟩
  rcases h2 with ⟨W₀, π₂, hπ₂⟩
  let W₁ : Submodule K W := (U₀.comap π₂).map W₀.subtype
  have hW₁_mem : ∀ w : W, w ∈ W₁ ↔ ∃ hw : w ∈ W₀, π₂ ⟨w, hw⟩ ∈ U₀ := by
    intro w
    constructor
    · rintro ⟨⟨w', hw'⟩, hw'U, rfl⟩
      exact ⟨hw', hw'U⟩
    · rintro ⟨hw, hU⟩
      exact ⟨⟨w, hw⟩, hU, rfl⟩
  let π : W₁ →ₗ[K] V :=
    { toFun := fun x =>
        let hx := (hW₁_mem x.1).mp x.2
        π₁ ⟨π₂ ⟨x.1, hx.1⟩, hx.2⟩
      map_add' := fun x y => by
        have hx := (hW₁_mem x.1).mp x.2
        have hy := (hW₁_mem y.1).mp y.2
        change π₁ ⟨π₂ ⟨x.1 + y.1, _⟩, _⟩ = π₁ ⟨π₂ ⟨x.1, hx.1⟩, hx.2⟩ + π₁ ⟨π₂ ⟨y.1, hy.1⟩, hy.2⟩
        rw [← map_add π₁]
        congr 1
        apply Subtype.ext
        exact map_add π₂ ⟨x.1, hx.1⟩ ⟨y.1, hy.1⟩
      map_smul' := fun c x => by
        have hx := (hW₁_mem x.1).mp x.2
        change π₁ ⟨π₂ ⟨c • x.1, _⟩, _⟩ = c • π₁ ⟨π₂ ⟨x.1, hx.1⟩, hx.2⟩
        rw [← map_smul π₁]
        congr 1
        apply Subtype.ext
        exact map_smul π₂ c ⟨x.1, hx.1⟩ }
  refine ⟨W₁, π, ?_⟩
  intro v
  rcases hπ₁ v with ⟨⟨u, hu⟩, rfl⟩
  rcases hπ₂ u with ⟨⟨w, hw⟩, hwu⟩
  have hw₁ : w ∈ W₁ := (hW₁_mem w).mpr ⟨hw, hwu.symm ▸ hu⟩
  refine ⟨⟨w, hw₁⟩, ?_⟩
  change π₁ ⟨π₂ ⟨w, _⟩, _⟩ = π₁ ⟨u, hu⟩
  congr 1
  exact Subtype.ext hwu

private lemma isSubquotient_pi
    (K : Type*) [Field K] (k : ℕ)
    (V W : Fin k → Type*) [∀ i, AddCommGroup (V i)] [∀ i, Module K (V i)]
    [∀ i, AddCommGroup (W i)] [∀ i, Module K (W i)]
    (h : ∀ i, IsSubquotient K (V i) (W i)) :
    IsSubquotient K (∀ i, V i) (∀ i, W i) := by
  choose W₀ π hπ using h
  let Wp : Submodule K (∀ i, W i) := Submodule.pi Set.univ W₀
  let πp : Wp →ₗ[K] (∀ i, V i) :=
    { toFun := fun x i => π i ⟨x.1 i, x.2 i (Set.mem_univ i)⟩
      map_add' := fun x y => by
        ext i
        simpa using map_add (π i) ⟨x.1 i, x.2 i (Set.mem_univ i)⟩ ⟨y.1 i, y.2 i (Set.mem_univ i)⟩
      map_smul' := fun c x => by
        ext i
        simpa using map_smul (π i) c ⟨x.1 i, x.2 i (Set.mem_univ i)⟩ }
  refine ⟨Wp, πp, ?_⟩
  intro v
  have hex : ∀ i, ∃ x : W₀ i, π i x = v i := fun i => hπ i (v i)
  choose x hx using hex
  refine ⟨⟨fun i => (x i).1, fun i _ => (x i).2⟩, ?_⟩
  ext i
  exact hx i

private lemma isSubquotient_of_injective
    (K : Type*) [Field K]
    (V W : Type*) [AddCommGroup V] [Module K V] [AddCommGroup W] [Module K W]
    (f : V →ₗ[K] W) (hf : Function.Injective f) :
    IsSubquotient K V W := by
  let e : V ≃ₗ[K] LinearMap.range f := LinearEquiv.ofInjective f hf
  exact ⟨LinearMap.range f, e.symm.toLinearMap, e.symm.surjective⟩

theorem c07_proof :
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
  refine ⟨isSubquotient_trans, isSubquotient_pi, ?_⟩
  intro K _ k H _ _ U R A _ _ _ _ _ _ e ι₁ ι₂ hH hι₁ hι₂
  have hcomp : ∀ i : Fin k, IsSubquotient K (U i) (A i) := by
    intro i
    let f : U i →ₗ[K] A i := (ι₂ i).comp ((LinearMap.range (e i)).subtype.comp (ι₁ i))
    have hf : Function.Injective f :=
      (hι₂ i).comp (Subtype.val_injective.comp (hι₁ i))
    exact isSubquotient_of_injective K (U i) (A i) f hf
  exact isSubquotient_trans K H (∀ i, U i) (∀ i, A i) hH (isSubquotient_pi K k U A hcomp)

end KZDec.Proofs
