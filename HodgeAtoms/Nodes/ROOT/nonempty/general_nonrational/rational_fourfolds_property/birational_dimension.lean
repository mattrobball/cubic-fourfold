module

/-
Copyright (c) 2026 The Hodge-atoms contributors.
Released under Apache 2.0 license as described in the file LICENSE.
-/

public meta import HodgeAtoms.Blueprint.Attr
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.rational_fourfolds_property.birational_dimension.open_dimension_invariance
public import Mathlib.AlgebraicGeometry.Birational.Birational
public import Mathlib.Basic.Complex.Basic

@[expose] public section

open CategoryTheory AlgebraicGeometry

@[blueprint "ROOT.nonempty.general_nonrational.rational_fourfolds_property.birational_dimension"]
theorem birational_dimension
    {X X₂ : Scheme} [IsIntegral X] [IsIntegral X₂]
    (s : X ⟶ Spec (CommRingCat.of ℂ))
    (s₂ : X₂ ⟶ Spec (CommRingCat.of ℂ))
    [IsSeparated s] [LocallyOfFiniteType s] [QuasiCompact s]
    [IsSeparated s₂] [LocallyOfFiniteType s₂] [QuasiCompact s₂]
    (h : Scheme.BirationalOver s s₂) :
    ∃ d : ℕ, topologicalKrullDim X = d ∧ topologicalKrullDim X₂ = d := by
  let f := h.partialIso
  have hs : (f.source : Set X).Nonempty := Dense.nonempty f.dense_source
  have ht : (f.target : Set X₂).Nonempty := Dense.nonempty f.dense_target
  obtain ⟨d₁, hX, hsource⟩ :=
    @open_dimension_invariance ℂ inferInstance X inferInstance ⟨s⟩
      (show LocallyOfFiniteType s from inferInstance) (show QuasiCompact s from inferInstance)
      f.source hs
  obtain ⟨d₂, hX₂, htarget⟩ :=
    @open_dimension_invariance ℂ inferInstance X₂ inferInstance ⟨s₂⟩
      (show LocallyOfFiniteType s₂ from inferInstance)
      (show QuasiCompact s₂ from inferInstance) f.target ht
  have hsource_target : topologicalKrullDim f.source = topologicalKrullDim f.target := by
    exact IsHomeomorph.topologicalKrullDim_eq f.iso.hom.homeomorph
      f.iso.hom.homeomorph.isHomeomorph
  have hd : (d₁ : WithBot ℕ∞) = (d₂ : WithBot ℕ∞) := by
    calc
      d₁ = topologicalKrullDim f.source := hsource.symm
      _ = topologicalKrullDim f.target := hsource_target
      _ = d₂ := htarget
  exact ⟨d₁, hX, hX₂.trans hd.symm⟩
