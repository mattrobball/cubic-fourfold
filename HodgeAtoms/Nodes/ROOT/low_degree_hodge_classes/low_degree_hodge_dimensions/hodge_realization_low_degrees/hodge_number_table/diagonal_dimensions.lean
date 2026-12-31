module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeConjecture.Definitions.AlgebraicGeometry.Hodge.Filtration
public import HodgeConjecture.Lemmas.AlgebraicGeometry.Smooth.AffineRelativeDimension
public import TauCeti.AlgebraicGeometry.Cohomology.Module.Base
public import TauCeti.AlgebraicGeometry.Modules.Differentials.Basic

public section

open AlgebraicGeometry CategoryTheory
open AlgebraicGeometry.ComplexPoint
open TauCeti.AlgebraicGeometry.Scheme.Modules

namespace HodgeAtoms

/-- Algebraic coherent cohomology in degrees zero and one maps linearly to the corresponding
native Hodge pieces; type-compatible duality transports the dimensions to complementary types. -/
@[blueprint "ROOT.low_degree_hodge_classes.low_degree_hodge_dimensions.hodge_realization_low_degrees.hodge_number_table.diagonal_dimensions"]
theorem diagonal_dimensions
    (X : Over (Spec ↧ℂ)) [AlgebraicGeometry.IsIntegral X.left] [Smooth X.hom] [IsProjective X.hom]
    [SmoothOfRelativeDimension 4 X.hom]
    (h00 : letI : X.left.Over (Spec ↧ℂ) := ⟨X.hom⟩
      letI : Module ℂ (Cohomology (SheafOfModules.unit X.left.ringCatSheaf) 0) :=
        AlgebraicGeometry.Scheme.Modules.cohomologyBaseModule ℂ X.left
          (SheafOfModules.unit X.left.ringCatSheaf) 0
      Module.finrank ℂ
      (Cohomology (SheafOfModules.unit X.left.ringCatSheaf) 0) = 1)
    (e00 : letI : X.left.Over (Spec ↧ℂ) := ⟨X.hom⟩
      letI : Module ℂ (Cohomology (SheafOfModules.unit X.left.ringCatSheaf) 0) :=
        AlgebraicGeometry.Scheme.Modules.cohomologyBaseModule ℂ X.left
          (SheafOfModules.unit X.left.ringCatSheaf) 0
      Cohomology (SheafOfModules.unit X.left.ringCatSheaf) 0 ≃ₗ[ℂ]
      hodgePiece X 0 0 0)
    (h11 : letI : X.left.Over (Spec ↧ℂ) := ⟨X.hom⟩
      letI : Module ℂ (Cohomology (letI : (X.left).Over (Spec (CommRingCat.of ℂ)) := ⟨X.hom⟩; (X.left).relativeDifferentials ℂ) 1) :=
        AlgebraicGeometry.Scheme.Modules.cohomologyBaseModule ℂ X.left
          (letI : (X.left).Over (Spec (CommRingCat.of ℂ)) := ⟨X.hom⟩; (X.left).relativeDifferentials ℂ) 1
      Module.finrank ℂ
      (Cohomology (letI : (X.left).Over (Spec (CommRingCat.of ℂ)) := ⟨X.hom⟩; (X.left).relativeDifferentials ℂ) 1) = 1)
    (e11 : letI : X.left.Over (Spec ↧ℂ) := ⟨X.hom⟩
      letI : Module ℂ (Cohomology (letI : (X.left).Over (Spec (CommRingCat.of ℂ)) := ⟨X.hom⟩; (X.left).relativeDifferentials ℂ) 1) :=
        AlgebraicGeometry.Scheme.Modules.cohomologyBaseModule ℂ X.left
          (letI : (X.left).Over (Spec (CommRingCat.of ℂ)) := ⟨X.hom⟩; (X.left).relativeDifferentials ℂ) 1
      Cohomology (letI : (X.left).Over (Spec (CommRingCat.of ℂ)) := ⟨X.hom⟩; (X.left).relativeDifferentials ℂ) 1 ≃ₗ[ℂ]
      hodgePiece X 1 1 2)
    (e04 : hodgePiece X 0 0 0 ≃ₗ[ℂ] hodgePiece X 4 4 8)
    (e13 : hodgePiece X 1 1 2 ≃ₗ[ℂ] hodgePiece X 3 3 6) :
    Module.finrank ℂ (hodgePiece X 0 0 0) = 1 ∧
    Module.finrank ℂ (hodgePiece X 1 1 2) = 1 ∧
    Module.finrank ℂ (hodgePiece X 3 3 6) = 1 ∧
    Module.finrank ℂ (hodgePiece X 4 4 8) = 1 := by
  letI : X.left.Over (Spec ↧ℂ) := ⟨X.hom⟩
  letI : Module ℂ (Cohomology (SheafOfModules.unit X.left.ringCatSheaf) 0) :=
    AlgebraicGeometry.Scheme.Modules.cohomologyBaseModule ℂ X.left
      (SheafOfModules.unit X.left.ringCatSheaf) 0
  letI : Module ℂ (Cohomology
      (letI : (X.left).Over (Spec (CommRingCat.of ℂ)) := ⟨X.hom⟩;
        (X.left).relativeDifferentials ℂ) 1) :=
    AlgebraicGeometry.Scheme.Modules.cohomologyBaseModule ℂ X.left
      (letI : (X.left).Over (Spec (CommRingCat.of ℂ)) := ⟨X.hom⟩;
        (X.left).relativeDifferentials ℂ) 1
  constructor
  · calc
      Module.finrank ℂ (hodgePiece X 0 0 0) =
          Module.finrank ℂ (Cohomology (SheafOfModules.unit X.left.ringCatSheaf) 0) :=
        e00.finrank_eq.symm
      _ = 1 := h00
  constructor
  · calc
      Module.finrank ℂ (hodgePiece X 1 1 2) =
          Module.finrank ℂ (Cohomology
            (letI : (X.left).Over (Spec (CommRingCat.of ℂ)) := ⟨X.hom⟩;
              (X.left).relativeDifferentials ℂ) 1) := e11.finrank_eq.symm
      _ = 1 := h11
  constructor
  · calc
      Module.finrank ℂ (hodgePiece X 3 3 6) =
          Module.finrank ℂ (hodgePiece X 1 1 2) := e13.finrank_eq.symm
      _ = 1 := by
        calc
          Module.finrank ℂ (hodgePiece X 1 1 2) =
              Module.finrank ℂ (Cohomology
                (letI : (X.left).Over (Spec (CommRingCat.of ℂ)) := ⟨X.hom⟩;
                  (X.left).relativeDifferentials ℂ) 1) := e11.finrank_eq.symm
          _ = 1 := h11
  · calc
      Module.finrank ℂ (hodgePiece X 4 4 8) =
          Module.finrank ℂ (hodgePiece X 0 0 0) := e04.finrank_eq.symm
      _ = 1 := by
        calc
          Module.finrank ℂ (hodgePiece X 0 0 0) =
              Module.finrank ℂ (Cohomology (SheafOfModules.unit X.left.ringCatSheaf) 0) :=
            e00.finrank_eq.symm
          _ = 1 := h00

end HodgeAtoms
