module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeConjecture.Definitions.AlgebraicGeometry.Hodge.Filtration
public import HodgeConjecture.Lemmas.AlgebraicGeometry.Smooth.AffineRelativeDimension
public import TauCeti.AlgebraicGeometry.Cohomology.Module.Base
public import TauCeti.AlgebraicGeometry.Modules.Differentials.Basic
import HodgeAtoms.Nodes.ROOT.low_degree_hodge_classes.low_degree_hodge_dimensions.hodge_realization_low_degrees.hodge_number_table.diagonal_dimensions
import HodgeAtoms.Nodes.ROOT.low_degree_hodge_classes.low_degree_hodge_dimensions.hodge_realization_low_degrees.hodge_number_table.off_diagonal_vanishing

public section

open AlgebraicGeometry CategoryTheory
open AlgebraicGeometry.ComplexPoint
open TauCeti.AlgebraicGeometry.Scheme.Modules

namespace HodgeAtoms

/-- Algebraic structure-sheaf and cotangent-sheaf cohomology dimensions, with their native linear
comparisons to Hodge pieces, imply the stated diagonal dimensions and off-diagonal vanishing. -/
@[blueprint "ROOT.low_degree_hodge_classes.low_degree_hodge_dimensions.hodge_realization_low_degrees.hodge_number_table"]
theorem hodge_number_table
    (X : Over (Spec ↧ℂ)) [AlgebraicGeometry.IsIntegral X.left] [Smooth X.hom] [IsProjective X.hom]
    [SmoothOfRelativeDimension 4 X.hom]
    (h0 : ∀ q : ℕ, q ≤ 4 →
      letI : X.left.Over (Spec ↧ℂ) := ⟨X.hom⟩
      letI : Module ℂ (Cohomology (SheafOfModules.unit X.left.ringCatSheaf) q) :=
        AlgebraicGeometry.Scheme.Modules.cohomologyBaseModule ℂ X.left
          (SheafOfModules.unit X.left.ringCatSheaf) q
      if q = 0 then
        Module.finrank ℂ
          (Cohomology (SheafOfModules.unit X.left.ringCatSheaf) q) = 1
      else
        Subsingleton (Cohomology (SheafOfModules.unit X.left.ringCatSheaf) q))
    (e0 : ∀ q : ℕ, q ≤ 4 →
      letI : X.left.Over (Spec ↧ℂ) := ⟨X.hom⟩
      letI : Module ℂ (Cohomology (SheafOfModules.unit X.left.ringCatSheaf) q) :=
        AlgebraicGeometry.Scheme.Modules.cohomologyBaseModule ℂ X.left
          (SheafOfModules.unit X.left.ringCatSheaf) q
      Cohomology (SheafOfModules.unit X.left.ringCatSheaf) q ≃ₗ[ℂ]
        hodgePiece X 0 q q)
    (h1 : ∀ q : ℕ, q ≤ 4 →
      letI : X.left.Over (Spec ↧ℂ) := ⟨X.hom⟩
      letI : Module ℂ (Cohomology (letI : (X.left).Over (Spec (CommRingCat.of ℂ)) := ⟨X.hom⟩; (X.left).relativeDifferentials ℂ) q) :=
        AlgebraicGeometry.Scheme.Modules.cohomologyBaseModule ℂ X.left
          (letI : (X.left).Over (Spec (CommRingCat.of ℂ)) := ⟨X.hom⟩; (X.left).relativeDifferentials ℂ) q
      if q = 1 ∨ q = 3 then
        Module.finrank ℂ
          (Cohomology (letI : (X.left).Over (Spec (CommRingCat.of ℂ)) := ⟨X.hom⟩; (X.left).relativeDifferentials ℂ) q) = 1
      else
        Subsingleton (Cohomology (letI : (X.left).Over (Spec (CommRingCat.of ℂ)) := ⟨X.hom⟩; (X.left).relativeDifferentials ℂ) q))
    (e1 : ∀ q : ℕ, q ≤ 4 →
      letI : X.left.Over (Spec ↧ℂ) := ⟨X.hom⟩
      letI : Module ℂ (Cohomology (letI : (X.left).Over (Spec (CommRingCat.of ℂ)) := ⟨X.hom⟩; (X.left).relativeDifferentials ℂ) q) :=
        AlgebraicGeometry.Scheme.Modules.cohomologyBaseModule ℂ X.left
          (letI : (X.left).Over (Spec (CommRingCat.of ℂ)) := ⟨X.hom⟩; (X.left).relativeDifferentials ℂ) q
      Cohomology (letI : (X.left).Over (Spec (CommRingCat.of ℂ)) := ⟨X.hom⟩; (X.left).relativeDifferentials ℂ) q ≃ₗ[ℂ]
        hodgePiece X 1 q (1 + q))
    (conj : ∀ p q : ℤ, 0 ≤ p → p ≤ 4 → 0 ≤ q → q ≤ 4 →
      hodgePiece X p q (p + q) ≃ₛₗ[starRingEnd ℂ] hodgePiece X q p (p + q))
    (dual : ∀ p q : ℤ, 0 ≤ p → p ≤ 4 → 0 ≤ q → q ≤ 4 →
      hodgePiece X p q (p + q) ≃ₗ[ℂ]
        hodgePiece X (4 - p) (4 - q) (8 - p - q)) :
    (Module.finrank ℂ (hodgePiece X 0 0 0) = 1 ∧
      Module.finrank ℂ (hodgePiece X 1 1 2) = 1 ∧
      Module.finrank ℂ (hodgePiece X 3 3 6) = 1 ∧
      Module.finrank ℂ (hodgePiece X 4 4 8) = 1) ∧
    (hodgePiece X 0 2 2 = ⊥ ∧ hodgePiece X 2 0 2 = ⊥ ∧
      hodgePiece X 2 4 6 = ⊥ ∧ hodgePiece X 4 2 6 = ⊥) := by
  have hdiag := diagonal_dimensions X
    (h0 0 (by norm_num)) (e0 0 (by norm_num))
    (h1 1 (by norm_num)) (e1 1 (by norm_num))
    (by simpa using dual 0 0 (by norm_num) (by norm_num) (by norm_num) (by norm_num))
    (by simpa using dual 1 1 (by norm_num) (by norm_num) (by norm_num) (by norm_num))
  have hoff := off_diagonal_vanishing X
    (h0 2 (by norm_num)) (e0 2 (by norm_num))
    (by simpa using conj 0 2 (by norm_num) (by norm_num) (by norm_num) (by norm_num))
    (by simpa using dual 2 0 (by norm_num) (by norm_num) (by norm_num) (by norm_num))
    (by simpa using dual 0 2 (by norm_num) (by norm_num) (by norm_num) (by norm_num))
  exact ⟨hdiag, hoff⟩

end HodgeAtoms
