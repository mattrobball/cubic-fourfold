module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeConjecture.Definitions.AlgebraicGeometry.Hodge.Filtration
public import HodgeConjecture.Lemmas.AlgebraicGeometry.Smooth.AffineRelativeDimension
public import TauCeti.AlgebraicGeometry.Cohomology.Module.Base

public section

open AlgebraicGeometry CategoryTheory
open AlgebraicGeometry.ComplexPoint
open TauCeti.AlgebraicGeometry.Scheme.Modules

namespace HodgeAtoms

/-- Algebraic structure-sheaf cohomology in degree two maps linearly to the `(0,2)` Hodge piece;
conjugation and type-compatible duality transport its vanishing. -/
@[blueprint "ROOT.low_degree_hodge_classes.low_degree_hodge_dimensions.hodge_realization_low_degrees.hodge_number_table.off_diagonal_vanishing"]
theorem off_diagonal_vanishing
    (X : Over (Spec ↧ℂ)) [AlgebraicGeometry.IsIntegral X.left] [Smooth X.hom] [IsProjective X.hom]
    [SmoothOfRelativeDimension 4 X.hom]
    (h02 : Subsingleton
      (Cohomology (SheafOfModules.unit X.left.ringCatSheaf) 2))
    (e02 : letI : X.left.Over (Spec ↧ℂ) := ⟨X.hom⟩
      letI : Module ℂ (Cohomology (SheafOfModules.unit X.left.ringCatSheaf) 2) :=
        AlgebraicGeometry.Scheme.Modules.cohomologyBaseModule ℂ X.left
          (SheafOfModules.unit X.left.ringCatSheaf) 2
      Cohomology (SheafOfModules.unit X.left.ringCatSheaf) 2 ≃ₗ[ℂ]
      hodgePiece X 0 2 2)
    (conj : hodgePiece X 0 2 2 ≃ₛₗ[starRingEnd ℂ] hodgePiece X 2 0 2)
    (dual20 : hodgePiece X 2 0 2 ≃ₗ[ℂ] hodgePiece X 2 4 6)
    (dual02 : hodgePiece X 0 2 2 ≃ₗ[ℂ] hodgePiece X 4 2 6) :
    hodgePiece X 0 2 2 = ⊥ ∧ hodgePiece X 2 0 2 = ⊥ ∧
    hodgePiece X 2 4 6 = ⊥ ∧ hodgePiece X 4 2 6 = ⊥ := by
  have hSub02 : Subsingleton (hodgePiece X 0 2 2) := e02.surjective.subsingleton
  have hSub20 : Subsingleton (hodgePiece X 2 0 2) := conj.surjective.subsingleton
  have hSub24 : Subsingleton (hodgePiece X 2 4 6) := dual20.surjective.subsingleton
  have hSub42 : Subsingleton (hodgePiece X 4 2 6) := dual02.surjective.subsingleton
  refine ⟨?_, ?_, ?_, ?_⟩
  · exact (Submodule.eq_bot_iff _).mpr fun x hx =>
      congrArg Subtype.val (Subsingleton.elim (⟨x, hx⟩ : hodgePiece X 0 2 2) 0)
  · exact (Submodule.eq_bot_iff _).mpr fun x hx =>
      congrArg Subtype.val (Subsingleton.elim (⟨x, hx⟩ : hodgePiece X 2 0 2) 0)
  · exact (Submodule.eq_bot_iff _).mpr fun x hx =>
      congrArg Subtype.val (Subsingleton.elim (⟨x, hx⟩ : hodgePiece X 2 4 6) 0)
  · exact (Submodule.eq_bot_iff _).mpr fun x hx =>
      congrArg Subtype.val (Subsingleton.elim (⟨x, hx⟩ : hodgePiece X 4 2 6) 0)

end HodgeAtoms
