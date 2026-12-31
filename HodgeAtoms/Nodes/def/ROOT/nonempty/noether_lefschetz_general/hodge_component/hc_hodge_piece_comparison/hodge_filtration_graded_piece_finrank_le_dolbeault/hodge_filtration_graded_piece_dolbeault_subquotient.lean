module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeConjecture.Definitions.AlgebraicGeometry.Hodge.Filtration
public import TauCeti.Geometry.Hodge.Graded
public import TauCeti.Geometry.Manifold.DifferentialForm.Dolbeault.Complex
public import HodgeConjecture.Lemmas.AlgebraicGeometry.ComplexPoint.Manifold
import HodgeAtoms.Nodes.«def».ROOT.nonempty.noether_lefschetz_general.hodge_component.hc_hodge_piece_comparison.hodge_filtration_graded_piece_finrank_le_dolbeault.hodge_filtration_graded_piece_dolbeault_subquotient.dolbeault_finite
import HodgeAtoms.Nodes.«def».ROOT.nonempty.noether_lefschetz_general.hodge_component.hc_hodge_piece_comparison.hodge_filtration_graded_piece_finrank_le_dolbeault.hodge_filtration_graded_piece_dolbeault_subquotient.dolbeault_surjection

public section

open AlgebraicGeometry AlgebraicGeometry.ComplexPoint
open scoped Manifold ContDiff

namespace HodgeAtoms

/-- The Hodge-to-de Rham filtration realizes each graded piece as a subquotient of the
corresponding finite-dimensional native Dolbeault group. -/
@[blueprint "hodge_filtration_graded_piece_dolbeault_subquotient"]
theorem hodgeFiltration_gradedPiece_dolbeault_subquotient
    (X : CategoryTheory.Over (Spec (CommRingCat.of ℂ)))
    [AlgebraicGeometry.IsIntegral X.left] [Smooth X.hom] [IsProjective X.hom]
    (d : ℕ) [SmoothOfRelativeDimension d X.hom] (p q : ℕ) :
    let D := TauCeti.dolbeaultCohomology (Fin d → ℂ) (ComplexPoint X) ℂ p q
    Module.Finite ℂ D ∧
      ∃ S : Submodule ℂ D, ∃ f : S →ₗ[ℂ] TauCeti.Hodge.weightGradedComplex
        (fun k : ℤ => hodgeFiltrationComplexSubmodule X (-k) ((p + q : ℕ) : ℤ)) (-(p : ℤ)),
        Function.Surjective f := by
  dsimp only
  refine ⟨?_, ?_⟩
  · exact HodgeAtoms.hodgeFiltration_gradedPiece_dolbeault_finite X d p q
  · exact HodgeAtoms.hodgeFiltration_gradedPiece_dolbeault_surjection X d p q

end HodgeAtoms
