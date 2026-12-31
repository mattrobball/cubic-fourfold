module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeConjecture.Definitions.AlgebraicGeometry.Hodge.Filtration
public import TauCeti.Geometry.Hodge.Graded
public import TauCeti.Geometry.Manifold.DifferentialForm.Dolbeault.Complex
public import HodgeConjecture.Lemmas.AlgebraicGeometry.ComplexPoint.Manifold

import HodgeAtoms.Nodes.«def».ROOT.nonempty.noether_lefschetz_general.hodge_component.hc_hodge_piece_comparison.hodge_filtration_graded_piece_finrank_le_dolbeault.hodge_filtration_graded_piece_dolbeault_subquotient
import Mathlib.LinearAlgebra.Dimension.StrongRankCondition

@[expose] public section

open AlgebraicGeometry AlgebraicGeometry.ComplexPoint
open scoped Manifold ContDiff

namespace HodgeAtoms

/-- Every associated graded quotient of Hodge filtration in total degree `p + q` has dimension
at most the corresponding Dolbeault cohomology group. This is the termwise bound supplied by the
Hodge-to-de Rham spectral sequence and its Dolbeault description of the first page. -/
@[blueprint "hodge_filtration_graded_piece_finrank_le_dolbeault"]
theorem hodgeFiltration_gradedPiece_finrank_le_dolbeault
    (X : CategoryTheory.Over (Spec (CommRingCat.of ℂ)))
    [AlgebraicGeometry.IsIntegral X.left] [Smooth X.hom] [IsProjective X.hom]
    (d : ℕ) [SmoothOfRelativeDimension d X.hom] (p q : ℕ) :
    Module.finrank ℂ (TauCeti.Hodge.weightGradedComplex
        (fun k : ℤ => hodgeFiltrationComplexSubmodule X (-k) ((p + q : ℕ) : ℤ)) (-(p : ℤ))) ≤
      Module.finrank ℂ
        (TauCeti.dolbeaultCohomology (Fin d → ℂ) (ComplexPoint X) ℂ p q) := by
  obtain ⟨hFinite, S, f, hf⟩ := hodgeFiltration_gradedPiece_dolbeault_subquotient X d p q
  let := hFinite
  exact (LinearMap.finrank_le_finrank_of_surjective hf).trans S.finrank_le

end HodgeAtoms
