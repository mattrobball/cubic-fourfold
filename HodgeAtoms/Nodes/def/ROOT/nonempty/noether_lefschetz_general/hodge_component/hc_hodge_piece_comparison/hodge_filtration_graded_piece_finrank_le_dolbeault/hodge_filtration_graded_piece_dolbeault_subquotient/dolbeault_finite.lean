module

public meta import HodgeAtoms.Blueprint.Attr
public import TauCeti.Geometry.Manifold.DifferentialForm.Dolbeault.Complex
public import HodgeConjecture.Lemmas.AlgebraicGeometry.ComplexPoint.Manifold
import HodgeConjecture.Lemmas.AlgebraicGeometry.ComplexPoint.ProjectiveCompact
import HodgeAtoms.Nodes.«def».ROOT.nonempty.noether_lefschetz_general.hodge_component.hodge_decomposition
import HodgeAtoms.Nodes.ROOT.low_degree_hodge_classes.low_degree_hodge_dimensions.complex_points_projective_embedding
import HodgeAtoms.Nodes.«def».ROOT.nonempty.noether_lefschetz_general.hodge_component.hc_hodge_piece_comparison.de_rham_hypercohomology_finite_dimensional
import HodgeAtoms.Nodes.«def».ROOT.nonempty.noether_lefschetz_general.hodge_component.hc_hodge_piece_comparison.singular_to_de_rham_comparison

public section

open AlgebraicGeometry AlgebraicGeometry.ComplexPoint
open scoped Manifold ContDiff

namespace HodgeAtoms

/-- Dolbeault cohomology of the analytic complex points of a smooth projective scheme is
finite-dimensional. -/
@[blueprint "hodge_filtration_graded_piece_dolbeault_subquotient_dolbeault_finite"]
theorem hodgeFiltration_gradedPiece_dolbeault_finite
    (X : CategoryTheory.Over (Spec (CommRingCat.of ℂ)))
    [AlgebraicGeometry.IsIntegral X.left] [Smooth X.hom] [IsProjective X.hom]
    (d : ℕ) [SmoothOfRelativeDimension d X.hom] (p q : ℕ) :
    Module.Finite ℂ (TauCeti.dolbeaultCohomology (Fin d → ℂ) (ComplexPoint X) ℂ p q) := by
  let Y := ComplexPoint X
  letI : IsManifold 𝓘(ℝ, Fin d → ℂ) ∞ Y :=
    IsManifold.restrictScalars ℝ (inferInstance : IsManifold 𝓘(ℂ, Fin d → ℂ) ∞ Y)
  letI : CompactSpace Y := inferInstance
  have hproj := HodgeAtoms.complexPoint_projective_embedding X d
  let T : TopCat := TopCat.of Y
  letI : FiniteDimensional ℂ
      (AlgebraicGeometry.ComplexPoint.DeRhamHypercohomology X ((p + q : ℕ) : ℤ)) :=
    HodgeAtoms.finiteDimensional_deRhamHypercohomology X (p + q)
  letI : FiniteDimensional ℂ
      ((TauCeti.singularCohomologyFunctor (ModuleCat.of ℂ ℂ) ℂ (ModuleCat.of ℂ ℂ)
        (p + q)).obj (Opposite.op T)) :=
    LinearEquiv.finiteDimensional (HodgeAtoms.singularToDeRhamComparison X (p + q)).symm
  obtain ⟨e, _⟩ :=
    (HodgeAtoms.hodgeDecomposition (E := Fin d → ℂ) Y (p + q) hproj).2.1 p q rfl
  haveI : FiniteDimensional ℂ ((HodgeAtoms.deRhamClass (E := Fin d → ℂ) Y).2 p q) :=
    inferInstance
  exact LinearEquiv.finiteDimensional e

end HodgeAtoms
