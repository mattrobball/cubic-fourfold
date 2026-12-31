module

public meta import HodgeAtoms.Blueprint.Attr
import HodgeAtoms.Nodes.ROOT.low_degree_hodge_classes.low_degree_hodge_dimensions.analytic_to_dolbeault_structure_sheaf
import HodgeAtoms.Nodes.ROOT.low_degree_hodge_classes.low_degree_hodge_dimensions.analytic_to_dolbeault_cotangent_sheaf
public import HodgeAtoms.Nodes.ROOT.low_degree_hodge_classes.low_degree_hodge_dimensions.coherent_dolbeault_comparison.scheme_lft_of_over_complex
public import HodgeConjecture.Lemmas.AlgebraicGeometry.ComplexPoint.Manifold
public import Oka.AnalyticSpace.CohomologyModule
public import Oka.Analytification.GAGA.SheafAnalytification
public import TauCeti.AlgebraicGeometry.Modules.Differentials.Basic
public import TauCeti.Geometry.Manifold.DifferentialForm.Dolbeault.Complex

@[expose] public section

open AlgebraicGeometry CategoryTheory HodgeAtoms
open ComplexAnalytic
open scoped Manifold ContDiff

namespace HodgeAtoms

/-- For a smooth projective integral scheme `X` over `ℂ` of relative dimension `d`,
the analytic coherent cohomology groups `H^q(X^an, O_X^an)` and
`H^q(X^an, (Ω¹_X)^an)` of the analytified sheaves are `ℂ`-linearly isomorphic to the
Dolbeault cohomology groups `H^{0,q}` and `H^{1,q}` of the complex manifold `X(ℂ)`. -/
@[blueprint "analytic_to_dolbeault"]
theorem analytic_to_dolbeault
    (X : Over (Spec (CommRingCat.of ℂ))) [AlgebraicGeometry.IsIntegral X.left] [Smooth X.hom]
    [IsProjective X.hom] (d : ℕ) [SmoothOfRelativeDimension d X.hom]
    [IsManifold 𝓘(ℂ, Fin d → ℂ) ω (ComplexPoint X)]
    (hLFT : LocallyOfFiniteType X.hom) (q : ℕ) :
    Nonempty (LocallyRingedSpace.H ((ComplexAnalytic.analytificationModules
      (schemeLFTOfOverComplex X hLFT)).obj
      (SheafOfModules.unit X.left.toLocallyRingedSpace.ringSheaf)) q ≃ₗ[ℂ]
        TauCeti.dolbeaultCohomology (Fin d → ℂ) (ComplexPoint X) ℂ 0 q) ∧
      Nonempty (LocallyRingedSpace.H ((ComplexAnalytic.analytificationModules
      (schemeLFTOfOverComplex X hLFT)).obj
      (X.left.relativeDifferentials ℂ)) q ≃ₗ[ℂ]
        TauCeti.dolbeaultCohomology (Fin d → ℂ) (ComplexPoint X) ℂ 1 q) := by
  exact ⟨analytic_to_dolbeault_structure_sheaf X d hLFT q,
    analytic_to_dolbeault_cotangent_sheaf X d hLFT q⟩

end HodgeAtoms
