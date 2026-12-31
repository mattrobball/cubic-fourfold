module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.low_degree_hodge_classes.low_degree_hodge_dimensions.coherent_dolbeault_comparison.scheme_lft_of_over_complex
public import HodgeConjecture.Lemmas.AlgebraicGeometry.ComplexPoint.Manifold
public import Oka.AnalyticSpace.CohomologyModule
public import Oka.Analytification.GAGA.SheafAnalytification
public import TauCeti.AlgebraicGeometry.Modules.Differentials.Basic
public import TauCeti.Geometry.Manifold.DifferentialForm.Dolbeault.Complex

import HodgeAtoms.Nodes.ROOT.low_degree_hodge_classes.low_degree_hodge_dimensions.analytic_to_dolbeault_cotangent_sheaf.analytic_to_dolbeault_cotangent_sheaf_cohomology_transport
import HodgeAtoms.Nodes.«def».ROOT.nonempty.noether_lefschetz_general.hodge_component.dolbeault_cohomology.dolbeault_canonical_isomorphism_linear
import HodgeConjecture.Lemmas.AlgebraicGeometry.ComplexPoint.ProjectiveHausdorff
import HodgeConjecture.Lemmas.AlgebraicGeometry.ComplexPoint.ProjectiveCompact

@[expose] public section

open AlgebraicGeometry CategoryTheory HodgeAtoms TopologicalSpace
open ComplexAnalytic
open scoped Manifold ContDiff

namespace HodgeAtoms

@[blueprint "analytic_to_dolbeault_cotangent_sheaf"]
theorem analytic_to_dolbeault_cotangent_sheaf
    (X : Over (Spec (CommRingCat.of ℂ))) [AlgebraicGeometry.IsIntegral X.left] [Smooth X.hom]
    [IsProjective X.hom] (d : ℕ) [SmoothOfRelativeDimension d X.hom]
    [IsManifold 𝓘(ℂ, Fin d → ℂ) ω (ComplexPoint X)]
    (hLFT : LocallyOfFiniteType X.hom) (q : ℕ) :
    Nonempty (LocallyRingedSpace.H ((ComplexAnalytic.analytificationModules
      (schemeLFTOfOverComplex X hLFT)).obj
      (X.left.relativeDifferentials ℂ)) q ≃ₗ[ℂ]
        TauCeti.dolbeaultCohomology (Fin d → ℂ) (ComplexPoint X) ℂ 1 q) := by
  let _ : SecondCountableTopology (ComplexPoint X) :=
    ChartedSpace.secondCountable_of_sigmaCompact (Fin d → ℂ) (ComplexPoint X)
  let J := Opens.grothendieckTopology (TopCat.of (ComplexPoint X))
  let _ : (Sheaf.Γ J AddCommGrpCat.{0}).Additive :=
    (constantSheafΓAdj J AddCommGrpCat.{0}).right_adjoint_additive
  obtain ⟨e, he⟩ := analyticToDolbeaultCotangentSheaf_cohomologyTransport X d hLFT q
  let D : _ ≃+ TauCeti.dolbeaultCohomology (Fin d → ℂ) (ComplexPoint X) ℂ 1 q :=
    dolbeaultCohomology_canonicalIsomorphism d 1 q (ComplexPoint X)
  refine ⟨{ toAddEquiv := e.trans D, map_smul' := ?_ }⟩
  intro c x
  change D (e (c • x)) = c • D (e x)
  rw [he c x]
  exact dolbeaultCohomology_canonicalIsomorphism_linear d 1 q (ComplexPoint X) c (e x)

end HodgeAtoms
