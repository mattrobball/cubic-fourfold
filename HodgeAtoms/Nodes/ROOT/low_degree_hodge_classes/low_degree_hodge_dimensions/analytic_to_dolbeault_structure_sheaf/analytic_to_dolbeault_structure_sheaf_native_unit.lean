module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.low_degree_hodge_classes.low_degree_hodge_dimensions.coherent_dolbeault_comparison.scheme_lft_of_over_complex
public import HodgeConjecture.Lemmas.AlgebraicGeometry.ComplexPoint.Manifold
public import Oka.AnalyticSpace.CohomologyModule
public import Oka.Analytification.GAGA.SheafAnalytification
public import TauCeti.Geometry.Manifold.DifferentialForm.Dolbeault.Complex

import HodgeAtoms.Nodes.«def».ROOT.nonempty.noether_lefschetz_general.hodge_component.dolbeault_cohomology.dolbeault_canonical_isomorphism_linear
import HodgeAtoms.Nodes.ROOT.low_degree_hodge_classes.low_degree_hodge_dimensions.analytic_to_dolbeault_structure_sheaf.analytic_unit_holomorphic_cohomology_transport
import HodgeConjecture.Lemmas.AlgebraicGeometry.ComplexPoint.ProjectiveHausdorff
import HodgeConjecture.Lemmas.AlgebraicGeometry.ComplexPoint.ProjectiveCompact

public section

open AlgebraicGeometry CategoryTheory ComplexAnalytic
open scoped Manifold ContDiff

namespace HodgeAtoms

/-- The Dolbeault comparison for the unit sheaf on the analytification itself. -/
@[blueprint "analytic_to_dolbeault_structure_sheaf_native_unit"]
theorem analytic_to_dolbeault_structure_sheaf_native_unit
    (X : Over (Spec (CommRingCat.of ℂ))) [AlgebraicGeometry.IsIntegral X.left] [Smooth X.hom]
    [IsProjective X.hom] (d : ℕ) [SmoothOfRelativeDimension d X.hom]
    [IsManifold 𝓘(ℂ, Fin d → ℂ) ω (ComplexPoint X)]
    (hLFT : LocallyOfFiniteType X.hom) (q : ℕ) :
    let Z := analytification.obj (schemeLFTOfOverComplex X hLFT)
    Nonempty (LocallyRingedSpace.H (SheafOfModules.unit Z.toLocallyRingedSpace.ringSheaf) q ≃ₗ[ℂ]
      TauCeti.dolbeaultCohomology (Fin d → ℂ) (ComplexPoint X) ℂ 0 q) := by
  let _ : SecondCountableTopology (ComplexPoint X) :=
    ChartedSpace.secondCountable_of_sigmaCompact (Fin d → ℂ) (ComplexPoint X)
  let J := Opens.grothendieckTopology (TopCat.of (ComplexPoint X))
  let Γ := Sheaf.Γ J AddCommGrpCat.{0}
  letI : Γ.Additive := (constantSheafΓAdj J AddCommGrpCat.{0}).right_adjoint_additive
  obtain ⟨e, he⟩ := analyticUnit_holomorphicCohomologyTransport X d hLFT q
  let D : ((Sheaf.Γ J AddCommGrpCat.{0}).rightDerived q).obj
      ((SheafOfModules.toSheaf _).obj (holomorphicFormSheaf d 0 (ComplexPoint X))) ≃+
      TauCeti.dolbeaultCohomology (Fin d → ℂ) (ComplexPoint X) ℂ 0 q :=
    dolbeaultCohomology_canonicalIsomorphism d 0 q (ComplexPoint X)
  refine ⟨{ toAddEquiv := e.trans D, map_smul' := ?_ }⟩
  intro c x
  change D (e (c • x)) = c • D (e x)
  rw [he c x]
  exact dolbeaultCohomology_canonicalIsomorphism_linear d 0 q (ComplexPoint X) c (e x)

end HodgeAtoms
