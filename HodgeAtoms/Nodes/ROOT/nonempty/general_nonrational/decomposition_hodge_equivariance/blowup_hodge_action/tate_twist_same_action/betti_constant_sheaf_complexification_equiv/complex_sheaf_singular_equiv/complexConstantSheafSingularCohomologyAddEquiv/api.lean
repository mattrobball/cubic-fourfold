module

import all HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.decomposition_hodge_equivariance.blowup_hodge_action.tate_twist_same_action.betti_constant_sheaf_complexification_equiv.complex_sheaf_singular_equiv.complexConstantSheafSingularCohomologyAddEquiv

public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.decomposition_hodge_equivariance.blowup_hodge_action.tate_twist_same_action.betti_constant_sheaf_complexification_equiv.complex_sheaf_singular_equiv.singularHeadComparison
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.decomposition_hodge_equivariance.blowup_hodge_action.tate_twist_same_action.betti_constant_sheaf_complexification_equiv.complex_sheaf_singular_equiv.complexConstantSheafSingularCohomologyAddEquiv_public.complexConstantSheafSingularCohomologyAddEquiv
public import HodgeAtoms.Nodes.«def».ROOT.nonempty.noether_lefschetz_general.hyperplane_class.hyperplane_cycle_class.cochain_model_comparison
public import HodgeAtoms.Nodes.«def».singular_cohomology_coefficient_change.ulift_comparison
import all HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.decomposition_hodge_equivariance.blowup_hodge_action.tate_twist_same_action.betti_constant_sheaf_complexification_equiv.complex_sheaf_singular_equiv.complexConstantSheafSingularCohomologyAddEquiv_public.complexConstantSheafSingularCohomologyAddEquiv

public section

noncomputable section

open CategoryTheory AlgebraicGeometry AlgebraicGeometry.ComplexPoint

namespace HodgeAtoms.TwistInvariance

/-- The additive comparison factors through ordinary singular cohomology and then
uses the cochain-model and ULift isomorphisms. -/
theorem complexConstantSheafSingularCohomologyAddEquiv_eq_trans
    (X : Over (Spec (CommRingCat.of ℂ)))
    [AlgebraicGeometry.IsIntegral X.left] [Smooth X.hom] [IsProjective X.hom] (n : ℕ) :
    let T : TopCat.{0} := TopCat.of (ComplexPoint X)
    let L := ((cochainModelComparison ℂ T n).toLinearEquiv.trans
      ((HomologicalComplex.homologyFunctor (ModuleCat ℂ) (ComplexShape.up ℕ) n).mapIso
        (singularCochainULiftIso ℂ T).1.symm).toLinearEquiv).toAddEquiv
    complexConstantSheafSingularCohomologyAddEquiv X n =
      (singularHeadComparison ℂ X n).trans L := by
  intro T L
  rw [singularHeadComparison.eq_def]
  exact complexConstantSheafSingularCohomologyAddEquiv.eq_def X n

end HodgeAtoms.TwistInvariance

end
