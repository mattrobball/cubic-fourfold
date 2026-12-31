module
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.decomposition_hodge_equivariance.blowup_hodge_action.tate_twist_same_action.betti_constant_sheaf_complexification_equiv.complex_sheaf_singular_equiv
import all HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.decomposition_hodge_equivariance.blowup_hodge_action.tate_twist_same_action.betti_constant_sheaf_complexification_equiv.complex_sheaf_singular_equiv
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.decomposition_hodge_equivariance.blowup_hodge_action.tate_twist_same_action.betti_constant_sheaf_complexification_equiv.complex_sheaf_singular_equiv.singularHeadComparison
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.decomposition_hodge_equivariance.blowup_hodge_action.tate_twist_same_action.betti_constant_sheaf_complexification_equiv.complex_sheaf_singular_equiv.complexConstantSheafSingularCohomologyAddEquiv.api
public import HodgeAtoms.Nodes.«def».ROOT.nonempty.noether_lefschetz_general.hyperplane_class.hyperplane_cycle_class.cochain_model_comparison
public import HodgeAtoms.Nodes.«def».singular_cohomology_coefficient_change.ulift_comparison

public section

noncomputable section

open CategoryTheory AlgebraicGeometry AlgebraicGeometry.ComplexPoint

namespace HodgeAtoms.TwistInvariance

/-- The complex comparison applies the cochain-model and ULift isomorphisms after the
constant-sheaf to ordinary singular comparison. -/
theorem complexConstantSheafSingularCohomologyEquiv_apply
    (X : Over (Spec (CommRingCat.of ℂ)))
    [AlgebraicGeometry.IsIntegral X.left] [Smooth X.hom] [IsProjective X.hom]
    (n : ℕ) (x : H^n(X; ℂ)) :
    let T : TopCat.{0} := TopCat.of (ComplexPoint X)
    let L := ((cochainModelComparison ℂ T n).toLinearEquiv.trans
      ((HomologicalComplex.homologyFunctor (ModuleCat ℂ) (ComplexShape.up ℕ) n).mapIso
        (singularCochainULiftIso ℂ T).1.symm).toLinearEquiv).toAddEquiv
    complexConstantSheafSingularCohomologyEquiv X n x =
      L (singularHeadComparison ℂ X n x) := by
  intro T L
  rw [complexConstantSheafSingularCohomologyEquiv.eq_def]
  change complexConstantSheafSingularCohomologyAddEquiv X n x =
    L (singularHeadComparison ℂ X n x)
  rw [complexConstantSheafSingularCohomologyAddEquiv_eq_trans]
  exact AddEquiv.trans_apply (singularHeadComparison ℂ X n) L x

end HodgeAtoms.TwistInvariance

end
