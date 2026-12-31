module

public meta import HodgeAtoms.Blueprint.Attr
public import Other.AlgebraicGeometry.Hodge.Filtration
public import Other.AlgebraicGeometry.Cohomology.SingularComparison
public import TauCeti.AlgebraicTopology.Cohomology.Basic
public import HodgeAtoms.Nodes.«def».ROOT.nonempty.noether_lefschetz_general.hyperplane_class.hyperplane_cycle_class.cochain_model_comparison
public import HodgeAtoms.Nodes.«def».singular_cohomology_coefficient_change.ulift_comparison
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.decomposition_hodge_equivariance.blowup_hodge_action.tate_twist_same_action.betti_constant_sheaf_complexification_equiv.complex_sheaf_singular_equiv

import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.decomposition_hodge_equivariance.blowup_hodge_action.tate_twist_same_action.betti_constant_sheaf_complexification_equiv.coefficient_map_compatibility.presheaf_coefficient_map
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.decomposition_hodge_equivariance.blowup_hodge_action.tate_twist_same_action.betti_constant_sheaf_complexification_equiv.coefficient_map_compatibility.constant_sheaf_to_raw
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.decomposition_hodge_equivariance.blowup_hodge_action.tate_twist_same_action.betti_constant_sheaf_complexification_equiv.coefficient_map_compatibility.raw_to_betti
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.decomposition_hodge_equivariance.blowup_hodge_action.tate_twist_same_action.betti_constant_sheaf_complexification_equiv.complex_sheaf_singular_equiv.api
public import HodgeAtoms.Nodes.«def».ROOT.nonempty.noether_lefschetz_general.complex_coefficients.coefficient_map_public.rationalToComplexBettiCoefficients

@[expose] public section

noncomputable section

open CategoryTheory AlgebraicGeometry AlgebraicGeometry.ComplexPoint

namespace HodgeAtoms.TwistInvariance

/- The coefficient map on constant-sheaf cohomology is the singular coefficient-change map
under the canonical rational and complex comparisons. -/
@[blueprint "betti_constant_sheaf_complexification_equiv.coefficient_map_compatibility"]
theorem rationalToComplexSheafCoefficientCompatibility
    (X : Over (Spec (CommRingCat.of ℂ)))
    [AlgebraicGeometry.IsIntegral X.left] [Smooth X.hom] [IsProjective X.hom]
    [T2Space (ComplexPoint X)]
    [∀ U : TopologicalSpace.Opens (ComplexPoint X), ParacompactSpace U]
    (n : ℕ) :
    letI : Module ℚ (H^n(X; ℂ)) := Module.compHom _ (algebraMap ℚ ℂ)
    let T : TopCat.{0} := TopCat.of (ComplexPoint X)
    let eULiftQ :=
      ((HomologicalComplex.homologyFunctor (ModuleCat ℚ) (ComplexShape.up ℕ) n).mapIso
        (singularCochainULiftIso ℚ T).1).toLinearEquiv
    let eQ := (rationalCohomologyLinearEquivSingularCohomology X n).trans
      ((cochainModelComparison ℚ T n).toLinearEquiv.trans eULiftQ.symm)
    let eC := complexConstantSheafSingularCohomologyEquiv X n
    let g : H^n(X; ℚ) →+ H^n(X; ℂ) :=
      (hypercohomologyAddEquivConstantCohomology ℂ X n).toAddMonoidHom.comp
        (fieldToComplexCohomology ℚ X n)
    ∀ x : H^n(X; ℚ),
      eC (g x) =
        ((rationalToComplexBettiCoefficients T).1.2.1 n).hom (eQ x) := by
  intro T eULiftQ eQ eC g x
  obtain ⟨a, hValues, hAug⟩ := exists_rationalToComplexSingularCochainPresheafMap X
  have hSheaf := constantSheafToRawSingularCohomology_map X n a hAug x
  have hBetti := rawSingularToBettiCohomology_map T n a hValues
    (rationalCohomologyLinearEquivSingularCohomology X n x)
  rw [coe_rationalCohomologyLinearEquivSingularCohomology, ← hSheaf,
    AddEquiv.symm_apply_apply] at hBetti
  change complexConstantSheafSingularCohomologyEquiv X n (g x) = _
  rw [complexConstantSheafSingularCohomologyEquiv_apply]
  set_option maxRecDepth 1024 in
    simpa only [g, eQ, eULiftQ, AddMonoidHom.comp_apply, AddEquiv.toAddMonoidHom,
      LinearEquiv.coe_toAddEquiv, LinearEquiv.trans_apply,
      coe_rationalCohomologyLinearEquivSingularCohomology] using! hBetti

end HodgeAtoms.TwistInvariance

end
