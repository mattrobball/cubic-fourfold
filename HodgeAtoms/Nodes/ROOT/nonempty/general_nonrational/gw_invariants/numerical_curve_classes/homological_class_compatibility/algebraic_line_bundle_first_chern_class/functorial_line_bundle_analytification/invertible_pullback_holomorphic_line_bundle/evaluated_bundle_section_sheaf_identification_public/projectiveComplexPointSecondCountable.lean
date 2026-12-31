module

public meta import HodgeAtoms.Blueprint.Attr
import HodgeAtoms.Nodes.«def».general_analytic_line_bundle_of_invertible_sheaf
public import HodgeAtoms.Nodes.«def».projective_variety
public import HodgeConjecture.Lemmas.AlgebraicGeometry.ComplexPoint.ProjectiveHausdorff

@[expose] public section

open AlgebraicGeometry CategoryTheory TopologicalSpace Opposite
open TopologicalSpace.Opens
open scoped Manifold ContDiff

namespace HodgeAtoms

/-- Projectivity supplies the finite-type and quasi-compact hypotheses of the existing
second-countability result for the analytic complex-point topology. -/
@[blueprint "ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes.homological_class_compatibility.algebraic_line_bundle_first_chern_class.functorial_line_bundle_analytification.invertible_pullback_holomorphic_line_bundle.evaluated_bundle_section_sheaf_identification.support1"]
theorem projectiveComplexPointSecondCountable
    (Y : Over (Spec ↧ℂ))
    (hprojective : «def.projective_variety» Y.left Y.hom) :
    SecondCountableTopology (ComplexPoint Y) := by
  let : IsProjective Y.hom := hprojective.2
  exact generalAnalyticLineBundle_finite_type_second_countable Y


end HodgeAtoms
