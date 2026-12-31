module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».qrr_twisted_correlator
public import HodgeAtoms.Nodes.«def».qrr_twisted_correlator.api
public import HodgeAtoms.Nodes.«def».qrr_admissible_completion_public.novikovDegree
public import HodgeAtoms.Nodes.«def».qrr_admissible_completion_public.novikovDegree.api
public import HodgeAtoms.Nodes.«def».qrr_normalized_twist.geometry_public.CohomologyRing
public import HodgeAtoms.Nodes.«def».qrr_normalized_twist.twist_data_public.energy
public import HodgeAtoms.Nodes.«def».ROOT.nonempty.noether_lefschetz_general.cup_power.singular_cohomology_gring
public import HodgeAtoms.Nodes.«def».ROOT.nonempty.noether_lefschetz_general.cup_power.graded_cohomology_ring_public.singularCohomologyGAlgebra
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.primary_correlator.external_cup_product.api
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_axioms.divisor_equation.correlator_evaluation.api.dimension
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_axioms.divisor_equation.correlator_evaluation_public.gwVirtualDimension
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes.numerical_quotient_and_effective_monoid_public.effectiveNumericalCurveClasses
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes.represented_stable_map_homology_classes
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.quantum_d_module.novikov_ring.actual_novikov_grading.api
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.euler_entries_restricted.homogeneous_euler_entries.numerical_correlator_degree
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.euler_entries_restricted.fixed_class_polynomiality
public import HodgeAtoms.Nodes.«def».qrr_twisted_correlator.projective_cycle_class_total.api
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.projective_cycle_class
public import HodgeConjecture.Definitions.AlgebraicTopology.Singular.Cohomology
public import HodgeAtoms.Nodes.«def».qrr_twisted_correlator.degree.api

public noncomputable section

open CategoryTheory AlgebraicGeometry AlgebraicTopology TauCeti.AlgebraicGeometry
open AlgebraicTopology.Singular
open scoped DirectSum TensorProduct

namespace HodgeAtoms

open HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes
  (effectiveNumericalCurveClasses numericalTangentFirstChernDegree)

/-- The Novikov degree of a numerical class is twice its numerical tangent first-Chern degree. -/
theorem novikovDegree_eq_two_mul_numericalTangentFirstChernDegree
    (F : SmoothProjectiveComplexVariety)
    (d : effectiveNumericalCurveClasses F.over.hom) :
    QRR.novikovDegree F d =
      2 * @numericalTangentFirstChernDegree ℂ _ F.over.left _ (inferInstanceAs (IsProper F.over.hom))
        (Smooth.exists_smoothOfRelativeDimension F.structureMap).choose
        (by
          have h := (Smooth.exists_smoothOfRelativeDimension F.structureMap).choose_spec
          exact h) d := by
  rw [QRR.novikovDegree_eq_chosenDimension F]
  letI : SmoothOfRelativeDimension (Smooth.exists_smoothOfRelativeDimension F.structureMap).choose
      (F.over.left ↘ Spec (.of ℂ)) :=
    (Smooth.exists_smoothOfRelativeDimension F.structureMap).choose_spec
  letI : IsProper (F.over.left ↘ Spec (.of ℂ)) := inferInstanceAs (IsProper F.over.hom)
  letI : SmoothOfRelativeDimension (Smooth.exists_smoothOfRelativeDimension F.structureMap).choose
      F.over.hom :=
    (Smooth.exists_smoothOfRelativeDimension F.structureMap).choose_spec
  letI : IsProper F.over.hom := inferInstanceAs (IsProper F.structureMap)
  exact actualNovikovGrading_eq_two_mul_numericalTangentFirstChernDegree F.over
    (Smooth.exists_smoothOfRelativeDimension F.structureMap).choose d

end HodgeAtoms
