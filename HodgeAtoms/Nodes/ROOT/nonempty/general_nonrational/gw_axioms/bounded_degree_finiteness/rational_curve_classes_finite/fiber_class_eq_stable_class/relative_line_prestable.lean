module

public meta import HodgeAtoms.Blueprint.Attr
public import TauCeti.AlgebraicGeometry.Curves.Prestable
public import HodgeConjecture.Definitions.AlgebraicGeometry.ProjectiveSpace
import HodgeAtoms.Nodes.ROOT.low_degree_hodge_classes.hyperplane_powers_nonzero.intersection_number.projective_space_degree.hyperplane_restriction.projective_space_smooth_relative_dimension
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_axioms.bounded_degree_finiteness.rational_curve_classes_finite.fiber_class_eq_stable_class.relative_line_geometrically_connected

@[expose] public section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open TauCeti.AlgebraicGeometry

namespace HodgeAtoms

/-- The relative projective line over any base is a prestable family: it is proper,
geometrically connected, and at worst nodal of relative dimension one. -/
@[blueprint "ROOT.nonempty.general_nonrational.gw_axioms.bounded_degree_finiteness.rational_curve_classes_finite.fiber_class_eq_stable_class.relative_line_prestable"]
theorem relativeLinePrestable (T : Scheme.{0}) :
    PrestableFamily (ProjectiveSpace.toBase (Fin 2) T) := by
  letI : SmoothOfRelativeDimension 1 (ProjectiveSpace.toBase (Fin 2) T) :=
    projective_space_smooth_relative_dimension 1
  letI : GeometricallyConnected (ProjectiveSpace.toBase (Fin 2) T) :=
    relativeLineGeometricallyConnected T
  exact PrestableFamily.of_smooth _

end HodgeAtoms
