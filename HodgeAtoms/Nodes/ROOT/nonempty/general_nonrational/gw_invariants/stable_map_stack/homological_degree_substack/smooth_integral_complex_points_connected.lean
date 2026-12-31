module

public meta import HodgeAtoms.Blueprint.Attr
public import Other.AlgebraicGeometry.ComplexPoint.Basic
public import Other.AlgebraicGeometry.ComplexPoint.SmoothConnected

public section

open CategoryTheory AlgebraicGeometry

namespace HodgeAtoms

/-- The finite-type specialization of HodgeConjecture's ComplexPoint.connectedSpace for the
analytic space of complex points of the use node: finite type gives quasi-separatedness, which HC
assumes. -/
@[blueprint "ROOT.nonempty.general_nonrational.gw_invariants.stable_map_stack.homological_degree_substack.smooth_integral_complex_points_connected"]
theorem smoothIntegralComplexPointsConnected (X : Over (Spec ↧ℂ))
    [LocallyOfFiniteType X.hom] [QuasiCompact X.hom] [IsIntegral X.left] [Smooth X.hom] :
    Nonempty (AlgebraicGeometry.complexAnalytification.obj X) ∧
      ConnectedSpace (AlgebraicGeometry.complexAnalytification.obj X) := by
  have : IsLocallyNoetherian X.left := LocallyOfFiniteType.isLocallyNoetherian X.hom
  exact ⟨(ComplexPoint.connectedSpace X).toNonempty, ComplexPoint.connectedSpace X⟩

end HodgeAtoms
