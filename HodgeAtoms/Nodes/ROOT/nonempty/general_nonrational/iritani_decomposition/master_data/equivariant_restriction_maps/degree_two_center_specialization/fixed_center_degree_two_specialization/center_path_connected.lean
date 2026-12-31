module

public meta import HodgeAtoms.Blueprint.Attr
public import Other.AlgebraicGeometry.ComplexPoint.Basic
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.quantum_d_module.poincare_pairing.topological_duality.analytic_manifold_orientation_fundamental_class.complex_points_connected
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.projective_cycle_class.poincare_duality_smooth_targets.component_splitting.components_clopen.component_smooth_integral.irreducibleSpace_of_smooth_connectedSpace
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.projective_cycle_class.poincare_duality_smooth_targets.component_splitting.components_clopen.component_smooth_integral.isReduced_of_smooth
public import HodgeConjecture.Lemmas.AlgebraicGeometry.ComplexPoint.Manifold

public section

open CategoryTheory AlgebraicGeometry

namespace HodgeAtoms

/-- The analytic complex points of a smooth connected projective complex scheme are path connected.
The connectedness is that of the scheme; the conclusion uses the canonical analytic topology on
HodgeConjecture's `ComplexPoint` carrier. -/
@[blueprint "ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.equivariant_restriction_maps.degree_two_center_specialization.fixed_center_degree_two_specialization.center_path_connected"]
theorem smoothConnectedProjectiveComplexPointsPathConnected
    (Y : Over (Spec (CommRingCat.of ℂ))) [Smooth Y.hom] [IsProjective Y.hom]
    [ConnectedSpace Y.left] :
    PathConnectedSpace (AlgebraicGeometry.complexAnalytification.obj Y) := by
  have hIrreducible : IrreducibleSpace Y.left :=
    irreducibleSpace_of_smooth_connectedSpace Y.hom
  have hReduced : AlgebraicGeometry.IsReduced Y.left :=
    isReduced_of_smooth Y.hom
  have hIntegral : AlgebraicGeometry.IsIntegral Y.left :=
    @isIntegral_of_irreducibleSpace_of_isReduced Y.left hReduced hIrreducible
  have hConnected : ConnectedSpace (AlgebraicGeometry.complexAnalytification.obj Y) := by
    change ConnectedSpace (AlgebraicGeometry.ComplexPoint Y)
    exact @HodgeAtoms.complexPoint_connectedSpace Y hIntegral inferInstance inferInstance
  have hLocallyPathConnected :
      LocallyPathConnectedSpace (AlgebraicGeometry.complexAnalytification.obj Y) := by
    change LocallyPathConnectedSpace (AlgebraicGeometry.ComplexPoint Y)
    exact @AlgebraicGeometry.ComplexPoint.locallyPathConnectedSpace Y hIntegral inferInstance
  exact @PathConnectedSpace.of_locallyPathConnectedSpace
    (AlgebraicGeometry.ComplexPoint Y) (Point.analyticTopology (R := ℂ) (X := Y))
    hLocallyPathConnected hConnected

end HodgeAtoms
