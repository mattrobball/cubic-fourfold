module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeConjecture.Definitions.AlgebraicGeometry.ComplexPoint.Basic
public import Mathlib.AlgebraicGeometry.Morphisms.Smooth
import Other.AlgebraicGeometry.ComplexPoint.SmoothConnected

@[expose] public section

open CategoryTheory

namespace HodgeAtoms

/-- The complex points of a smooth integral projective scheme over `ℂ` are connected in
HodgeConjecture's analytic (euclidean) topology on `ComplexPoint`. Projectivity makes the scheme
Noetherian, hence quasi-separated, so the existing connectedness theorem applies. -/
@[blueprint "ROOT.nonempty.general_nonrational.quantum_d_module.poincare_pairing.topological_duality.analytic_manifold_orientation_fundamental_class.complex_points_connected"]
theorem complexPoint_connectedSpace (Y : Over (AlgebraicGeometry.Spec (CommRingCat.of ℂ)))
    [AlgebraicGeometry.IsIntegral Y.left] [AlgebraicGeometry.Smooth Y.hom]
    [AlgebraicGeometry.IsProjective Y.hom] :
    letI : TopologicalSpace (AlgebraicGeometry.ComplexPoint Y) :=
      AlgebraicGeometry.Point.analyticTopology (R := ℂ) (X := Y)
    ConnectedSpace (AlgebraicGeometry.ComplexPoint Y) := by
  have hNoetherian : AlgebraicGeometry.IsNoetherian Y.left :=
    AlgebraicGeometry.isNoetherian_of_isProjective Y
  have hLocallyNoetherian : AlgebraicGeometry.IsLocallyNoetherian Y.left :=
    AlgebraicGeometry.IsNoetherian.toIsLocallyNoetherian
      (X := Y.left) (self := hNoetherian)
  have hQuasiSeparated : QuasiSeparatedSpace Y.left :=
    @AlgebraicGeometry.IsLocallyNoetherian.quasiSeparatedSpace Y.left hLocallyNoetherian
  exact @AlgebraicGeometry.ComplexPoint.connectedSpace Y inferInstance inferInstance
    hQuasiSeparated
end HodgeAtoms
