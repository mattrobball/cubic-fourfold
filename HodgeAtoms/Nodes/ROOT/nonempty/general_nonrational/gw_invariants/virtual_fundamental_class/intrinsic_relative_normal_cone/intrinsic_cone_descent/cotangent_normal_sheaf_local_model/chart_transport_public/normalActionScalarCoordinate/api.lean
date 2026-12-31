module

public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.intrinsic_cone_descent.cotangent_normal_sheaf_local_model.chart_transport_public.normalActionScalarCoordinate
import all HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.intrinsic_cone_descent.cotangent_normal_sheaf_local_model.chart_transport_public.normalActionScalarCoordinate

public section

open CategoryTheory AlgebraicGeometry Opposite Bicategory
open TauCeti.AlgebraicGeometry
open scoped Pseudofunctor.StrongTrans

namespace HodgeAtoms.Stack

theorem normalActionScalarCoordinate_eq {B : Scheme.{0}} {X N : StackInGroupoids.{0}}
    (π : N.toSchPseudofunctor ⟶ X.toSchPseudofunctor)
    (p : X.toSchPseudofunctor ⟶ (schemeStack B).toSchPseudofunctor)
    (z : (HodgeAtoms.Cones.actionDomain X N π p).CoGrothendieck) :
    normalActionScalarCoordinate π p z =
      z.fiber.fst.fst.down.as.appTop (AffineSpace.coord B PUnit.unit) := by
  rfl

end HodgeAtoms.Stack
