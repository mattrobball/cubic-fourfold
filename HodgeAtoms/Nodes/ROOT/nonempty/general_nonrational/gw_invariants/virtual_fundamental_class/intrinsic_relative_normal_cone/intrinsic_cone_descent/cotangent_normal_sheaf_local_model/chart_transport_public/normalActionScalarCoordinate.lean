module

public import Mathlib.CategoryTheory.Bicategory.Grothendieck
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.intrinsic_cone_descent.closed_substack_etale_descent.cone_and_action_structures.action_domain

public noncomputable section

open CategoryTheory AlgebraicGeometry Opposite Bicategory
open TauCeti.AlgebraicGeometry
open scoped Pseudofunctor.StrongTrans

namespace HodgeAtoms.Stack


/-- The coordinate of a geometric input for an affine-line action. -/
def normalActionScalarCoordinate {B : Scheme.{0}} {X N : StackInGroupoids.{0}}
    (π : N.toSchPseudofunctor ⟶ X.toSchPseudofunctor)
    (p : X.toSchPseudofunctor ⟶ (schemeStack B).toSchPseudofunctor)
    (z : (HodgeAtoms.Cones.actionDomain X N π p).CoGrothendieck) : Γ(z.base, ⊤) :=
  z.fiber.fst.fst.down.as.appTop (AffineSpace.coord B PUnit.unit)













end HodgeAtoms.Stack
