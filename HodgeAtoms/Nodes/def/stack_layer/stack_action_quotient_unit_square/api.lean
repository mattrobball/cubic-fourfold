module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».stack_layer.stack_action_quotient_unit_square
import all HodgeAtoms.Nodes.«def».stack_layer.stack_action_quotient_unit_square

public section

open CategoryTheory AlgebraicGeometry TauCeti.AlgebraicGeometry

namespace HodgeAtoms.Stack

universe u

/-- Object formula for `schemeStackTotalFunctor`. -/
theorem schemeStackTotalFunctor_obj (S : Scheme.{u})
    (x : (schemeStack S).toSchPseudofunctor.CoGrothendieck) :
    (schemeStackTotalFunctor S).obj x = Over.mk (show x.base ⟶ S from x.fiber.down.as) := by
  rfl

end HodgeAtoms.Stack
