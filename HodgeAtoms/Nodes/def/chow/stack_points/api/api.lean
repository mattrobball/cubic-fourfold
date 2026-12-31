module

public import HodgeAtoms.Nodes.«def».chow.stack_points.api
import all HodgeAtoms.Nodes.«def».chow.stack_points.api

public section

open TauCeti.AlgebraicGeometry

namespace HodgeAtoms.Stack.StackPoints

universe u

/-- The named constructor computes to the original quotient class. -/
theorem mk_eq_quot_mk {X : StackInGroupoids.{u}}
    (a : StackFieldPoint X.toSchPseudofunctor) :
    mk a = (show StackPoints X from Quot.mk _ a) := (rfl)

end HodgeAtoms.Stack.StackPoints
