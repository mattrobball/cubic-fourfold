module
public import HodgeAtoms.Nodes.«def».stack_layer.scheme_stack
import all HodgeAtoms.Nodes.«def».stack_layer.scheme_stack
public section

open CategoryTheory AlgebraicGeometry TauCeti.AlgebraicGeometry

namespace HodgeAtoms.Stack

universe u

/-- The underlying pseudofunctor of the stack of a scheme is its discrete Yoneda pseudofunctor. -/
theorem schemeStack_toSchPseudofunctor (U : Scheme.{u}) :
    (schemeStack U).toSchPseudofunctor =
      CategoryTheory.Pseudofunctor.ofPresheaf.{u + 1} (yoneda.obj U) := by
  rw [schemeStack]
  exact StackInGroupoids.ofSheaf_toSchPseudofunctor _

end HodgeAtoms.Stack
