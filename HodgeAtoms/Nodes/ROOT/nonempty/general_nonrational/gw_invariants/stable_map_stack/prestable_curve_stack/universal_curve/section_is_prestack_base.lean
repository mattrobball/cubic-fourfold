module

public meta import HodgeAtoms.Blueprint.Attr
public import Mathlib.CategoryTheory.Sites.Descent.IsPrestack
public import Mathlib.AlgebraicGeometry.Sites.Fpqc
public import HodgeAtoms.Nodes.def.stack_layer.marked_curve_stack
import HodgeAtoms.Nodes.«def».stack_layer.marked_curve_stack_is_stack

@[expose] public section

open CategoryTheory AlgebraicGeometry

namespace HodgeAtoms.Stack

universe u

/-- The prestack of marked prestable curve families before adjoining an extra section. -/
@[blueprint "section_is_prestack_base"]
theorem markedCurveStack_isPrestack (n : ℕ) :
    (markedCurveStack.{u} n).IsPrestack Scheme.fppfTopology := by
  exact CategoryTheory.Pseudofunctor.IsStack.toIsPrestack
    (self := markedCurveStack_isStack n)

end HodgeAtoms.Stack
