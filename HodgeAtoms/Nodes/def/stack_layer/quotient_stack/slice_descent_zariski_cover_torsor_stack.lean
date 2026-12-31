module
public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».stack_layer.quotient_stack.slice
public import Mathlib.AlgebraicGeometry.Sites.BigZariski
public import Mathlib.CategoryTheory.Sites.Descent.IsStack
import HodgeAtoms.Nodes.«def».stack_layer.quotient_stack.slice_is_prestack_zariski
import HodgeAtoms.Nodes.«def».stack_layer.quotient_stack.slice_descent_zariski_cover_torsor_stack_effective_descent
public section

open CategoryTheory Limits AlgebraicGeometry

universe u

namespace HodgeAtoms.Stack

variable {S : Scheme.{u}}

/-- The quotient by a group of a terminal target is the stack of its torsors. -/
@[blueprint "slice_descent_zariski_cover_torsor_stack"]
theorem quotientSlice_terminal_isStack_zariski (G : Over S) [GrpObj G]
    {Q : Over S} (hQ : IsTerminal Q) [ModObj G Q] :
    (quotientSlice G Q).IsStack (Scheme.zariskiTopology.over S) := by
  refine {
    toIsPrestack := quotientSlice_isPrestack_zariski G Q
    essSurj_of_sieve := ?_ }
  intro T R hR
  exact quotientSlice_terminal_essSurj_zariski G hQ R hR

end HodgeAtoms.Stack
