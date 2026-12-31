module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».stack_layer.quotient_stack
public import HodgeAtoms.Nodes.«def».stack_layer.groupoid_valued
import HodgeAtoms.Nodes.«def».stack_layer.slice_extension.is_groupoid

@[expose] public noncomputable section

open CategoryTheory Limits Opposite AlgebraicGeometry MonoidalCategory CartesianMonoidalCategory
open scoped MonObj Bicategory

universe u

namespace HodgeAtoms.Stack

open QuotientStack

variable {S : Scheme.{u}}

/-- The quotient stack `[P/G]` on all schemes has groupoid fibres. -/
@[blueprint "def.stack_layer.quotient_stack.is_groupoid_valued"]
theorem quotientStack_isGroupoidValued (G P : Over S) [GrpObj G] [ModObj G P] :
    IsGroupoidValued (quotientStack G P) :=
  fun T => sliceExtension_isGroupoid (fun U => by
    change IsGroupoid (QuotientStackObj G P U.unop)
    infer_instance) T

end HodgeAtoms.Stack
