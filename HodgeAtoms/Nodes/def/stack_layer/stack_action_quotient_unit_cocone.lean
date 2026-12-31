module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».stack_layer.stack_action_quotient
public import HodgeAtoms.Nodes.«def».stack_layer.stack_action_quotient_descent

/-! # The canonical unit cocone of an action quotient

For a coherent `G`-action on an fppf stack `X`, the slice presentation of `[X/G]` carries the
trivial `G`-action, and faithful equivariant maps from trivial torsors give the canonical
cocone from the action to it. This file defines the cocone and identifies it on objects of the
total category. -/

public noncomputable section

open CategoryTheory Opposite AlgebraicGeometry
open scoped Bicategory MonObj

universe u

namespace HodgeAtoms.Stack

variable {S : Scheme.{u}} (G : Grp (Over S))
  [IsAffineHom G.X.hom] [Flat G.X.hom] [LocallyOfFinitePresentation G.X.hom]

/-- The slice stack presenting the quotient of an fppf stack by a coherent action.
An `abbrev` so that importers can unfold the stack entry of `stackActionQuotientSlicePresentation`. -/
@[blueprint "stack_action_quotient_slice_stack"]
abbrev stackActionQuotientSliceStack (X : FppfSliceStack S)
    (A : CoherentGroupPresheafAction (yonedaGrp.obj G) X.val) : FppfSliceStack S := by
  let P := stackActionQuotientSlicePresentation G X A
  let hP := stackActionQuotient_isStack G X A P.1 P.2.val P.2.property
  exact ⟨P.1, hP.1, hP.2⟩

end HodgeAtoms.Stack
