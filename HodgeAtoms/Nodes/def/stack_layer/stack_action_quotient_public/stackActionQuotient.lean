module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».stack_layer.stack_action_quotient_descent
public import HodgeAtoms.Nodes.«def».stack_layer.stack_action_quotient
public import HodgeAtoms.Nodes.«def».stack_layer.stack_over.of_slice_public.ofSlice

@[expose] public noncomputable section

open CategoryTheory Opposite AlgebraicGeometry
open scoped Bicategory MonObj

universe u

namespace HodgeAtoms.Stack


/-- The action quotient of a coherent group scheme action on an fppf stack,
given by the category of equivariant maps from fppf torsors. -/
@[blueprint "stack_action_quotient"]
def stackActionQuotient {S : Scheme.{u}} (G : Grp (Over S))
    [IsAffineHom G.X.hom] [Flat G.X.hom] [LocallyOfFinitePresentation G.X.hom]
    (X : FppfSliceStack S) (A : CoherentGroupPresheafAction (yonedaGrp.obj G) X.val) :
    StackOver S :=
  let P := stackActionQuotientSlicePresentation G X A
  let h := stackActionQuotient_isStack G X A P.1 P.2.val P.2.property
  StackOver.ofSlice P.1 h.1 h.2

end HodgeAtoms.Stack
