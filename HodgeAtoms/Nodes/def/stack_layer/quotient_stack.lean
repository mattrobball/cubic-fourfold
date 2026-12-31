module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».stack_layer.quotient_stack.slice
public import HodgeAtoms.Nodes.«def».stack_layer.slice_extension
public import TauCeti.AlgebraicGeometry.Stack.Basic

@[expose] public noncomputable section

open CategoryTheory Limits Opposite AlgebraicGeometry MonoidalCategory CartesianMonoidalCategory
open scoped MonObj Bicategory

universe u

namespace HodgeAtoms.Stack
open HodgeAtoms.Nodes.def.stack_layer.slice_extension

open QuotientStack

variable {S : Scheme.{u}}

/-- The quotient stack `[P/G]` of `G` and `P` over a scheme `S`, as a pseudofunctor on all schemes:
the slice extension of the slice quotient stack `quotientSlice G P` on `Sch/S`. Its objects over a
scheme `T` are a morphism `g : T ⟶ S` and an object of `[P/G]` over `(T, g)`. -/
@[blueprint "def.stack_layer.quotient_stack"]
def quotientStack (G P : Over S) [GrpObj G] [ModObj G P] : TauCeti.AlgebraicGeometry.SchPseudofunctor.{u} :=
  sliceExtension (quotientSlice G P)

end HodgeAtoms.Stack
