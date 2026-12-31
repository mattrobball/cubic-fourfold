module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.Concepts.«5acaf1165906981cb1c4d238»
public import HodgeAtoms.Nodes.«def».stack_layer.stack_over.of_slice_map

public noncomputable section

open AlgebraicGeometry CategoryTheory
open scoped Bicategory Pseudofunctor.StrongTrans

universe u

namespace HodgeAtoms

variable {S : Scheme.{u}} {T : Grp (Over S)}
  {X : FppfSliceStack S} {A : CoherentGroupPresheafAction (yonedaGrp.obj T) X.val}


/-- The forgetful map from the reparametrized fixed stack, extended to stacks over the base. -/
def ReparametrizedHomotopyFixedData.toOriginalOver [IsFiltered (TorusReparametrizations T)]
    (R : ReparametrizedHomotopyFixedData X A) :
    Stack.StackOver.Hom R.stackOver (Stack.StackOver.ofSlice X.val X.property.1 X.property.2) :=
  let Y := R.colimit.stackification.stack
  Classical.choose (Stack.StackOver.ofSlice_map_exists
    Y.property.1 X.property.1 Y.property.2 X.property.2
    ((stackUnderlying (Scheme.fppfTopology.over S)).map R.toOriginal))

end HodgeAtoms
