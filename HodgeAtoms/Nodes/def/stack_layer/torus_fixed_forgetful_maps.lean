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

/-- The forgetful map from a homotopy fixed stage, extended to stacks over the base. -/
@[blueprint "torus_fixed_forgetful_maps"]
def TorusFixedDiagram.stageToOriginalOver (D : TorusFixedDiagram X A)
    (i : TorusReparametrizations T) :
    Stack.StackOver.Hom (D.stageOver i) (Stack.StackOver.ofSlice X.val X.property.1 X.property.2) :=
  let Y := D.diagram.obj ⟨i⟩
  Stack.StackOver.ofSliceMap Y.property.1 X.property.1 Y.property.2 X.property.2
    ((stackUnderlying (Scheme.fppfTopology.over S)).map (D.forget.leg i))


end HodgeAtoms
