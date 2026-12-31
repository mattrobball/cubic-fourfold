module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».stack_layer.torus_fixed_forgetful_maps
import all HodgeAtoms.Nodes.«def».stack_layer.torus_fixed_forgetful_maps

/-! # The forgetful map of a homotopy fixed stage -/

public section

open AlgebraicGeometry CategoryTheory
open scoped Bicategory Pseudofunctor.StrongTrans

universe u

namespace HodgeAtoms

variable {S : Scheme.{u}} {T : Grp (Over S)}
  {X : FppfSliceStack S} {A : CoherentGroupPresheafAction (yonedaGrp.obj T) X.val}

/-- The forgetful map of a homotopy fixed stage is the slice extension of the cocone leg. -/
@[blueprint "HodgeAtoms.TorusFixedDiagram.stageToOriginalOver_eq"]
theorem TorusFixedDiagram.stageToOriginalOver_eq (D : TorusFixedDiagram X A)
    (i : TorusReparametrizations T) :
    D.stageToOriginalOver i =
      Stack.StackOver.ofSliceMap (D.diagram.obj ⟨i⟩).property.1 X.property.1
        (D.diagram.obj ⟨i⟩).property.2 X.property.2
        ((stackUnderlying (Scheme.fppfTopology.over S)).map (D.forget.leg i)) := by
  rfl

end HodgeAtoms
