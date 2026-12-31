module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.Concepts.«5acaf1165906981cb1c4d238»
public import HodgeAtoms.Nodes.«def».stack_layer.stack_over.of_slice_map

public noncomputable section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Opposite TauCeti.AlgebraicGeometry
open scoped Bicategory Pseudofunctor.StrongTrans

universe u

namespace HodgeAtoms

/-- The actual colimit leg, extended from the slice site. -/
@[blueprint "torus_fixed_stage_colimit_map"]
def ReparametrizedHomotopyFixedData.stageToColimitOver
    {S : Scheme.{u}} {T : Grp (Over S)} [IsFiltered (TorusReparametrizations T)]
    {X : FppfSliceStack S} {A : CoherentGroupPresheafAction (yonedaGrp.obj T) X.val}
    (R : ReparametrizedHomotopyFixedData X A) (i : TorusReparametrizations T) :
    Stack.StackOver.Hom (R.stages.stageOver i) R.stackOver :=
  let Y := R.stages.diagram.obj ⟨i⟩
  let L := R.colimit.stackification.stack
  Stack.StackOver.ofSliceMap
    Y.property.1 L.property.1 Y.property.2 L.property.2
    ((stackUnderlying (Scheme.fppfTopology.over S)).map (R.colimit.cocone.leg i))


end HodgeAtoms
