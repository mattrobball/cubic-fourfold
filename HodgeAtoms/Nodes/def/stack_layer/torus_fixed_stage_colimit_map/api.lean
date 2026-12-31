module

public import HodgeAtoms.Nodes.«def».stack_layer.torus_fixed_stage_colimit_map
import all HodgeAtoms.Nodes.«def».stack_layer.torus_fixed_stage_colimit_map

public section

open AlgebraicGeometry CategoryTheory Opposite TauCeti.AlgebraicGeometry
open scoped Bicategory Pseudofunctor.StrongTrans

universe u

namespace HodgeAtoms

/-- The extended colimit leg is the extension over `S` of the actual cocone leg. -/
theorem ReparametrizedHomotopyFixedData.stageToColimitOver_def
    {S : Scheme.{u}} {T : Grp (Over S)} [IsFiltered (TorusReparametrizations T)]
    {X : FppfSliceStack S} {A : CoherentGroupPresheafAction (yonedaGrp.obj T) X.val}
    (R : ReparametrizedHomotopyFixedData X A) (i : TorusReparametrizations T) :
    R.stageToColimitOver i =
      Stack.StackOver.ofSliceMap
        (R.stages.diagram.obj ⟨i⟩).property.1 R.colimit.stackification.stack.property.1
        (R.stages.diagram.obj ⟨i⟩).property.2 R.colimit.stackification.stack.property.2
        (R.colimit.cocone.leg i).hom := by
  rfl

end HodgeAtoms
