module

public import HodgeAtoms.Nodes.«def».stack_layer.torus_fixed_forgetful_maps_public.toOriginalOver
import all HodgeAtoms.Nodes.«def».stack_layer.torus_fixed_forgetful_maps_public.toOriginalOver
import HodgeAtoms.Nodes.«def».stack_layer.stack_action_quotient_map_forget

public section

open AlgebraicGeometry CategoryTheory
open scoped Bicategory Pseudofunctor.StrongTrans

universe u

namespace HodgeAtoms

/-- The chosen extension of colimit evaluation agrees with the canonical slice map. -/
theorem ReparametrizedHomotopyFixedData.toOriginalOver_iso
    {S : Scheme.{u}} {T : Grp (Over S)} [IsFiltered (TorusReparametrizations T)]
    {X : FppfSliceStack S} {A : CoherentGroupPresheafAction (yonedaGrp.obj T) X.val}
    (R : ReparametrizedHomotopyFixedData X A) :
    let Y := R.colimit.stackification.stack
    Nonempty (@Iso _
      (Pseudofunctor.StrongTrans.homCategory
        (F := R.stackOver.X.toSchPseudofunctor)
        (G := (Stack.StackOver.ofSlice X.val X.property.1 X.property.2).X.toSchPseudofunctor))
      (Stack.StackOver.ofSliceMap Y.property.1 X.property.1 Y.property.2 X.property.2
        R.toOriginal.hom).left R.toOriginalOver.left) := by
  exact Stack.StackOver.ofSliceMap_iso_ofSlice_map_exists
    R.colimit.stackification.stack.property.1 X.property.1
    R.colimit.stackification.stack.property.2 X.property.2 R.toOriginal.hom

end HodgeAtoms
