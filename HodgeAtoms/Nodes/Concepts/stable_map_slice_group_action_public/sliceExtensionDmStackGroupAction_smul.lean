module

public import HodgeAtoms.Nodes.Concepts.stable_map_slice_group_action

@[expose] public noncomputable section

open CategoryTheory AlgebraicGeometry Limits Opposite
open TauCeti.AlgebraicGeometry HodgeAtoms.Stack
open HodgeAtoms.Nodes.def.stack_layer.slice_extension
open CartesianMonoidalCategory MonoidalCategory
open scoped Bicategory MonObj Pseudofunctor.StrongTrans

namespace HodgeAtoms

universe u



/-- The stack action acts by the descended slice action morphism. -/
theorem sliceExtensionDmStackGroupAction_smul {S : Scheme.{u}} {T : Grp (Over S)}
    {F : LocallyDiscrete (Over S)ᵒᵖ ⥤ᵖ Cat.{u, u + 1}}
    (hG : ∀ U : (Over S)ᵒᵖ, IsGroupoid (F.obj ⟨U⟩))
    (hS : F.IsStack (Scheme.fppfTopology.over S))
    (act : StrictSliceGroupAction T F) :
    (sliceExtensionDmStackGroupAction hG hS act).smul = sliceExtensionActionMorphism hG hS act :=
  rfl

end HodgeAtoms
