module

public import HodgeAtoms.Nodes.«def».stack_layer.stack_over.of_slice_map
import all HodgeAtoms.Nodes.«def».stack_layer.stack_over.of_slice_map

public section

open CategoryTheory Opposite AlgebraicGeometry
open scoped Bicategory Pseudofunctor.StrongTrans

universe u

namespace HodgeAtoms.Stack

/-- The directly induced stack morphism commutes strictly with total comparison. -/
theorem StackOver.ofSliceMap_total_eq {S : Scheme.{u}}
    {F H : LocallyDiscrete (Over S)ᵒᵖ ⥤ᵖ Cat.{u, u + 1}}
    (hFG : ∀ U : (Over S)ᵒᵖ, IsGroupoid (F.obj ⟨U⟩))
    (hHG : ∀ U : (Over S)ᵒᵖ, IsGroupoid (H.obj ⟨U⟩))
    (hFS : F.IsStack (Scheme.fppfTopology.over S))
    (hHS : H.IsStack (Scheme.fppfTopology.over S))
    (α : F ⟶ H) :
    Pseudofunctor.CoGrothendieck.map (StackOver.ofSliceMap hFG hHG hFS hHS α).left ⋙
        sliceExtensionTotalComparison H =
      sliceExtensionTotalComparison F ⋙ Pseudofunctor.CoGrothendieck.map α := by
  refine CategoryTheory.Functor.ext (fun _ => rfl) ?_
  intro X Y f
  exact (sliceMap_totalComparison_map α f).trans
    ((Category.comp_id _).symm.trans (Category.id_comp _).symm)

end HodgeAtoms.Stack
