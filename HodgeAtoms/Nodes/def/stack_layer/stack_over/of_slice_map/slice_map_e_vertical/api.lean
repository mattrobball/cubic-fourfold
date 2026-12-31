module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».stack_layer.stack_over.of_slice_map
import all HodgeAtoms.Nodes.«def».stack_layer.stack_over.of_slice_map

public section

open CategoryTheory Opposite
open scoped Bicategory Pseudofunctor.StrongTrans

namespace HodgeAtoms.Stack
open HodgeAtoms.Nodes.«def».stack_layer.slice_extension

universe w w' v₁ u₁

/-- Every component of `sliceMapE α` lies over an identity of the base category. -/
theorem sliceMapE_hom_app_vertical {C : Type u₁} [Category.{v₁} C] {S : C}
    {G H : LocallyDiscrete (Over S)ᵒᵖ ⥤ᵖ Cat.{w, w'}} (α : G ⟶ H)
    (A : (sliceExtension G).CoGrothendieck) :
    ∃ h, (totalProj H).map ((sliceMapE α).hom.app A) = eqToHom h :=
  ⟨rfl, (totalProj H).map_id ((Pseudofunctor.CoGrothendieck.map α).obj A.fiber.1)⟩

end HodgeAtoms.Stack
