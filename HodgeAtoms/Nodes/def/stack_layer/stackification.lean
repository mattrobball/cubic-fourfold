module
public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.def.stack_layer.stack_in_groupoids_on_site
@[expose] public section

open CategoryTheory
open scoped Bicategory Pseudofunctor.StrongTrans

universe u v w z

namespace HodgeAtoms

/-- A stackification of a groupoid-valued pseudofunctor on a site is a map to a stack
that is universal for maps into stacks. -/
@[blueprint "stackification"]
structure Stackification {C : Type u} [Category.{v} C] (J : GrothendieckTopology C)
    (F : LocallyDiscrete Cᵒᵖ ⥤ᵖ Cat.{w, z})
    (hF : ∀ U : Cᵒᵖ, IsGroupoid (F.obj ⟨U⟩)) where
  /-- The stack obtained by stackification. -/
  stack : StackInGroupoidsOn (C := C) J
  /-- The canonical map to the stackification. -/
  η : F ⟶ stack.val
  /-- Maps from the stackification into any stack are equivalent to maps from F. -/
  universal (G : StackInGroupoidsOn (C := C) J) :
    Functor.IsEquivalence (Bicategory.precomp G.val η)

end HodgeAtoms
