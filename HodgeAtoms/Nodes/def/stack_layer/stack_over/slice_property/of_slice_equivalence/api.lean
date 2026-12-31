module

public import HodgeAtoms.Nodes.«def».stack_layer.stack_over.slice_property.of_slice_equivalence
import all HodgeAtoms.Nodes.«def».stack_layer.stack_over.slice_property.of_slice_equivalence

public section

open CategoryTheory AlgebraicGeometry TauCeti.AlgebraicGeometry

namespace HodgeAtoms.Stack

universe u

/-- On objects, `StackOver.slicePropertyTotal` forgets the arrow to `S` and the property. -/
theorem StackOver.slicePropertyTotal_obj {S : Scheme.{u}} (X : StackOver S)
    (A : X.sliceProperty.fullsubcategory.CoGrothendieck) :
    (StackOver.slicePropertyTotal X).obj A = ⟨A.base.left, A.fiber.obj⟩ := by
  rfl

/-- On morphisms, `StackOver.slicePropertyTotal` forgets the arrow to `S`: its base component
is the underlying morphism in the base category, up to the object formulas. -/
theorem StackOver.slicePropertyTotal_map_base {S : Scheme.{u}} (X : StackOver S)
    {A B : X.sliceProperty.fullsubcategory.CoGrothendieck} (f : A ⟶ B) :
    ((StackOver.slicePropertyTotal X).map f).base =
      eqToHom (congrArg (fun C : X.X.toSchPseudofunctor.CoGrothendieck => C.base)
        (StackOver.slicePropertyTotal_obj X A)) ≫
      f.base.left ≫
      eqToHom (congrArg (fun C : X.X.toSchPseudofunctor.CoGrothendieck => C.base)
        (StackOver.slicePropertyTotal_obj X B)).symm := by
  rfl

end HodgeAtoms.Stack

