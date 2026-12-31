module

public import HodgeAtoms.Nodes.«def».stack_layer.object_property_inverse_image
import all HodgeAtoms.Nodes.«def».stack_layer.object_property_inverse_image

public section

open CategoryTheory

namespace HodgeAtoms.Stack

universe w v v' u u'

/-- A fibre object belongs to the inverse image precisely when its image belongs to the
target object property. -/
theorem inverseImage_prop_iff {B : Type u} [Bicategory.{w, v} B]
    {Y Z : Pseudofunctor B Cat.{v', u'}} (f : Y.StrongTrans Z) (P : Z.ObjectProperty)
    (T : B) (y : Y.obj T) :
    (inverseImage f P).prop T y ↔ P.prop T ((f.app T).toFunctor.obj y) := by
  exact Iff.rfl

end HodgeAtoms.Stack
