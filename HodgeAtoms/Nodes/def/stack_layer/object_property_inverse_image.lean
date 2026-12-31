module

public meta import HodgeAtoms.Blueprint.Attr
public import Mathlib.CategoryTheory.Bicategory.Functor.Cat.ObjectProperty

/-!
# Inverse image of a property of objects along a strong transformation

For pseudofunctors `Y Z` from any bicategory to `Cat` and a strong transformation `f : Y ⟶ Z`,
a property `P` of objects of `Z` pulls back to the property of objects of `Y` given at each
`T` by `y ↦ P_T (f_T y)`.
-/

@[expose] public section

universe w v v' u u'

open CategoryTheory

namespace HodgeAtoms.Stack

/-- Inverse image of a property of objects along a strong transformation `f : Y ⟶ Z` of
pseudofunctors to `Cat`: an object `y` of `Y(T)` satisfies `f*P` iff `f_T(y)` satisfies `P`
in `Z(T)`. -/
@[blueprint "def.stack_layer.object_property_inverse_image"]
def inverseImage {B : Type u} [Bicategory.{w, v} B] {Y Z : Pseudofunctor B Cat.{v', u'}}
    (f : Y.StrongTrans Z) (P : Z.ObjectProperty) : Y.ObjectProperty where
  prop T := (P.prop T).inverseImage (f.app T).toFunctor

end HodgeAtoms.Stack
