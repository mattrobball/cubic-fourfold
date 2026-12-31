module

public meta import HodgeAtoms.Blueprint.Attr
public import Mathlib.CategoryTheory.Bicategory.Functor.Cat.ObjectProperty

/-!
# Saturated image of a strong transformation

For pseudofunctors `Y Z` from any bicategory to `Cat` and a strong transformation `f : Y ⟶ Z`,
the property of objects of `Z` given at each `T` by the essential image of `f_T`.
-/

public section

universe w v v' u u'

open CategoryTheory

namespace HodgeAtoms.Stack

/-- Saturated image of a strong transformation `f : Y ⟶ Z` of pseudofunctors to `Cat`: an
object `z` of `Z(T)` satisfies it iff there are an object `y` of `Y(T)` and an isomorphism
`f_T(y) ≅ z`, i.e. `z` lies in the essential image of `f_T`. -/
@[blueprint "def.stack_layer.object_property_saturated_image"]
def saturatedImage {B : Type u} [Bicategory.{w, v} B] {Y Z : Pseudofunctor B Cat.{v', u'}}
    (f : Y.StrongTrans Z) : Z.ObjectProperty where
  prop T := (f.app T).toFunctor.essImage

end HodgeAtoms.Stack
