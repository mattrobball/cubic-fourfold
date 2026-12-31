module

public meta import HodgeAtoms.Blueprint.Attr
public import Mathlib.CategoryTheory.FiberedCategory.Grothendieck
public import Mathlib.CategoryTheory.Sites.Descent.IsPrestack

public section

open CategoryTheory Opposite Bicategory
open scoped Pseudofunctor.StrongTrans

universe v' v u' u w w'

namespace HodgeAtoms.Stack

section Grothendieck

variable {C : Type u} [Category.{v} C] {F : LocallyDiscrete C ⥤ᵖ Cat.{v', u'}}

/-- The vertical arrow of the Grothendieck category given by an arrow of a fibre. -/
def grothendieckVertical {U : C} {x y : F.obj ⟨U⟩} (θ : x ⟶ y) :
    (⟨U, x⟩ : F.Grothendieck) ⟶ ⟨U, y⟩ :=
  ⟨𝟙 U, (F.mapId ⟨U⟩).hom.toNatTrans.app x ≫ θ⟩

end Grothendieck

end HodgeAtoms.Stack
