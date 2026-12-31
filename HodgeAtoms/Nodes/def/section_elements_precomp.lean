module

public meta import HodgeAtoms.Blueprint.Attr
public import Mathlib.CategoryTheory.Elements

public section

open CategoryTheory

namespace HodgeAtoms.Stack

universe w v₁ v₂ u₁ u₂

/-- The functor from the index category to the category of elements of `P` determined by a
section of `P` along `projection`. The section first lifts to `(projection ⋙ P).Elements`
over the identity of the index category, and `Functor.Elements.precomp` then projects that
lift along `projection`. -/
@[blueprint "section_elements_precomp"]
def sectionElementsPrecomp {C : Type u₁} {D : Type u₂} [Category.{v₁} C] [Category.{v₂} D]
    (projection : C ⥤ D) (P : D ⥤ Type w) (s : (projection ⋙ P).sections) :
    C ⥤ P.Elements :=
  let lift : C ⥤ (projection ⋙ P).Elements :=
    { obj := fun y => (projection ⋙ P).elementsMk y (s.val y)
      map := fun f => Functor.Elements.homMk f (s.property f) }
  lift ⋙ Functor.Elements.precomp projection P

end HodgeAtoms.Stack
