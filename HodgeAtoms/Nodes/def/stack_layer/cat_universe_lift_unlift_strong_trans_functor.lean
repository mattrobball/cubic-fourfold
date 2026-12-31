module

public meta import HodgeAtoms.Blueprint.Attr
public import Mathlib.CategoryTheory.Category.ULift
import Mathlib.CategoryTheory.Bicategory.Basic

@[expose] public noncomputable section

open CategoryTheory Bicategory

namespace HodgeAtoms.Stack

universe w v u

/-- The functor obtained from a functor between the unlifted hom-type categories by downing
the homs. Its object map and the functor laws are those of the original functor. -/
def unliftCatFunctor {C D : Type u} [Category.{v} C] [Category.{v} D]
    (H : ULiftHom.{w} C ⥤ ULiftHom.{w} D) : C ⥤ D :=
  ULiftHom.up ⋙ H ⋙ ULiftHom.down

end HodgeAtoms.Stack
