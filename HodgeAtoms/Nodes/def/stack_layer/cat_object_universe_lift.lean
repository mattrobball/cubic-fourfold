module

public meta import HodgeAtoms.Blueprint.Attr
public import Mathlib.CategoryTheory.Bicategory.Functor.StrictPseudofunctor
public import Mathlib.CategoryTheory.Category.ULift

@[expose] public noncomputable section

open CategoryTheory Bicategory

namespace HodgeAtoms.Stack

universe l v u

attribute [local instance] CategoryTheory.uliftCategory

/-- The universe lift of objects in `Cat`, with the same morphisms. -/
@[blueprint "cat_object_universe_lift"]
def catObjectULift : Cat.{v, u} ⥤ᵖ Cat.{v, max l u} :=
  (StrictPseudofunctor.mk'' (
    { obj C := Cat.of (ULift.{l} C)
      map F := (ULift.downFunctor ⋙ F.toFunctor ⋙ ULift.upFunctor).toCatHom
      map₂ η := NatTrans.toCatHom₂
        (Functor.whiskerLeft ULift.downFunctor (Functor.whiskerRight η.toNatTrans ULift.upFunctor))
      map₂_whisker_left := by
        intros
        ext
        simp
        rfl
      map₂_whisker_right := by
        intro a b c f f' η g
        ext x
        simp [ULift.upFunctor, ULift.downFunctor]
        rfl } :
      StrictPseudofunctorPreCore Cat.{v, u} Cat.{v, max l u})).toPseudofunctor

end HodgeAtoms.Stack
