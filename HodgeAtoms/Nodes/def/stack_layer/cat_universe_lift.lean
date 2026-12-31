module

public meta import HodgeAtoms.Blueprint.Attr
public import Mathlib.CategoryTheory.Bicategory.Functor.StrictPseudofunctor
public import Mathlib.CategoryTheory.Category.ULift

/-!
# The universe lift of hom types, as a pseudofunctor on `Cat`

`catULift.{w}` sends a category `C` (objects in `Type u`, morphisms in `Type v`) to `ULiftHom.{w} C`
(same objects, morphisms lifted to `Type (max v w)`), a functor `F` to
`ULiftHom.down ⋙ F ⋙ ULiftHom.up`, and a natural transformation to its whiskering. It is a strict
pseudofunctor `Cat.{v, u} ⥤ᵖ Cat.{max v w, u}`. The case used for stacks is
`Cat.{u, u+1} ⥤ᵖ Cat.{u+1, u+1}` (`w = u + 1`).
-/

@[expose] public noncomputable section

open CategoryTheory Bicategory

namespace HodgeAtoms.Stack

universe w v u

/-- The universe lift of hom types, the strict pseudofunctor `Cat.{v, u} ⥤ᵖ Cat.{max v w, u}`
sending a category `C` to `ULiftHom.{w} C`, a functor `F` to `ULiftHom.down ⋙ F ⋙ ULiftHom.up`,
and a natural transformation to its whiskering. -/
@[blueprint "def.stack_layer.cat_universe_lift"]
def catULift : Cat.{v, u} ⥤ᵖ Cat.{max v w, u} :=
  (StrictPseudofunctor.mk'' (
    { obj C := Cat.of (ULiftHom.{w} C)
      map F := (ULiftHom.down ⋙ F.toFunctor ⋙ ULiftHom.up).toCatHom
      map₂ η := NatTrans.toCatHom₂
        (Functor.whiskerLeft ULiftHom.down (Functor.whiskerRight η.toNatTrans ULiftHom.up))
      map₂_whisker_left := by
        intros
        ext
        simp
        exact (Category.id_comp _).symm
      map₂_whisker_right := by
        intros
        ext
        simp
        exact (Category.id_comp _).symm } :
      StrictPseudofunctorPreCore Cat.{v, u} Cat.{max v w, u})).toPseudofunctor

end HodgeAtoms.Stack
