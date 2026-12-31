module

public import HodgeAtoms.Nodes.«def».stack_layer.pseudofunctor_shrink_homs
import all HodgeAtoms.Nodes.«def».stack_layer.pseudofunctor_shrink_homs

public section

open CategoryTheory Bicategory

universe w w₁ v₁ u₁ v u

namespace HodgeAtoms.Stack

theorem shrinkHoms_mapComp_hom_app {B : Type u₁} [Bicategory.{w₁, v₁} B]
    (Q : B ⥤ᵖ Cat.{v, u}) [∀ b, LocallySmall.{w} (Q.obj b)]
    {a b c : B} (f : a ⟶ b) (g : b ⟶ c) (x : Q.obj a) :
    ((Pseudofunctor.shrinkHoms Q).mapComp f g).hom.toNatTrans.app
        ((ShrinkHoms.functor.{w} (Q.obj a)).obj x) =
      (ShrinkHoms.functor.{w} (Q.obj c)).map ((Q.mapComp f g).hom.toNatTrans.app x) := by
  rfl

end HodgeAtoms.Stack
