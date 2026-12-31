module

public import HodgeAtoms.Nodes.«def».stack_layer.cat_universe_lift_strong_trans

public section

open CategoryTheory Bicategory
open scoped Pseudofunctor.StrongTrans

namespace HodgeAtoms.Stack

universe w v u w₁ v₁ u₁

/-- The component of `liftStrongTrans η` at `a` is the universe lift of `η.app a`. -/
theorem liftStrongTrans_app {B : Type u₁} [Bicategory.{w₁, v₁} B]
    {F G : B ⥤ᵖ Cat.{v, u}} (η : F ⟶ G) (a : B) :
    (liftStrongTrans η).app a = catULift.map (η.app a) := rfl

/-- The naturality isomorphism of `liftStrongTrans η` at `f` is obtained by lifting
`η.naturality f`, with the `catULift` composition isomorphisms. -/
theorem liftStrongTrans_naturality {B : Type u₁} [Bicategory.{w₁, v₁} B]
    {F G : B ⥤ᵖ Cat.{v, u}} (η : F ⟶ G) {a b : B} (f : a ⟶ b) :
    (liftStrongTrans η).naturality f =
      (catULift.mapComp _ _).symm ≪≫ catULift.map₂Iso (η.naturality f) ≪≫
        catULift.mapComp _ _ := rfl

end HodgeAtoms.Stack
