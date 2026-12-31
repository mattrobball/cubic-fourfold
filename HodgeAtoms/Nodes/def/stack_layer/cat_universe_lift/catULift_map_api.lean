module

public import HodgeAtoms.Nodes.«def».stack_layer.cat_universe_lift

public section

open CategoryTheory Bicategory

namespace HodgeAtoms.Stack

universe w v u

/-- The functor underlying the image of a functor under `catULift`. -/
theorem catULift_map_toFunctor {C D : Cat.{v, u}} (F : C ⟶ D) :
    (catULift.{w}.map F).toFunctor = ULiftHom.down ⋙ F.toFunctor ⋙ ULiftHom.up := rfl

/-- The hom of a functor after applying the universe lift of hom types is the lift of its
underlying hom. -/
theorem catULift_map_map {C D : Cat.{v, u}} (F : C ⟶ D)
    {x y : ULiftHom.{w} C} (f : x ⟶ y) :
    ((catULift.{w}.map F).toFunctor).map f = ULift.up (F.toFunctor.map f.down) := by
  set_option backward.isDefEq.respectTransparency false in
  rfl

/-- The component of the image of a natural transformation under the universe lift of hom
types is the lift of its component. -/
theorem catULift_map₂_app {C D : Cat.{v, u}} {F G : C ⟶ D} (α : F ⟶ G)
    (x : ULiftHom.{w} C) :
    (catULift.{w}.map₂ α).toNatTrans.app x =
      ULift.up (α.toNatTrans.app (ULiftHom.objDown x)) := rfl

/-- The composition constraints of the strict hom-type lift have identity components. -/
theorem catULift_mapComp_hom_app {C D E : Cat.{v, u}} (F : C ⟶ D) (G : D ⟶ E)
    (x : ULiftHom.{w} C) :
    (catULift.{w}.mapComp F G).hom.toNatTrans.app x = 𝟙 _ := rfl

/-- The inverse composition constraints of the strict hom-type lift have identity components. -/
theorem catULift_mapComp_inv_app {C D E : Cat.{v, u}} (F : C ⟶ D) (G : D ⟶ E)
    (x : ULiftHom.{w} C) :
    (catULift.{w}.mapComp F G).inv.toNatTrans.app x = 𝟙 _ := rfl

end HodgeAtoms.Stack
