module

public import HodgeAtoms.Nodes.«def».stack_layer.cat_universe_lift
import all HodgeAtoms.Nodes.«def».stack_layer.cat_universe_lift

public section

open CategoryTheory Bicategory

namespace HodgeAtoms.Stack

universe w v u

set_option backward.isDefEq.respectTransparency false in
/-- The inverse unit constraint of the strict hom-type lift has identity components: the
strict pseudofunctor `catULift` has `map (𝟙 C)` definitionally equal to the identity functor
on `catULift.obj C`, so its unit constraint is `eqToIso` of that definitional equality. -/
theorem catULift_mapId_inv_app {C : Cat.{v, u}} (y : ULiftHom.{w} C) :
    (catULift.{w}.mapId C).inv.toNatTrans.app y = 𝟙 y := by
  have eqToHom_self : ∀ {C : Type u} [Category.{max v w} C] {X : C} (h : X = X),
      eqToHom h = 𝟙 X := by
    intro C _ X h
    cases h
    rfl
  change ((eqToIso _ : catULift.{w}.map (𝟙 C) ≅ 𝟙 (catULift.{w}.obj C)).inv.toNatTrans.app y =
    𝟙 y)
  simp only [eqToIso.inv, Cat.eqToHom_app]
  exact eqToHom_self _

end HodgeAtoms.Stack
