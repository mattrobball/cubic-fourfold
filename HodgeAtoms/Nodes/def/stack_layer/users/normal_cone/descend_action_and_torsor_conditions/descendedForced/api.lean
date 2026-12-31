module

public import HodgeAtoms.Nodes.«def».stack_layer.users.normal_cone.descend_action_and_torsor_conditions.descendedForced
import all HodgeAtoms.Nodes.«def».stack_layer.users.normal_cone.descend_action_and_torsor_conditions.descendedForced

public section

universe w v u

open CategoryTheory CategoryTheory.Limits Opposite

namespace HodgeAtoms.Stack

variable {C : Type u} [Category.{v} C]

/-- Unfolding equation for `descendedForced`. -/
theorem descendedForced_def (J : GrothendieckTopology C) (A : Sheaf J AddCommGrpCat.{w}) {U : C}
    (R : Sieve U) (carrier : Sheaf (J.over U) (Type w))
    (localTorsor : ∀ (f : R.arrows.category),
      Sheaf.Torsor ((abelianSheafToGrpSheaf (J.over f.obj.left)).obj (A.over f.obj.left)))
    (carrierIso : ∀ (f : R.arrows.category),
      (J.overMapPullback (Type w) f.obj.hom).obj carrier ≅ (localTorsor f).sheaf)
    {Z : Over U} (hZ : R.arrows Z.hom)
    (aZ : (A.over Z.left).obj.obj (op (Over.mk (𝟙 Z.left))))
    (pZ : carrier.obj.obj (op Z)) :
    descendedForced J A R carrier localTorsor carrierIso hZ aZ pZ =
      carrier.obj.map
          (((Over.isoMk (Iso.refl Z.left) rfl) :
            (Over.map Z.hom).obj (Over.mk (𝟙 Z.left)) ≅ Z).inv.op)
        ((carrierIso (R.arrows.categoryMk Z.hom hZ)).inv.hom.app (op (Over.mk (𝟙 Z.left)))
          (abelianSheafToGrpSheafObjEquiv (A.over Z.left) (op (Over.mk (𝟙 Z.left)))
              (Multiplicative.ofAdd aZ) •
            (carrierIso (R.arrows.categoryMk Z.hom hZ)).hom.hom.app (op (Over.mk (𝟙 Z.left)))
              (carrier.obj.map
                (((Over.isoMk (Iso.refl Z.left) rfl) :
                  (Over.map Z.hom).obj (Over.mk (𝟙 Z.left)) ≅ Z).hom.op) pZ))) := by
  rfl

end HodgeAtoms.Stack
