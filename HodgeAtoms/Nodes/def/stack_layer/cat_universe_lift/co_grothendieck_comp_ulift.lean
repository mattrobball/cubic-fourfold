module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».stack_layer.cat_universe_lift
public import Mathlib.CategoryTheory.Bicategory.Grothendieck
import HodgeAtoms.Nodes.«def».stack_layer.cat_universe_lift.api
import HodgeAtoms.Nodes.«def».stack_layer.cat_universe_lift.catULift_map_api
import HodgeAtoms.Nodes.«def».stack_layer.lift_strong_trans_iso

public section

open CategoryTheory Opposite Bicategory

namespace HodgeAtoms.Stack

universe u v

set_option backward.isDefEq.respectTransparency false in
/-- The functor on contravariant Grothendieck constructions induced by composing with the
hom-universe lift: identity on base objects, base morphisms and fibre objects, `ULift.up`
on fibre morphisms. -/
@[blueprint "co_grothendieck_comp_ulift"]
def coGrothendieckCompULift {𝒮 : Type u} [Category.{v} 𝒮]
    (F : LocallyDiscrete 𝒮ᵒᵖ ⥤ᵖ Cat.{0, 1}) :
    F.CoGrothendieck ⥤ (F.comp catULift.{1}).CoGrothendieck where
  obj X := ⟨X.base, X.fiber⟩
  map φ := ⟨φ.base, ULift.up φ.fiber⟩
  map_id X := by
    ext1
    · rfl
    · simp only [Pseudofunctor.CoGrothendieck.categoryStruct_id_fiber,
        Pseudofunctor.comp_mapId, eqToHom_refl]
      change ULift.up _ = ULift.up _
      rw [ULift.up_inj]
      simp only [Iso.trans_inv, Cat.Hom₂.comp_app]
      rw [catULift_mapId_inv_app]
      simp [ULiftHom.objDown, Functor.mapIso_inv, PrelaxFunctor.mapFunctor_map,
        catULift_map₂_app]
      change _ = _ ≫ 𝟙 _
      simp
  map_comp {X Y Z} φ ψ := by
    have hmapcomp : ((F.comp catULift.{1}).map φ.base.op.toLoc).toFunctor.map (ULift.up ψ.fiber) =
        ULift.up ((F.map φ.base.op.toLoc).toFunctor.map ψ.fiber) :=
      catULift_map_map (F.map φ.base.op.toLoc) (ULift.up ψ.fiber)
    ext1
    · rfl
    · simp only [Pseudofunctor.CoGrothendieck.categoryStruct_comp_fiber,
        Pseudofunctor.comp_mapComp, eqToHom_refl]
      rw [hmapcomp]
      simp only [Iso.trans_inv, Cat.Hom₂.comp_app, Functor.mapIso_inv,
        PrelaxFunctor.mapFunctor_map, catULift_map₂_app, ULiftHom.objDown,
        catULift_mapComp_inv_app]
      have hid : ∀ {C : Type 1} [Category.{0} C] (X : ULiftHom.{1} C),
          ULift.down (𝟙 X) = 𝟙 (ULiftHom.objDown X) :=
        fun X => rfl
      apply ULift.ext
      simp only [catULift_comp_down, hid, ULiftHom.objDown]
      show φ.fiber ≫ (F.map φ.base.op.toLoc).toFunctor.map ψ.fiber ≫
          (F.mapComp ψ.base.op.toLoc φ.base.op.toLoc).inv.toNatTrans.app Z.fiber =
        (φ.fiber ≫ (F.map φ.base.op.toLoc).toFunctor.map ψ.fiber ≫
          𝟙 ((F.map φ.base.op.toLoc).toFunctor.obj
            ((F.map ψ.base.op.toLoc).toFunctor.obj Z.fiber)) ≫
          (F.mapComp ψ.base.op.toLoc φ.base.op.toLoc).inv.toNatTrans.app Z.fiber) ≫
        𝟙 ((F.map (ψ.base.op.toLoc ≫ φ.base.op.toLoc)).toFunctor.obj Z.fiber)
      simp

end HodgeAtoms.Stack
