module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».stack_layer.cat_universe_lift
public import HodgeAtoms.Nodes.«def».stack_layer.marked_curve_stack
public import Mathlib.CategoryTheory.Groupoid.Grpd.Basic

@[expose] public noncomputable section

open CategoryTheory Bicategory Opposite AlgebraicGeometry
open scoped Pseudofunctor.StrongTrans

namespace HodgeAtoms.Stack

def markedCurveStackLiftToFamiliesApp (n : ℕ) (S : Scheme.{0})
    (T : LocallyDiscrete (Over S)ᵒᵖ) :
    (((Over.forget S).op.toPseudofunctor.comp (markedCurveStack.{0} n)).comp catULift.{1}).obj T ⟶
      ((Over.forget S).op.toPseudofunctor.comp (markedCurveFamilies.{0} n)).obj T :=
  (ULiftHom.down ⋙
    ShrinkHoms.inverse ((markedCurveFamilies.{0} n).obj
      ((Over.forget S).op.toPseudofunctor.obj T))).toCatHom

set_option backward.isDefEq.respectTransparency false in
def markedCurveStackLiftToFamiliesNaturality (n : ℕ) (S : Scheme.{0})
    {T T' : LocallyDiscrete (Over S)ᵒᵖ} (f : T ⟶ T') :
    (((Over.forget S).op.toPseudofunctor.comp (markedCurveStack.{0} n)).comp catULift.{1}).map f ≫
        markedCurveStackLiftToFamiliesApp n S T' ≅
      markedCurveStackLiftToFamiliesApp n S T ≫
        ((Over.forget S).op.toPseudofunctor.comp (markedCurveFamilies.{0} n)).map f :=
  Cat.Hom.isoMk (NatIso.ofComponents (fun _ => Iso.refl _) (by
    intro X Y g
    exact Equiv.symm_apply_apply _ _))

set_option backward.isDefEq.respectTransparency false in
/-- Transport the universe lift of the small marked-curve stack back to large marked-curve
families. On objects this is the identity; on morphisms it is `ShrinkHoms.inverse` after
`ULiftHom.down`. Stated at universe `0` (`Scheme.{0}`, `markedCurveStack.{0}`,
`markedCurveFamilies.{0}`): this is the specialization used on the slice over `Spec ℂ` in
`tautologicalCurve`, where the fixed-degree realization lives at universe zero (see that
node's file). -/
def markedCurveStackLiftToFamilies (n : ℕ) (S : Scheme.{0}) :
    (((Over.forget S).op.toPseudofunctor.comp (markedCurveStack.{0} n)).comp catULift.{1}) ⟶
      ((Over.forget S).op.toPseudofunctor.comp (markedCurveFamilies.{0} n)) where
  app := markedCurveStackLiftToFamiliesApp n S
  naturality := markedCurveStackLiftToFamiliesNaturality n S
  naturality_naturality := by
    intro a b f g η
    obtain rfl := LocallyDiscrete.eq_of_hom η
    obtain rfl : η = 𝟙 _ := Subsingleton.elim _ _
    simp [markedCurveStackLiftToFamiliesNaturality]
  naturality_id a := by
    apply Cat.Hom₂.ext
    ext x
    let p := (Over.forget S).op.toPseudofunctor
    let F := markedCurveFamilies.{0} n
    have hp : ((Over.forget S).op.toPseudofunctor.mapId a).hom =
        𝟙 ((Over.forget S).op.toPseudofunctor.map (𝟙 a)) := rfl
    simp only [Cat.Hom₂.comp_app, Cat.whiskerLeft_app, Cat.whiskerRight_app,
      Cat.leftUnitor_hom_app, Cat.rightUnitor_inv_app,
      markedCurveStackLiftToFamiliesNaturality, markedCurveStackLiftToFamiliesApp,
      Cat.Hom.isoMk_hom, NatTrans.toCatHom₂_toNatTrans, NatIso.ofComponents_hom_app, Iso.refl_hom,
      Pseudofunctor.comp_mapId, Iso.trans_hom, PrelaxFunctor.map₂Iso_hom, hp,
      PrelaxFunctor.map₂_id, Cat.Hom₂.id_app, Functor.toCatHom_toFunctor, Functor.comp_map,
      Functor.map_comp]
    simp only [Category.comp_id, catULift, StrictPseudofunctor.mk'', eqToIso.hom,
      eqToHom_refl, NatTrans.toCatHom₂_toNatTrans, Functor.whiskerLeft_app,
      Functor.whiskerRight_app, Functor.map_comp, Cat.Hom₂.comp_app, Cat.Hom₂.id_app]
    let m := (F.mapId (p.obj a)).hom.toNatTrans.app (x : F.obj (p.obj a))
    let down := ShrinkHoms.inverse (F.obj (p.obj a))
    let up := ShrinkHoms.functor (F.obj (p.obj a))
    change 𝟙 _ ≫ 𝟙 _ ≫ m = (down.map (𝟙 _) ≫ down.map (up.map m)) ≫ down.map (𝟙 _)
    erw [down.map_id, down.map_id]
    dsimp only [down, up]
    simp only [Category.id_comp, Category.comp_id, shrinkHoms_inverse_map_functor_map]
  naturality_comp := by
    intro a b c f g
    apply Cat.Hom₂.ext
    ext x
    let p := (Over.forget S).op.toPseudofunctor
    let F := markedCurveFamilies.{0} n
    have hp : ((Over.forget S).op.toPseudofunctor.mapComp f g).hom =
        𝟙 ((Over.forget S).op.toPseudofunctor.map (f ≫ g)) := rfl
    simp only [Cat.Hom₂.comp_app, Cat.whiskerLeft_app, Cat.whiskerRight_app,
      Cat.associator_hom_app, Cat.associator_inv_app,
      markedCurveStackLiftToFamiliesNaturality, markedCurveStackLiftToFamiliesApp,
      Cat.Hom.isoMk_hom, NatTrans.toCatHom₂_toNatTrans, NatIso.ofComponents_hom_app, Iso.refl_hom,
      Pseudofunctor.comp_mapComp, Iso.trans_hom, PrelaxFunctor.map₂Iso_hom, hp,
      PrelaxFunctor.map₂_id, Cat.Hom₂.id_app, Functor.toCatHom_toFunctor, Functor.comp_map,
      Functor.map_comp]
    simp only [Category.id_comp, Category.comp_id, catULift, StrictPseudofunctor.mk'', eqToIso.hom,
      eqToHom_refl, NatTrans.toCatHom₂_toNatTrans, Functor.whiskerLeft_app,
      Functor.whiskerRight_app, Functor.map_comp, Cat.Hom₂.comp_app, Cat.Hom₂.id_app]
    let m := (F.mapComp (p.map f) (p.map g)).hom.toNatTrans.app (x : F.obj (p.obj a))
    let down := ShrinkHoms.inverse (F.obj (p.obj c))
    let up := ShrinkHoms.functor (F.obj (p.obj c))
    change 𝟙 _ ≫ 𝟙 _ ≫ m =
      ((down.map (𝟙 _) ≫ down.map (up.map m)) ≫ down.map (𝟙 _)) ≫ 𝟙 _ ≫
        (F.map (p.map g)).toFunctor.map
          (𝟙 ((F.map (p.map f)).toFunctor.obj (x : F.obj (p.obj a))))
    erw [down.map_id, down.map_id, ((F.map (p.map g)).toFunctor).map_id]
    dsimp only [down, up]
    simp only [Category.id_comp, Category.comp_id, shrinkHoms_inverse_map_functor_map]
    exact (Category.comp_id m).symm


end HodgeAtoms.Stack
