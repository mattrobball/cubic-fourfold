module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».stack_layer.cat_universe_lift_strong_trans
public import TauCeti.CategoryTheory.Bicategory.NaturalTransformation.Pseudo
import HodgeAtoms.Nodes.«def».stack_layer.cat_universe_lift_strong_trans.liftStrongTrans_api
import HodgeAtoms.Nodes.«def».stack_layer.cat_universe_lift.catULift_map_api
import HodgeAtoms.Nodes.«def».stack_layer.lift_strong_trans_iso
import HodgeAtoms.Nodes.«def».stack_layer.composite_square_restriction

/-! # Compatibility with restriction of a comparison through universe-lifted transformations -/

public section

open CategoryTheory Bicategory
open scoped Pseudofunctor.StrongTrans

universe w₁ v₁ u₁ w₂ v₂ u₂

namespace HodgeAtoms.Stack

variable {B : Type u₁} [Bicategory.{w₁, v₁} B] {B' : Type u₂} [Bicategory.{w₂, v₂} B']
  (P : B ⥤ᵖ B') {F : B ⥤ᵖ Cat.{1, 1}} {G K : B' ⥤ᵖ Cat.{0, 1}} {H : B ⥤ᵖ Cat.{0, 1}}

set_option backward.isDefEq.respectTransparency false in
/-- The comparison between a lifted transformation and the lift of another one, written on the
underlying morphisms, is compatible with restriction. -/
@[blueprint "lifted_square_restriction"]
theorem liftedSquare_restriction
    (η : F ⟶ P.comp (G.comp catULift.{1})) (π : G ⟶ K) (η' : F ⟶ H.comp catULift.{1})
    (j : H.comp catULift.{1} ⟶ P.comp (K.comp catULift.{1})) (i : H ⟶ P.comp K)
    (s : η ≫ P.whiskerLeft (liftStrongTrans.{1} π) ⟶ η' ≫ j)
    (e : ∀ a, j.app a ≅ (liftStrongTrans.{1} i).app a)
    (he : ∀ {a b : B} (f : a ⟶ b),
      (H.comp catULift.{1}).map f ◁ (e b).hom ≫ ((liftStrongTrans.{1} i).naturality f).hom =
        (j.naturality f).hom ≫ (e a).hom ▷ (P.comp (K.comp catULift.{1})).map f)
    (τ : ∀ (a : B) (x : F.obj a),
      (π.app (P.obj a)).toFunctor.obj
          (ULiftHom.objDown.{1, 1} (C := G.obj (P.obj a)) ((η.app a).toFunctor.obj x)) ⟶
        (i.app a).toFunctor.obj
          (ULiftHom.objDown.{1, 1} (C := H.obj a) ((η'.app a).toFunctor.obj x)))
    (hτ : ∀ a x, τ a x = ((s.as.app a).toNatTrans.app x).down ≫
      ((e a).hom.toNatTrans.app ((η'.app a).toFunctor.obj x)).down)
    {a b : B} (f : a ⟶ b) (x : F.obj a) :
    (π.app (P.obj b)).toFunctor.map ((η.naturality f).hom.toNatTrans.app x).down ≫
        (π.naturality (P.map f)).hom.toNatTrans.app
          (ULiftHom.objDown.{1, 1} (C := G.obj (P.obj a)) ((η.app a).toFunctor.obj x)) ≫
        (K.map (P.map f)).toFunctor.map (τ a x) =
      τ b ((F.map f).toFunctor.obj x) ≫
        (i.app b).toFunctor.map ((η'.naturality f).hom.toNatTrans.app x).down ≫
        (i.naturality f).hom.toNatTrans.app
          (ULiftHom.objDown.{1, 1} (C := H.obj a) ((η'.app a).toFunctor.obj x)) := by
  have key := compositeSquare_restriction η (P.whiskerLeft (liftStrongTrans.{1} π)) η' j
    (fun a => ((liftStrongTrans.{1} i).app a).toFunctor)
    (fun f y => ((liftStrongTrans.{1} i).naturality f).hom.toNatTrans.app y)
    s (fun a y => (e a).hom.toNatTrans.app y)
    (fun a y y' g => (e a).hom.toNatTrans.naturality g)
    (fun f y => congrArg (fun k => k.toNatTrans.app y) (he f)) f x
  have h1 : (((P.whiskerLeft (liftStrongTrans.{1} π)).naturality f).hom.toNatTrans.app
        ((η.app a).toFunctor.obj x)).down =
      (π.naturality (P.map f)).hom.toNatTrans.app
        (ULiftHom.objDown.{1, 1} (C := G.obj (P.obj a)) ((η.app a).toFunctor.obj x)) :=
    liftStrongTrans_naturality_hom_down π (P.map f) _
  have h2 : (((liftStrongTrans.{1} i).naturality f).hom.toNatTrans.app
        ((η'.app a).toFunctor.obj x)).down =
      (i.naturality f).hom.toNatTrans.app
        (ULiftHom.objDown.{1, 1} (C := H.obj a) ((η'.app a).toFunctor.obj x)) :=
    liftStrongTrans_naturality_hom_down i f _
  have key' := congrArg ULift.down key
  rw [hτ a x, hτ b]
  change (π.app (P.obj b)).toFunctor.map ((η.naturality f).hom.toNatTrans.app x).down ≫
      (((P.whiskerLeft (liftStrongTrans.{1} π)).naturality f).hom.toNatTrans.app
        ((η.app a).toFunctor.obj x)).down ≫
      (K.map (P.map f)).toFunctor.map (((s.as.app a).toNatTrans.app x).down ≫
        ((e a).hom.toNatTrans.app ((η'.app a).toFunctor.obj x)).down) =
    (((s.as.app b).toNatTrans.app ((F.map f).toFunctor.obj x)).down ≫
        ((e b).hom.toNatTrans.app ((η'.app b).toFunctor.obj ((F.map f).toFunctor.obj x))).down) ≫
      (i.app b).toFunctor.map ((η'.naturality f).hom.toNatTrans.app x).down ≫
      (((liftStrongTrans.{1} i).naturality f).hom.toNatTrans.app
        ((η'.app a).toFunctor.obj x)).down at key'
  rw [h1, h2] at key'
  exact key'

end HodgeAtoms.Stack
