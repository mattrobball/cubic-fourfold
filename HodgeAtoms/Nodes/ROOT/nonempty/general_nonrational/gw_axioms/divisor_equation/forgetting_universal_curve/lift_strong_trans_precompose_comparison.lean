module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».stack_layer.cat_universe_lift_strong_trans
public import Mathlib.CategoryTheory.Bicategory.Modification.Pseudo
import HodgeAtoms.Nodes.«def».stack_layer.cat_universe_lift.catULift_map_api
import HodgeAtoms.Nodes.«def».stack_layer.cat_universe_lift_strong_trans.liftStrongTrans_api
import Mathlib.CategoryTheory.Bicategory.FunctorBicategory.Pseudo
import TauCeti.CategoryTheory.Bicategory.NaturalTransformation.Cat

@[expose] public noncomputable section

open CategoryTheory Bicategory
open scoped Pseudofunctor.StrongTrans

universe w v u w₁ v₁ u₁

namespace HodgeAtoms.Stack

/-- Precompose a comparison with a hom-universe lift. Its component is the original
component evaluated at the image of the new input. -/
@[blueprint "lift_strong_trans_precompose_comparison"]
theorem liftStrongTrans_precompose_comparison
    {D : Type u₁} [Bicategory.{w₁, v₁} D]
    {F G H : D ⥤ᵖ Cat.{v, u}} {K : D ⥤ᵖ Cat.{max v w, u}}
    (a : F ⟶ G) (b : G ⟶ H)
    (e : G.comp catULift.{w} ⟶ K) (π : K ⟶ H.comp catULift.{w})
    (θ : e ≫ π ≅ liftStrongTrans.{w} b) :
    ∃ θ' : (liftStrongTrans.{w} a ≫ e) ≫ π ≅ liftStrongTrans.{w} (a ≫ b),
      ∀ (S : D) (x : (F.comp catULift.{w}).obj S),
        (θ'.hom.as.app S).toNatTrans.app x =
          (θ.hom.as.app S).toNatTrans.app ((a.app S).toFunctor.obj x) := by
  set_option backward.isDefEq.respectTransparency false in
  have hliftNat_down : ∀ {X Y : D ⥤ᵖ Cat.{v, u}} (η : X ⟶ Y) {s t : D} (f : s ⟶ t)
      (x : (X.comp catULift.{w}).obj s),
      (((liftStrongTrans.{w} η).naturality f).hom.toNatTrans.app x).down =
        (η.naturality f).hom.toNatTrans.app (ULiftHom.objDown.{u, w} x) := by
    intro X Y η s t f x
    rw [liftStrongTrans_naturality]
    simp only [Iso.trans_hom, Iso.symm_hom, PrelaxFunctor.map₂Iso_hom, Cat.Hom₂.comp_app,
      catULift_mapComp_inv_app, catULift_mapComp_hom_app, catULift_map₂_app,
      Category.comp_id]
    exact Category.id_comp ((η.naturality f).hom.toNatTrans.app (ULiftHom.objDown.{u, w} x))
  set_option backward.isDefEq.respectTransparency false in
  let μ : liftStrongTrans.{w} a ≫ liftStrongTrans.{w} b ≅ liftStrongTrans.{w} (a ≫ b) :=
    Pseudofunctor.StrongTrans.isoMk
      (fun S => (catULift.{w}.mapComp (a.app S) (b.app S)).symm)
      (fun {s t} f => by
        ext x
        simp only [Cat.Hom₂.comp_app, Cat.whiskerLeft_app, Cat.whiskerRight_app,
          Iso.symm_hom, Pseudofunctor.StrongTrans.comp_naturality_hom_app]
        rw [catULift_mapComp_inv_app (a.app t) (b.app t),
          catULift_mapComp_inv_app (a.app s) (b.app s)]
        apply ULift.ext
        have h1 := hliftNat_down (a ≫ b) f x
        have h2 := hliftNat_down a f x
        have h3 := hliftNat_down b f (((liftStrongTrans.{w} a).app s).toFunctor.obj x)
        have hmap :
            (((liftStrongTrans.{w} b).app t).toFunctor.map
              (((liftStrongTrans.{w} a).naturality f).hom.toNatTrans.app x)).down =
              (b.app t).toFunctor.map
                ((((liftStrongTrans.{w} a).naturality f).hom.toNatTrans.app x).down) :=
          congrArg ULift.down (catULift_map_map (b.app t) _)
        have hmapId :
            (((H.comp catULift.{w}).map f).toFunctor.map
              (𝟙 ((catULift.{w}.map (a.app s) ≫ catULift.{w}.map (b.app s)).toFunctor.obj x))).down =
              𝟙 _ :=
          congrArg ULift.down (((H.comp catULift.{w}).map f).toFunctor.map_id _)
        let m :=
          (((liftStrongTrans.{w} b).app t).toFunctor.map
            (((liftStrongTrans.{w} a).naturality f).hom.toNatTrans.app x)).down ≫
          (((liftStrongTrans.{w} b).naturality f).hom.toNatTrans.app
            (((liftStrongTrans.{w} a).app s).toFunctor.obj x)).down
        calc (𝟙 _ ≫ ((liftStrongTrans.{w} (a ≫ b)).naturality f).hom.toNatTrans.app x).down
            = (((liftStrongTrans.{w} (a ≫ b)).naturality f).hom.toNatTrans.app x).down :=
              Category.id_comp _
          _ = ((a ≫ b).naturality f).hom.toNatTrans.app (ULiftHom.objDown.{u, w} x) := h1
          _ = (b.app t).toFunctor.map ((a.naturality f).hom.toNatTrans.app (ULiftHom.objDown.{u, w} x)) ≫
                (b.naturality f).hom.toNatTrans.app
                  ((a.app s).toFunctor.obj (ULiftHom.objDown.{u, w} x)) :=
              Pseudofunctor.StrongTrans.comp_naturality_hom_app a b f (ULiftHom.objDown.{u, w} x)
          _ = m := by
              dsimp only [m]
              rw [hmap, h2, h3]
              rfl
          _ = ((((liftStrongTrans.{w} b).app t).toFunctor.map
                (((liftStrongTrans.{w} a).naturality f).hom.toNatTrans.app x) ≫
                ((liftStrongTrans.{w} b).naturality f).hom.toNatTrans.app
                  (((liftStrongTrans.{w} a).app s).toFunctor.obj x)) ≫
                ((H.comp catULift.{w}).map f).toFunctor.map
                  (𝟙 ((catULift.{w}.map (a.app s) ≫ catULift.{w}.map (b.app s)).toFunctor.obj x))).down :=
              (Category.comp_id m).symm.trans (congrArg (m ≫ ·) hmapId.symm))
  refine ⟨α_ (liftStrongTrans.{w} a) e π ≪≫ whiskerLeftIso (liftStrongTrans.{w} a) θ ≪≫ μ, ?_⟩
  intro S x
  set_option backward.isDefEq.respectTransparency false in
  simp only [Iso.trans_hom, whiskerLeftIso_hom, Pseudofunctor.StrongTrans.homCategory_comp_as_app,
    Pseudofunctor.StrongTrans.associator_hom_as_app, Pseudofunctor.StrongTrans.whiskerLeft_as_app,
    Pseudofunctor.StrongTrans.isoMk_hom_as_app, Iso.symm_hom, μ]
  set_option backward.isDefEq.respectTransparency false in
  rw [Cat.Hom₂.comp_app, Cat.Hom₂.comp_app, Cat.associator_hom_app, Cat.whiskerLeft_app,
    catULift_mapComp_inv_app]
  simp only [eqToHom_refl]
  set_option backward.isDefEq.respectTransparency false in
  exact (Category.id_comp _).trans
    (Category.comp_id ((θ.hom.as.app S).toNatTrans.app ((a.app S).toFunctor.obj x)))

end HodgeAtoms.Stack
