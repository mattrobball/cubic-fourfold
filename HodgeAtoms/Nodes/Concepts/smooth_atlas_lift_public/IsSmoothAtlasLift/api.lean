module

public import HodgeAtoms.Nodes.Concepts.smooth_atlas_lift_public.IsSmoothAtlasLift
import all HodgeAtoms.Nodes.Concepts.smooth_atlas_lift_public.IsSmoothAtlasLift
import HodgeAtoms.Nodes.Concepts.smooth_atlas_lift
import HodgeAtoms.Nodes.«def».stack_layer.users.normal_cone.stack_two_fibre_products_public.twoFibreProductComm
import TauCeti.CategoryTheory.Bicategory.Functor.TwoFiberProduct

public noncomputable section

open CategoryTheory Bicategory AlgebraicGeometry TauCeti.AlgebraicGeometry
open scoped Bicategory Pseudofunctor.StrongTrans

namespace HodgeAtoms.Stack

universe u

local notation "SchemeMap" k:arg =>
  HodgeAtoms.Stack.ofPresheafHom (yoneda.map k)

/-- Unfolding lemma for `IsSmoothAtlasLift`. -/
theorem isSmoothAtlasLift_iff {B S : StackInGroupoids.{u}} (h : StackInGroupoids.Hom B S)
    (aS : SmoothAtlas S.toSchPseudofunctor) (aB : SmoothAtlas B.toSchPseudofunctor)
    (k : aB.U ⟶ aS.U) (comm : SchemeMap k ≫ aS.map ≅ aB.map ≫ h) :
    IsSmoothAtlasLift h aS aB k comm ↔
      ∃ (r : StackInGroupoids.Hom (schemeStack aB.U) (twoFibreProductStack h aS.map))
        (eB : r ≫ TauCeti.Stack.twoFiberProduct.fst.{u + 1, u} h aS.map ≅ aB.map)
        (eS : r ≫ TauCeti.Stack.twoFiberProduct.snd.{u + 1, u} h aS.map ≅ SchemeMap k),
        smoothAtlasLiftCell h aS aB k r eB eS = comm ∧
        IsRepresentableWith (HoldsViaSome @Smooth) r ∧
        IsRepresentableWith (HoldsViaSome @Surjective) r := Iff.rfl

set_option backward.isDefEq.respectTransparency false in
/-- Pointwise evaluation of `(smoothAtlasLiftCell ...).inv`. -/
theorem smoothAtlasLiftCell_inv_app {B S : StackInGroupoids.{u}}
    (h : StackInGroupoids.Hom B S)
    (aS : SmoothAtlas S.toSchPseudofunctor) (aB : SmoothAtlas B.toSchPseudofunctor)
    (k : aB.U ⟶ aS.U)
    (r : StackInGroupoids.Hom (schemeStack aB.U) (twoFibreProductStack h aS.map))
    (eB : r ≫ TauCeti.Stack.twoFiberProduct.fst.{u + 1, u} h aS.map ≅ aB.map)
    (eS : r ≫ TauCeti.Stack.twoFiberProduct.snd.{u + 1, u} h aS.map ≅ SchemeMap k)
    (W : LocallyDiscrete Scheme.{u}ᵒᵖ) (v : (schemeStack aB.U).toSchPseudofunctor.obj W) :
    ((smoothAtlasLiftCell h aS aB k r eB eS).inv.as.app W).toNatTrans.app v =
      (h.app W).toFunctor.map ((eB.inv.as.app W).toNatTrans.app v) ≫
        ((r.app W).toFunctor.obj v).iso.hom ≫
        (aS.map.app W).toFunctor.map ((eS.hom.as.app W).toNatTrans.app v) := by
  have hcell : ((twoFibreProductComm.{u, u + 1} h aS.map).hom.as.app W).toNatTrans.app
      ((r.app W).toFunctor.obj v) = ((r.app W).toFunctor.obj v).iso.hom :=
    TauCeti.Stack.twoFiberProduct.iso_hom_as_app_toNatTrans_app.{u + 1, u} h aS.map W _
  simp only [smoothAtlasLiftCell, chartSquareCell, Iso.symm_inv, Iso.trans_hom,
    Bicategory.whiskerRightIso_hom, Bicategory.whiskerLeftIso_hom, Iso.symm_hom,
    Pseudofunctor.StrongTrans.homCategory_comp_as_app,
    Pseudofunctor.StrongTrans.whiskerLeft_as_app,
    Pseudofunctor.StrongTrans.whiskerRight_as_app,
    Pseudofunctor.StrongTrans.associator_hom_as_app,
    Pseudofunctor.StrongTrans.associator_inv_as_app,
    Cat.Hom₂.comp_app, Cat.whiskerLeft_app, Cat.whiskerRight_app]
  rw [hcell]
  change (h.app W).toFunctor.map ((eB.inv.as.app W).toNatTrans.app v) ≫
      𝟙 _ ≫ ((r.app W).toFunctor.obj v).iso.hom ≫ 𝟙 _ ≫
      (aS.map.app W).toFunctor.map ((eS.hom.as.app W).toNatTrans.app v) = _
  simp only [Category.id_comp]

end HodgeAtoms.Stack
