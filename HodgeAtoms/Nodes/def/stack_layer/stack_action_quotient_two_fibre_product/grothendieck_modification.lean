module

public meta import HodgeAtoms.Blueprint.Attr
public import Mathlib.CategoryTheory.Bicategory.Grothendieck
public import Mathlib.CategoryTheory.Bicategory.Modification.Pseudo
import TauCeti.CategoryTheory.Bicategory.NaturalTransformation.Cat

public noncomputable section

open CategoryTheory
open scoped Bicategory Pseudofunctor.StrongTrans

universe u₁ v₁ u₂ v₂

namespace HodgeAtoms.Stack

variable {B : Type u₁} [Category.{v₁} B]
  {P Q : LocallyDiscrete B ⥤ᵖ Cat.{v₂, u₂}} {α β : P ⟶ Q}

/-- The functor between Grothendieck constructions induced by an invertible
modification `e : α ≅ β` of strong transformations. -/
def grothendieckMapIso (e : α ≅ β) :
    Pseudofunctor.Grothendieck.map α ≅ Pseudofunctor.Grothendieck.map β :=
  NatIso.ofComponents (fun x =>
    { hom := { base := 𝟙 x.base
               fiber := (Q.mapId ⟨x.base⟩).hom.toNatTrans.app
                   ((α.app ⟨x.base⟩).toFunctor.obj x.fiber) ≫
                 (e.hom.as.app ⟨x.base⟩).toNatTrans.app x.fiber }
      inv := { base := 𝟙 x.base
               fiber := (Q.mapId ⟨x.base⟩).hom.toNatTrans.app
                   ((β.app ⟨x.base⟩).toFunctor.obj x.fiber) ≫
                 (e.inv.as.app ⟨x.base⟩).toNatTrans.app x.fiber }
      hom_inv_id := by
        have hEq : (e.hom.as.app ⟨x.base⟩).toNatTrans.app x.fiber ≫
            (e.inv.as.app ⟨x.base⟩).toNatTrans.app x.fiber = 𝟙 _ := by
          have h := congrArg (fun m => (m.as.app ⟨x.base⟩).toNatTrans.app x.fiber)
            e.hom_inv_id
          simpa only [Cat.Hom₂.comp_app, Cat.Hom₂.id_app,
              Pseudofunctor.StrongTrans.homCategory_comp_as_app,
              Pseudofunctor.StrongTrans.homCategory_id_as_app] using h
        ext
        · show 𝟙 x.base ≫ 𝟙 x.base = 𝟙 x.base
          exact Category.id_comp _
        · show eqToHom (congrArg (fun t => (Q.map t.toLoc).toFunctor.obj
                ((Pseudofunctor.Grothendieck.map α).obj x).fiber)
              (Category.id_comp (𝟙 x.base)).symm) ≫
            (Q.mapComp (𝟙 (LocallyDiscrete.mk x.base)) (𝟙 (LocallyDiscrete.mk x.base))).hom.toNatTrans.app
                ((Pseudofunctor.Grothendieck.map α).obj x).fiber ≫
              (Q.map (𝟙 (LocallyDiscrete.mk x.base))).toFunctor.map
                  ((Q.mapId ⟨x.base⟩).hom.toNatTrans.app
                      ((α.app ⟨x.base⟩).toFunctor.obj x.fiber) ≫
                    (e.hom.as.app ⟨x.base⟩).toNatTrans.app x.fiber) ≫
                (Q.mapId ⟨x.base⟩).hom.toNatTrans.app
                    ((β.app ⟨x.base⟩).toFunctor.obj x.fiber) ≫
                  (e.inv.as.app ⟨x.base⟩).toNatTrans.app x.fiber =
            (Q.mapId ⟨x.base⟩).hom.toNatTrans.app
              ((Pseudofunctor.Grothendieck.map α).obj x).fiber
          simp [Pseudofunctor.mapComp_id_left_hom_app, Bicategory.Strict.leftUnitor_eqToIso,
            PrelaxFunctor.map₂_eqToHom, Cat.eqToHom_app, hEq,
            (Q.mapId ⟨x.base⟩).hom.toNatTrans.naturality]
          erw [Pseudofunctor.mapComp_id_left_hom_app, Bicategory.Strict.leftUnitor_eqToIso,
            PrelaxFunctor.map₂_eqToHom, Cat.eqToHom_app, ← Category.assoc,
            eqToHom_trans_assoc, eqToHom_refl, Category.id_comp,
            ← Category.assoc,
            (Q.mapId ⟨x.base⟩).hom.toNatTrans.naturality]
          change ((Q.mapId ⟨x.base⟩).hom.toNatTrans.app
                ((Pseudofunctor.Grothendieck.map α).obj x).fiber ≫
              (Q.mapId ⟨x.base⟩).inv.toNatTrans.app
                ((Pseudofunctor.Grothendieck.map α).obj x).fiber) ≫
            (Q.mapId ⟨x.base⟩).hom.toNatTrans.app
              ((α.app ⟨x.base⟩).toFunctor.obj x.fiber) =
            (Q.mapId ⟨x.base⟩).hom.toNatTrans.app
              ((Pseudofunctor.Grothendieck.map α).obj x).fiber
          rw [show ((Q.mapId ⟨x.base⟩).hom.toNatTrans.app
                ((Pseudofunctor.Grothendieck.map α).obj x).fiber ≫
              (Q.mapId ⟨x.base⟩).inv.toNatTrans.app
                ((Pseudofunctor.Grothendieck.map α).obj x).fiber) = 𝟙 _
            from Iso.hom_inv_id_app (Cat.Hom.toNatIso (Q.mapId ⟨x.base⟩)) _]
          erw [Category.id_comp]
          rfl
          exact Category.id_comp _
      inv_hom_id := by
        have hEq : (e.inv.as.app ⟨x.base⟩).toNatTrans.app x.fiber ≫
            (e.hom.as.app ⟨x.base⟩).toNatTrans.app x.fiber = 𝟙 _ := by
          have h := congrArg (fun m => (m.as.app ⟨x.base⟩).toNatTrans.app x.fiber)
            e.inv_hom_id
          simpa only [Cat.Hom₂.comp_app, Cat.Hom₂.id_app,
              Pseudofunctor.StrongTrans.homCategory_comp_as_app,
              Pseudofunctor.StrongTrans.homCategory_id_as_app] using h
        ext
        · show 𝟙 x.base ≫ 𝟙 x.base = 𝟙 x.base
          exact Category.id_comp _
        · show eqToHom (congrArg (fun t => (Q.map t.toLoc).toFunctor.obj
                ((Pseudofunctor.Grothendieck.map β).obj x).fiber)
              (Category.id_comp (𝟙 x.base)).symm) ≫
            (Q.mapComp (𝟙 (LocallyDiscrete.mk x.base)) (𝟙 (LocallyDiscrete.mk x.base))).hom.toNatTrans.app
                ((Pseudofunctor.Grothendieck.map β).obj x).fiber ≫
              (Q.map (𝟙 (LocallyDiscrete.mk x.base))).toFunctor.map
                  ((Q.mapId ⟨x.base⟩).hom.toNatTrans.app
                      ((β.app ⟨x.base⟩).toFunctor.obj x.fiber) ≫
                    (e.inv.as.app ⟨x.base⟩).toNatTrans.app x.fiber) ≫
                (Q.mapId ⟨x.base⟩).hom.toNatTrans.app
                    ((α.app ⟨x.base⟩).toFunctor.obj x.fiber) ≫
                  (e.hom.as.app ⟨x.base⟩).toNatTrans.app x.fiber =
            (Q.mapId ⟨x.base⟩).hom.toNatTrans.app
              ((Pseudofunctor.Grothendieck.map β).obj x).fiber
          simp [Pseudofunctor.mapComp_id_left_hom_app, Bicategory.Strict.leftUnitor_eqToIso,
            PrelaxFunctor.map₂_eqToHom, Cat.eqToHom_app, hEq,
            (Q.mapId ⟨x.base⟩).hom.toNatTrans.naturality]
          erw [Pseudofunctor.mapComp_id_left_hom_app, Bicategory.Strict.leftUnitor_eqToIso,
            PrelaxFunctor.map₂_eqToHom, Cat.eqToHom_app, ← Category.assoc,
            eqToHom_trans_assoc, eqToHom_refl, Category.id_comp,
            ← Category.assoc,
            (Q.mapId ⟨x.base⟩).hom.toNatTrans.naturality]
          change ((Q.mapId ⟨x.base⟩).hom.toNatTrans.app
                ((Pseudofunctor.Grothendieck.map β).obj x).fiber ≫
              (Q.mapId ⟨x.base⟩).inv.toNatTrans.app
                ((Pseudofunctor.Grothendieck.map β).obj x).fiber) ≫
            (Q.mapId ⟨x.base⟩).hom.toNatTrans.app
              ((β.app ⟨x.base⟩).toFunctor.obj x.fiber) =
            (Q.mapId ⟨x.base⟩).hom.toNatTrans.app
              ((Pseudofunctor.Grothendieck.map β).obj x).fiber
          rw [show ((Q.mapId ⟨x.base⟩).hom.toNatTrans.app
                ((Pseudofunctor.Grothendieck.map β).obj x).fiber ≫
              (Q.mapId ⟨x.base⟩).inv.toNatTrans.app
                ((Pseudofunctor.Grothendieck.map β).obj x).fiber) = 𝟙 _
            from Iso.hom_inv_id_app (Cat.Hom.toNatIso (Q.mapId ⟨x.base⟩)) _]
          erw [Category.id_comp]
          rfl
          exact Category.id_comp _ })
    (fun {x y} f => by
      change (Pseudofunctor.Grothendieck.map α).map f ≫
            ({ base := 𝟙 y.base,
               fiber := (Q.mapId ⟨y.base⟩).hom.toNatTrans.app
                   ((α.app ⟨y.base⟩).toFunctor.obj y.fiber) ≫
                 (e.hom.as.app ⟨y.base⟩).toNatTrans.app y.fiber } :
              (Pseudofunctor.Grothendieck.map α).obj y ⟶
                (Pseudofunctor.Grothendieck.map β).obj y) =
          ({ base := 𝟙 x.base,
             fiber := (Q.mapId ⟨x.base⟩).hom.toNatTrans.app
                 ((α.app ⟨x.base⟩).toFunctor.obj x.fiber) ≫
               (e.hom.as.app ⟨x.base⟩).toNatTrans.app x.fiber } :
            (Pseudofunctor.Grothendieck.map α).obj x ⟶
              (Pseudofunctor.Grothendieck.map β).obj x) ≫
            (Pseudofunctor.Grothendieck.map β).map f
      ext
      · show f.base ≫ 𝟙 _ = 𝟙 _ ≫ f.base
        exact (Category.comp_id _).trans (Category.id_comp _).symm
      · have htoLoc : ∀ X : Pseudofunctor.Grothendieck P, (𝟙 X.base).toLoc =
            𝟙 (LocallyDiscrete.mk X.base) := fun X => rfl
        have h := congrArg (fun m => m.toNatTrans.app x.fiber)
          (e.hom.as.naturality f.base.toLoc)
        simp only [Cat.Hom₂.comp_app, Cat.whiskerLeft_app, Cat.whiskerRight_app,
          Pseudofunctor.StrongTrans.comp_naturality_hom_app] at h
        have hnat := (e.hom.as.app ⟨y.base⟩).toNatTrans.naturality f.fiber
        have h2 : ((α.naturality f.base.toLoc).inv.toNatTrans.app x.fiber ≫
              (e.hom.as.app ⟨y.base⟩).toNatTrans.app
                ((P.map f.base.toLoc).toFunctor.obj x.fiber)) ≫
              (β.naturality f.base.toLoc).hom.toNatTrans.app x.fiber =
            (Q.map f.base.toLoc).toFunctor.map
              ((e.hom.as.app ⟨x.base⟩).toNatTrans.app x.fiber) := by
          simp only [Category.assoc, h]
          simp only [← Category.assoc, ← Cat.Hom₂.comp_app, Iso.inv_hom_id,
            Cat.Hom₂.id_app, Category.id_comp]
        have key : (α.naturality f.base.toLoc).inv.toNatTrans.app x.fiber ≫
              (e.hom.as.app ⟨y.base⟩).toNatTrans.app
                ((P.map f.base.toLoc).toFunctor.obj x.fiber) =
            (Q.map f.base.toLoc).toFunctor.map
                ((e.hom.as.app ⟨x.base⟩).toNatTrans.app x.fiber) ≫
              (β.naturality f.base.toLoc).inv.toNatTrans.app x.fiber := by
          calc _ = (((α.naturality f.base.toLoc).inv.toNatTrans.app x.fiber ≫
                  (e.hom.as.app ⟨y.base⟩).toNatTrans.app
                    ((P.map f.base.toLoc).toFunctor.obj x.fiber)) ≫
                  (β.naturality f.base.toLoc).hom.toNatTrans.app x.fiber) ≫
                  (β.naturality f.base.toLoc).inv.toNatTrans.app x.fiber := by
                  erw [Category.assoc]
                  simp only [← Cat.Hom₂.comp_app, Iso.hom_inv_id, Cat.Hom₂.id_app,
                    CategoryTheory.Functor.comp_obj, CategoryTheory.Cat.Hom.comp_toFunctor,
                    Category.comp_id]
              _ = _ := by simp only [h2]
        simp only [Pseudofunctor.Grothendieck.categoryStruct_comp_fiber,
          Pseudofunctor.Grothendieck.map_map_base,
          Pseudofunctor.Grothendieck.map_map_fiber,
          Pseudofunctor.mapComp_id_left_hom_app, Pseudofunctor.mapComp_id_right_hom_app,
          htoLoc, Bicategory.Strict.leftUnitor_eqToIso, Bicategory.Strict.rightUnitor_eqToIso,
          ← CategoryTheory.Functor.map_comp, ← CategoryTheory.Functor.map_comp_assoc,
          ← Cat.Hom₂.comp_app, eqToHom_trans, eqToHom_refl, Category.id_comp,
          Category.comp_id, Iso.hom_inv_id_app, Iso.inv_hom_id_app, h]
        erw [Pseudofunctor.mapComp_id_right_hom_app Q
              ((Pseudofunctor.Grothendieck.map α).map f).base.toLoc
              ((Pseudofunctor.Grothendieck.map α).obj x).fiber,
            Pseudofunctor.mapComp_id_left_hom_app Q
              ((Pseudofunctor.Grothendieck.map β).map f).base.toLoc
              ((Pseudofunctor.Grothendieck.map α).obj x).fiber,
          Bicategory.Strict.rightUnitor_eqToIso,
          Bicategory.Strict.leftUnitor_eqToIso
              ((Pseudofunctor.Grothendieck.map β).map f).base.toLoc,
          PrelaxFunctor.map₂_eqToHom (F := Q.toPrelaxFunctor) _ _
              (Category.comp_id ((Pseudofunctor.Grothendieck.map α).map f).base.toLoc),
          PrelaxFunctor.map₂_eqToHom (F := Q.toPrelaxFunctor) _ _
              (Category.id_comp ((Pseudofunctor.Grothendieck.map β).map f).base.toLoc),
          Cat.eqToHom_app _ _ (congrArg Q.map
              (Category.comp_id ((Pseudofunctor.Grothendieck.map α).map f).base.toLoc)) _,
          Cat.eqToHom_app _ _ (congrArg Q.map
              (Category.id_comp ((Pseudofunctor.Grothendieck.map β).map f).base.toLoc)) _,
          ← Category.assoc, eqToHom_trans_assoc]
        erw [Category.assoc]
        erw [Category.assoc]
        refine congrArg ((eqToHom _ :
            (Q.map (𝟙 x.base ≫ ((Pseudofunctor.Grothendieck.map β).map f).base).toLoc).toFunctor.obj
                ((Pseudofunctor.Grothendieck.map α).obj x).fiber ⟶
              (Q.map ((Pseudofunctor.Grothendieck.map α).map f).base.toLoc).toFunctor.obj
                ((Pseudofunctor.Grothendieck.map α).obj x).fiber) ≫ ·) ?_
        erw [← Category.assoc, ← Category.assoc, ← Category.assoc,
          ← (Q.map ((Pseudofunctor.Grothendieck.map β).map f).base.toLoc).toFunctor.map_comp _ _,
          ← (Q.mapId ⟨y.base⟩).inv.toNatTrans.naturality
              ((α.naturality f.base.toLoc).inv.toNatTrans.app x.fiber ≫
                (α.app ⟨y.base⟩).toFunctor.map f.fiber),
          CategoryTheory.Functor.id_map,
          Category.assoc ((α.naturality f.base.toLoc).inv.toNatTrans.app x.fiber ≫
              (α.app ⟨y.base⟩).toFunctor.map f.fiber) _ _,
          Iso.inv_hom_id_app (Cat.Hom.toNatIso (Q.mapId ⟨y.base⟩))
              ((α.app ⟨y.base⟩).toFunctor.obj y.fiber), Category.comp_id,
          Category.assoc ((α.naturality f.base.toLoc).inv.toNatTrans.app x.fiber)
            ((α.app ⟨y.base⟩).toFunctor.map f.fiber) _, hnat, ← Category.assoc, key,
          ← congrArg ((Q.map f.base.toLoc).toFunctor.map) (Category.assoc _ _ _),
          Iso.inv_hom_id_app (Cat.Hom.toNatIso (Q.mapId ⟨x.base⟩))
              ((α.app ⟨x.base⟩).toFunctor.obj x.fiber), Category.id_comp,
          Category.assoc ((Q.map f.base.toLoc).toFunctor.map
              ((e.hom.as.app ⟨x.base⟩).toNatTrans.app x.fiber))
            ((β.naturality f.base.toLoc).inv.toNatTrans.app x.fiber) _]
        rfl)

/-- The component of `grothendieckMapIso` lies over the identity, with fibre the component of
the modification. -/
theorem grothendieckMapIso_hom_app (e : α ≅ β) (x : Pseudofunctor.Grothendieck P) :
    (grothendieckMapIso e).hom.app x =
      (⟨𝟙 x.base, (Q.mapId ⟨x.base⟩).hom.toNatTrans.app
          ((α.app ⟨x.base⟩).toFunctor.obj x.fiber) ≫
        (e.hom.as.app ⟨x.base⟩).toNatTrans.app x.fiber⟩ :
        (Pseudofunctor.Grothendieck.map α).obj x ⟶ (Pseudofunctor.Grothendieck.map β).obj x) := by
  rfl

end HodgeAtoms.Stack
