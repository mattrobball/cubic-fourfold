module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.Concepts.split_torus_weight_summands.quotient_labelled_inertia
public import HodgeAtoms.Nodes.Concepts.split_torus_weight_summands.trivial_coherent_action_public.trivialCoherentAction
public import HodgeAtoms.Nodes.«def».stack_layer.labelled_total_category.api
import HodgeAtoms.Nodes.Concepts.split_torus_weight_summands.quotient_labelled_inertia.api

public section

open CategoryTheory Limits Opposite
open scoped Bicategory Pseudofunctor.StrongTrans
open CategoryTheory.Pseudofunctor

namespace HodgeAtoms.Stack

universe u v w z r

set_option backward.isDefEq.respectTransparency false

variable {C : Type u} [Category.{v} C]

/-- The unit comparison of the forget-composite pseudofunctor at the distinguished object of
the trivial-action total category, on a fibre, equals the unit comparison of the fibred
pseudofunctor at the base object. -/
private theorem comp_forget_mapId_hom_app (P : Cᵒᵖ ⥤ GrpCat.{r})
    (G : LocallyDiscrete Cᵒᵖ ⥤ᵖ Cat.{w, z})
    (U : C) (y : G.obj ⟨op U⟩) :
    (((Grothendieck.forget (deloopedPresheaf P)).toPseudofunctor.comp G).mapId
      ((P.singleObjSection.toFunctor.toPseudofunctor).obj ⟨op U⟩)).hom.toNatTrans.app y =
      (G.mapId ⟨op U⟩).hom.toNatTrans.app y := by
  set a := (P.singleObjSection.toFunctor.toPseudofunctor).obj ⟨op U⟩ with ha
  have hm : ((Grothendieck.forget (deloopedPresheaf P)).toPseudofunctor.comp G).mapId a =
      G.map₂Iso ((Grothendieck.forget (deloopedPresheaf P)).toPseudofunctor.mapId a) ≪≫
        G.mapId ((Grothendieck.forget (deloopedPresheaf P)).toPseudofunctor.obj a) :=
    Pseudofunctor.comp_mapId _ _ _
  rw [hm]
  have hfg : ((Grothendieck.forget (deloopedPresheaf P)).toPseudofunctor.map (𝟙 a)) =
      𝟙 ((Grothendieck.forget (deloopedPresheaf P)).toPseudofunctor.obj a) := by
    rfl
  have h2 : (Grothendieck.forget (deloopedPresheaf P)).toPseudofunctor.mapId a =
      eqToIso hfg := by
    rw [Functor.toPseudofunctor_mapId]
  rw [h2, PrelaxFunctor.map₂Iso_eqToIso]
  rw [Iso.trans_hom, Cat.Hom₂.comp_app, eqToIso.hom, Cat.eqToHom_app]
  simp
  rfl

/-- The inverse unit comparison, the same identity. -/
private theorem comp_forget_mapId_inv_app (P : Cᵒᵖ ⥤ GrpCat.{r})
    (G : LocallyDiscrete Cᵒᵖ ⥤ᵖ Cat.{w, z})
    (U : C) (y : G.obj ⟨op U⟩) :
    (((Grothendieck.forget (deloopedPresheaf P)).toPseudofunctor.comp G).mapId
      ((P.singleObjSection.toFunctor.toPseudofunctor).obj ⟨op U⟩)).inv.toNatTrans.app y =
      (G.mapId ⟨op U⟩).inv.toNatTrans.app y := by
  set a := (P.singleObjSection.toFunctor.toPseudofunctor).obj ⟨op U⟩ with ha
  have hm : ((Grothendieck.forget (deloopedPresheaf P)).toPseudofunctor.comp G).mapId a =
      G.map₂Iso ((Grothendieck.forget (deloopedPresheaf P)).toPseudofunctor.mapId a) ≪≫
        G.mapId ((Grothendieck.forget (deloopedPresheaf P)).toPseudofunctor.obj a) :=
    Pseudofunctor.comp_mapId _ _ _
  rw [hm]
  have hfg : ((Grothendieck.forget (deloopedPresheaf P)).toPseudofunctor.map (𝟙 a)) =
      𝟙 ((Grothendieck.forget (deloopedPresheaf P)).toPseudofunctor.obj a) := by
    rfl
  have h2 : (Grothendieck.forget (deloopedPresheaf P)).toPseudofunctor.mapId a =
      eqToIso hfg := by
    rw [Functor.toPseudofunctor_mapId]
  rw [h2, PrelaxFunctor.map₂Iso_eqToIso]
  rw [Iso.trans_inv, Cat.Hom₂.comp_app, eqToIso.inv, Cat.eqToHom_app]
  simp
  rfl

/-- The label isomorphism at the group unit is the identity. -/
theorem trivialActionLabelIso_one {C : Type u} [Category.{v} C]
    (P : Cᵒᵖ ⥤ GrpCat.{r})
    (F Z : LocallyDiscrete Cᵒᵖ ⥤ᵖ Cat.{w, z})
    (q : (trivialCoherentAction P F).action ⟶
      (Grothendieck.forget (deloopedPresheaf P)).toPseudofunctor.comp Z)
    (U : C) (x : F.obj ⟨op U⟩) :
    (trivialActionLabelIso P F Z q U 1 x).hom = 𝟙 _ := by
  have hf : (show ((P.singleObjSection.toFunctor.toPseudofunctor).obj ⟨op U⟩).as ⟶
      ((P.singleObjSection.toFunctor.toPseudofunctor).obj ⟨op U⟩).as from
      ⟨𝟙 (op U), (1 : P.obj (op U))⟩).toLoc =
      𝟙 ((P.singleObjSection.toFunctor.toPseudofunctor).obj ⟨op U⟩) := by
    apply Discrete.ext
    rfl
  rw [trivialActionLabelIso_hom]
  dsimp only
  have hNd : (q.naturality ((show ((P.singleObjSection.toFunctor.toPseudofunctor).obj ⟨op U⟩).as ⟶
      ((P.singleObjSection.toFunctor.toPseudofunctor).obj ⟨op U⟩).as from
      ⟨𝟙 (op U), (1 : P.obj (op U))⟩).toLoc)).hom.toNatTrans.app x =
      (q.naturality (𝟙 ((P.singleObjSection.toFunctor.toPseudofunctor).obj ⟨op U⟩))).hom.toNatTrans.app x := rfl
  rw [hNd, Pseudofunctor.StrongTrans.naturality_id_hom_app]
  repeat rw [← Category.assoc]
  rw [← CategoryTheory.Functor.map_comp]
  have key1 : (F.mapId ⟨op U⟩).inv.toNatTrans.app x ≫
      ((trivialCoherentAction P F).action.mapId
        ((P.singleObjSection.toFunctor.toPseudofunctor).obj ⟨op U⟩)).hom.toNatTrans.app x = 𝟙 _ := by
    change (F.mapId ⟨op U⟩).inv.toNatTrans.app x ≫
      (((Grothendieck.forget (deloopedPresheaf P)).toPseudofunctor.comp F).mapId
        ((P.singleObjSection.toFunctor.toPseudofunctor).obj ⟨op U⟩)).hom.toNatTrans.app x = 𝟙 _
    rw [comp_forget_mapId_hom_app]
    rw [← Cat.Hom₂.comp_app, Iso.inv_hom_id, Cat.Hom₂.id_app]
  rw [key1, CategoryTheory.Functor.map_id, Category.id_comp]
  have key2 : (((Grothendieck.forget (deloopedPresheaf P)).toPseudofunctor.comp Z).mapId
        ((P.singleObjSection.toFunctor.toPseudofunctor).obj ⟨op U⟩)).inv.toNatTrans.app
        ((q.app ((P.singleObjSection.toFunctor.toPseudofunctor).obj ⟨op U⟩)).toFunctor.obj x) =
      (Z.mapId ⟨op U⟩).inv.toNatTrans.app
        ((q.app ((P.singleObjSection.toFunctor.toPseudofunctor).obj ⟨op U⟩)).toFunctor.obj x) :=
    comp_forget_mapId_inv_app P Z U _
  rw [key2]
  rw [← Cat.Hom₂.comp_app, Iso.inv_hom_id, Cat.Hom₂.id_app]
  rfl

/-- The locally-discrete composite of the two label arrows of a product is the label arrow
of the product. -/
private theorem labelArrow_mul {C : Type u} [Category.{v} C]
    (P : Cᵒᵖ ⥤ GrpCat.{r}) (U : C) (g₁ g₂ : P.obj (op U)) :
    (singleObjSectionLabel (op U) (g₁ * g₂)).toLoc =
      (singleObjSectionLabel (op U) g₂).toLoc ≫
        (singleObjSectionLabel (op U) g₁).toLoc := by
  rw [← Quiver.Hom.comp_toLoc]
  exact congrArg Quiver.Hom.toLoc (singleObjSectionLabel_comp (op U) g₁ g₂).symm

/-- The composition comparison of the trivial-action pseudofunctor at two inertia-labelled
arrows, on objects, is the `F`-composition comparison of the two identity arrows, modulo
the (identity) forget-transports. -/
private theorem trivialAction_mapComp_hom_app {C : Type u} [Category.{v} C]
    (P : Cᵒᵖ ⥤ GrpCat.{r}) (F : LocallyDiscrete Cᵒᵖ ⥤ᵖ Cat.{w, z}) (U : C)
    (g₁ g₂ : P.obj (op U)) (x : F.obj ⟨op U⟩) :
    ((trivialCoherentAction P F).action.mapComp
      (singleObjSectionLabel (op U) g₂).toLoc
      (singleObjSectionLabel (op U) g₁).toLoc).hom.toNatTrans.app x =
      (F.mapComp (𝟙 (⟨op U⟩ : LocallyDiscrete Cᵒᵖ)) (𝟙 (⟨op U⟩ : LocallyDiscrete Cᵒᵖ))).hom.toNatTrans.app x := by
  have keyComp : (trivialCoherentAction P F).action.mapComp
      (singleObjSectionLabel (op U) g₂).toLoc
      (singleObjSectionLabel (op U) g₁).toLoc =
      F.map₂Iso ((Grothendieck.forget (deloopedPresheaf P)).toPseudofunctor.mapComp
          (singleObjSectionLabel (op U) g₂).toLoc
          (singleObjSectionLabel (op U) g₁).toLoc) ≪≫
        F.mapComp ((Grothendieck.forget (deloopedPresheaf P)).toPseudofunctor.map
            (singleObjSectionLabel (op U) g₂).toLoc)
          ((Grothendieck.forget (deloopedPresheaf P)).toPseudofunctor.map
            (singleObjSectionLabel (op U) g₁).toLoc) :=
    Pseudofunctor.comp_mapComp _ _ _ _
  rw [keyComp]
  have hfg : (Grothendieck.forget (deloopedPresheaf P)).toPseudofunctor.map
      (singleObjSectionLabel (op U) g₂).toLoc = 𝟙 (⟨op U⟩ : LocallyDiscrete Cᵒᵖ) := by
    rfl
  have hfg' : (Grothendieck.forget (deloopedPresheaf P)).toPseudofunctor.map
      (singleObjSectionLabel (op U) g₁).toLoc = 𝟙 (⟨op U⟩ : LocallyDiscrete Cᵒᵖ) := by
    rfl
  have h2 : F.mapComp ((Grothendieck.forget (deloopedPresheaf P)).toPseudofunctor.map
        (singleObjSectionLabel (op U) g₂).toLoc)
      ((Grothendieck.forget (deloopedPresheaf P)).toPseudofunctor.map
        (singleObjSectionLabel (op U) g₁).toLoc) =
      F.mapComp (𝟙 (⟨op U⟩ : LocallyDiscrete Cᵒᵖ)) (𝟙 (⟨op U⟩ : LocallyDiscrete Cᵒᵖ)) := by
    congr
  rw [h2]
  have hcomp : (Grothendieck.forget (deloopedPresheaf P)).toPseudofunctor.map
      ((singleObjSectionLabel (op U) g₂).toLoc ≫
        (singleObjSectionLabel (op U) g₁).toLoc) =
      (Grothendieck.forget (deloopedPresheaf P)).toPseudofunctor.map
        (singleObjSectionLabel (op U) g₂).toLoc ≫
        (Grothendieck.forget (deloopedPresheaf P)).toPseudofunctor.map
          (singleObjSectionLabel (op U) g₁).toLoc :=
    Quiver.Hom.comp_toLoc _ _
  have hmc : (Grothendieck.forget (deloopedPresheaf P)).toPseudofunctor.mapComp
      (singleObjSectionLabel (op U) g₂).toLoc
      (singleObjSectionLabel (op U) g₁).toLoc =
      eqToIso hcomp := by
    rw [Functor.toPseudofunctor_mapComp]
    rfl
  rw [hmc, PrelaxFunctor.map₂Iso_eqToIso, Iso.trans_hom, Cat.Hom₂.comp_app, eqToIso.hom,
    Cat.eqToHom_app]
  simp

/-- The right-hand composition comparison of the composite pseudofunctor at two
inertia-labelled arrows, on objects, is the `Z`-composition comparison of the two identity
arrows. -/
private theorem trivialActionZ_mapComp_inv_app {C : Type u} [Category.{v} C]
    (P : Cᵒᵖ ⥤ GrpCat.{r}) (Z : LocallyDiscrete Cᵒᵖ ⥤ᵖ Cat.{w, z}) (U : C)
    (g₁ g₂ : P.obj (op U)) (y : Z.obj ⟨op U⟩) :
    (((Grothendieck.forget (deloopedPresheaf P)).toPseudofunctor.comp Z).mapComp
      (singleObjSectionLabel (op U) g₂).toLoc
      (singleObjSectionLabel (op U) g₁).toLoc).inv.toNatTrans.app y =
      (Z.mapComp (𝟙 (⟨op U⟩ : LocallyDiscrete Cᵒᵖ)) (𝟙 (⟨op U⟩ : LocallyDiscrete Cᵒᵖ))).inv.toNatTrans.app y := by
  have keyComp : ((Grothendieck.forget (deloopedPresheaf P)).toPseudofunctor.comp Z).mapComp
      (singleObjSectionLabel (op U) g₂).toLoc
      (singleObjSectionLabel (op U) g₁).toLoc =
      Z.map₂Iso ((Grothendieck.forget (deloopedPresheaf P)).toPseudofunctor.mapComp
          (singleObjSectionLabel (op U) g₂).toLoc
          (singleObjSectionLabel (op U) g₁).toLoc) ≪≫
        Z.mapComp ((Grothendieck.forget (deloopedPresheaf P)).toPseudofunctor.map
            (singleObjSectionLabel (op U) g₂).toLoc)
          ((Grothendieck.forget (deloopedPresheaf P)).toPseudofunctor.map
            (singleObjSectionLabel (op U) g₁).toLoc) :=
    Pseudofunctor.comp_mapComp _ _ _ _
  rw [keyComp]
  have hfg : (Grothendieck.forget (deloopedPresheaf P)).toPseudofunctor.map
      (singleObjSectionLabel (op U) g₂).toLoc = 𝟙 (⟨op U⟩ : LocallyDiscrete Cᵒᵖ) := by
    rfl
  have hfg' : (Grothendieck.forget (deloopedPresheaf P)).toPseudofunctor.map
      (singleObjSectionLabel (op U) g₁).toLoc = 𝟙 (⟨op U⟩ : LocallyDiscrete Cᵒᵖ) := by
    rfl
  have h2 : Z.mapComp ((Grothendieck.forget (deloopedPresheaf P)).toPseudofunctor.map
        (singleObjSectionLabel (op U) g₂).toLoc)
      ((Grothendieck.forget (deloopedPresheaf P)).toPseudofunctor.map
        (singleObjSectionLabel (op U) g₁).toLoc) =
      Z.mapComp (𝟙 (⟨op U⟩ : LocallyDiscrete Cᵒᵖ)) (𝟙 (⟨op U⟩ : LocallyDiscrete Cᵒᵖ)) := by
    congr
  rw [h2]
  have hcomp : (Grothendieck.forget (deloopedPresheaf P)).toPseudofunctor.map
      ((singleObjSectionLabel (op U) g₂).toLoc ≫
        (singleObjSectionLabel (op U) g₁).toLoc) =
      (Grothendieck.forget (deloopedPresheaf P)).toPseudofunctor.map
        (singleObjSectionLabel (op U) g₂).toLoc ≫
        (Grothendieck.forget (deloopedPresheaf P)).toPseudofunctor.map
          (singleObjSectionLabel (op U) g₁).toLoc :=
    Quiver.Hom.comp_toLoc _ _
  have hmc : (Grothendieck.forget (deloopedPresheaf P)).toPseudofunctor.mapComp
      (singleObjSectionLabel (op U) g₂).toLoc
      (singleObjSectionLabel (op U) g₁).toLoc =
      eqToIso hcomp := by
    rw [Functor.toPseudofunctor_mapComp]
    rfl
  rw [hmc, PrelaxFunctor.map₂Iso_eqToIso, Iso.trans_inv, Cat.Hom₂.comp_app, eqToIso.inv,
    Cat.eqToHom_app]
  simp

end HodgeAtoms.Stack
