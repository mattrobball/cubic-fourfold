module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.Concepts.stable_map_postcomposition_fibers_public.restrictMarkedMapCoherentAction
public import HodgeAtoms.Nodes.def.stack_layer.labelled_total_category.api
import all HodgeAtoms.Nodes.def.stack_layer.labelled_total_category
import all TauCeti.CategoryTheory.Grothendieck.SingleObj
import all TauCeti.AlgebraicGeometry.Curves.StableMaps.Category

import all HodgeAtoms.Nodes.Concepts.coherent_action_realization.marked_map.api

public import HodgeAtoms.Nodes.«def».stack_layer.labelled_total_category.fibre_arrows.api
import all HodgeAtoms.Nodes.«def».stack_layer.labelled_total_category.fibre_arrows.api
public import HodgeAtoms.Nodes.Concepts.coherent_action_realization.marked_translation.api
import all HodgeAtoms.Nodes.Concepts.coherent_action_realization.marked_translation.api
public noncomputable section

open CategoryTheory AlgebraicGeometry Limits Opposite HodgeAtoms.Stack
open TauCeti.AlgebraicGeometry
open scoped Bicategory MonObj Pseudofunctor.StrongTrans

namespace HodgeAtoms

universe u

set_option backward.isDefEq.respectTransparency false
set_option cleanup.letToHave false

variable {S : Scheme.{u}} (T : Grp (Over S)) (Y : Over S)
    (A : TargetPresheafAction Y.hom (yonedaGrp.obj T)) (n : ℕ)
    (P : (markedMapSlicePseudofunctor Y.hom n).ObjectProperty) [P.IsClosedUnderMapObj]
    (hP : ∀ (U : Over S) (g : (yonedaGrp.obj T).obj (op U))
      (X : MarkedMapObject Y.hom U.hom n),
      P.prop ⟨op U⟩ X → P.prop ⟨op U⟩ ((markedMapPostcompAct A n U g).obj X))

set_option quotPrecheck false

local notation "Bₘ" => (restrictMarkedMapCoherentAction A n P hP).action
local notation "Jₘ" => (yonedaGrp.obj T).singleObjSection.toFunctor
local notation "Fₘ" => (Jₘ).toPseudofunctor.comp Bₘ
local notation "Lₘ" => labelledTotalInclusion Bₘ Jₘ

local notation "πₘ" => markedLabelCurve T Y A n P hP
local notation "σₘ" => (fun (U : Over S) (g : (yonedaGrp.obj T).obj (op U)) =>
  (ObjectProperty.lift _ (ObjectProperty.ι _ ⋙ markedMapPostcompAct A n U g)
    (fun ξ => hP U g ξ.obj ξ.property) : (Fₘ).obj ⟨op U⟩ ⥤ (Fₘ).obj ⟨op U⟩))


open CategoryTheory.Pseudofunctor

/-- Pullback by the identity followed by postcomposition is the source
of the labelled arrow. The strict translation cancels that pullback. -/
theorem markedLabelTranslation_cancel (x : (Fₘ).CoGrothendieck)
    (g : (yonedaGrp.obj T).obj (op x.base))
    (H : (Fₘ).obj ⟨op x.base⟩ ⥤ (Fₘ).obj ⟨op x.base⟩) (e : H = σₘ x.base g) :
    ∃ f : (⟨x.base, ((Bₘ).map (singleObjSectionLabel (op x.base) g).toLoc).toFunctor.obj
        x.fiber⟩ : (Fₘ).CoGrothendieck) ⟶ ⟨x.base, H.obj x.fiber⟩,
      IsIso f ∧ f.base = 𝟙 _ ∧
      HEq f ((CoGrothendieck.ι Fₘ x.base).map
        (H.map (((Fₘ).mapId ⟨op x.base⟩).hom.toNatTrans.app x.fiber))) ∧
      (Lₘ).map f ≫ markedLabelTranslation T Y A n P hP x g H e =
        labelArrow Bₘ g x.fiber := by
  subst H
  let u := (σₘ x.base g).map ((P.fullsubcategory.mapId ⟨op x.base⟩).hom.toNatTrans.app x.fiber)
  refine ⟨(CoGrothendieck.ι Fₘ x.base).map u, ?_, rfl, ?_, ?_⟩
  · dsimp only [u]
    infer_instance
  · have aux (D D' : LocallyDiscrete (Over S)ᵒᵖ ⥤ᵖ Cat.{u,u+1}) (h : D = D')
        (a : D.obj ⟨op x.base⟩) (b : D'.obj ⟨op x.base⟩) (hab : HEq a b) :
        HEq ((D.mapId ⟨op x.base⟩).hom.toNatTrans.app a)
            ((D'.mapId ⟨op x.base⟩).hom.toNatTrans.app b) := by
      subst D'
      cases eq_of_heq hab
      rfl
    have hh := aux P.fullsubcategory Fₘ (restrictMarkedMapCoherentAction A n P hP).restrict.symm
      x.fiber x.fiber HEq.rfl
    have ho : (P.fullsubcategory.map (𝟙 (⟨op x.base⟩ : LocallyDiscrete (Over S)ᵒᵖ))).toFunctor.obj x.fiber =
        ((Fₘ).map (𝟙 (⟨op x.base⟩ : LocallyDiscrete (Over S)ᵒᵖ))).toFunctor.obj x.fiber := by
      have ha (D D' : LocallyDiscrete (Over S)ᵒᵖ ⥤ᵖ Cat.{u,u+1}) (h : D = D')
          (a : D.obj ⟨op x.base⟩) (b : D'.obj ⟨op x.base⟩) (hab : HEq a b) :
          HEq ((D.map (𝟙 (⟨op x.base⟩ : LocallyDiscrete (Over S)ᵒᵖ))).toFunctor.obj a)
              ((D'.map (𝟙 (⟨op x.base⟩ : LocallyDiscrete (Over S)ᵒᵖ))).toFunctor.obj b) := by
        subst D'
        cases eq_of_heq hab
        rfl
      exact eq_of_heq (ha P.fullsubcategory Fₘ (restrictMarkedMapCoherentAction A n P hP).restrict.symm
        x.fiber x.fiber HEq.rfl)
    have hmap {a b : (Fₘ).obj ⟨op x.base⟩} (hab : a = b)
        (v : a ⟶ x.fiber) (w : b ⟶ x.fiber) (he : HEq v w) :
        HEq ((CoGrothendieck.ι Fₘ x.base).map ((σₘ x.base g).map v))
          ((CoGrothendieck.ι Fₘ x.base).map ((σₘ x.base g).map w)) := by
      subst b
      cases eq_of_heq he
      rfl
    exact hmap ho ((P.fullsubcategory.mapId ⟨op x.base⟩).hom.toNatTrans.app x.fiber) (((Fₘ).mapId ⟨op x.base⟩).hom.toNatTrans.app x.fiber) hh
  rw [labelledTotalInclusion_map_ι Bₘ (U := x.base) (x := (σₘ x.base g).obj x.fiber) (x' := ((Bₘ).map (singleObjSectionLabel (op x.base) g).toLoc).toFunctor.obj x.fiber) u]
  unfold markedLabelTranslation
  erw [ι_map_comp_mk]
  simp only [eqToHom_refl, Category.id_comp]
  have hu : u ≫ (σₘ x.base g).map
      ((P.fullsubcategory.mapId ⟨op x.base⟩).inv.toNatTrans.app x.fiber) = 𝟙 _ := by
    unfold u
    rw [← Functor.map_comp]
    have hh := congrArg (fun v => v.toNatTrans.app x.fiber)
      (P.fullsubcategory.mapId ⟨op x.base⟩).hom_inv_id
    exact (congrArg (σₘ x.base g).map hh).trans ((σₘ x.base g).map_id _)
  erw [hu]
  rfl

end HodgeAtoms
