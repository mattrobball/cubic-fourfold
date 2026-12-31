module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.Concepts.stable_map_postcomposition_fibers_public.restrictMarkedMapCoherentAction
public import HodgeAtoms.Nodes.def.stack_layer.labelled_total_category.api
import all HodgeAtoms.Nodes.def.stack_layer.labelled_total_category
import all TauCeti.CategoryTheory.Grothendieck.SingleObj
import all TauCeti.AlgebraicGeometry.Curves.StableMaps.Category

import all HodgeAtoms.Nodes.Concepts.coherent_action_realization.marked_map.api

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

/-- Lift the strict translate to an arrow over the group label using identity pullback. -/
def markedLabelTranslation (x : (Fₘ).CoGrothendieck) (g : (yonedaGrp.obj T).obj (op x.base))
    (H : (Fₘ).obj ⟨op x.base⟩ ⥤ (Fₘ).obj ⟨op x.base⟩) (e : H = σₘ x.base g) :
    (Lₘ).obj ⟨x.base, H.obj x.fiber⟩ ⟶ (Lₘ).obj x where
  base := (singleObjSectionLabel (op x.base) g).op
  fiber := eqToHom (congrArg (fun K => K.obj x.fiber) e) ≫
    ObjectProperty.homMk ((markedMapPostcompAct A n x.base g).map
      ((markedMapPullId Y.hom n x.base).inv.app x.fiber.obj))

local notation "τₘ" => markedLabelTranslation T Y A n P hP

private theorem markedLabelTranslation_curve (x : (Fₘ).CoGrothendieck)
    (g : (yonedaGrp.obj T).obj (op x.base)) :
    πₘ (τₘ x g (σₘ x.base g) rfl) = 𝟙 x.fiber.obj.of.obj.curve.total := by
  unfold markedLabelTranslation markedLabelCurve
  simp only [eqToHom_refl, Category.id_comp]
  change ((markedMapPullId Y.hom n x.base).inv.app x.fiber.obj).iso.hom.hom.curve.hom ≫
    pullback.fst x.fiber.obj.of.obj.curve.toBase (𝟙 x.base.left) = _
  have hi : ((markedMapPullId Y.hom n x.base).inv.app x.fiber.obj).iso.hom.hom.curve =
      x.fiber.obj.of.obj.curve.pullbackIdIso.inv := by
    simp only [markedMapPullId, NatIso.ofComponents_inv_app, Core.isoMk_inv_iso, Iso.symm_hom]
    erw [ObjectProperty.isoMk_inv, ObjectProperty.homMk_hom, PrestableMap.isoMk_inv_curve]
  rw [hi, PointedPrestableFamily.pullbackIdIso_inv_hom]
  exact (IsPullback.id_horiz x.fiber.obj.of.obj.curve.toBase).isoPullback_hom_fst

theorem markedLabelTranslation_natural {x y : (Fₘ).CoGrothendieck} (f : x ⟶ y)
    {g : (yonedaGrp.obj T).obj (op x.base)} {k : (yonedaGrp.obj T).obj (op y.base)}
    (hg : (yonedaGrp.obj T).map f.base.op k = g)
    (H : (Fₘ).obj ⟨op x.base⟩ ⥤ (Fₘ).obj ⟨op x.base⟩) (e : H = σₘ x.base g)
    (K : (Fₘ).obj ⟨op y.base⟩ ⥤ (Fₘ).obj ⟨op y.base⟩) (d : K = σₘ y.base k)
    (p : H.obj (((Fₘ).map f.base.op.toLoc).toFunctor.obj y.fiber) =
      ((Fₘ).map f.base.op.toLoc).toFunctor.obj (K.obj y.fiber)) :
    (Lₘ).map (⟨f.base, H.map f.fiber ≫ eqToHom p⟩ :
      (⟨x.base, H.obj x.fiber⟩ : (Fₘ).CoGrothendieck) ⟶ ⟨y.base, K.obj y.fiber⟩) ≫
      τₘ y k K d = τₘ x g H e ≫ (Lₘ).map f := by
  subst H K
  as_aux_lemma =>
    apply markedLabelCurve_ext T Y A n P hP
    · as_aux_lemma =>
      change (singleObjSectionLabel (op y.base) k ≫ (Jₘ).map f.base.op).op =
        ((Jₘ).map f.base.op ≫ singleObjSectionLabel (op x.base) g).op
      apply congrArg Quiver.Hom.op
      refine CategoryTheory.Grothendieck.ext _ _ ((Category.id_comp _).trans
        (Category.comp_id _).symm) ?_
      refine (Category.id_comp _).trans ?_
      let G := yonedaGrp.obj T
      refine (G.singleObjFiber_def _).symm.trans (Eq.trans ?_ (G.singleObjFiber_def _))
      rw [G.singleObjFiber_comp, G.singleObjFiber_comp]
      change (1 : G.obj (op x.base)) * G.map f.base.op k =
        g * G.map (𝟙 (op x.base)) 1
      rw [one_mul, map_one, mul_one]
      exact hg
    · as_aux_lemma =>
      refine (markedLabelCurve_comp T Y A n P hP _ _).trans
        (Eq.trans ?_ (markedLabelCurve_comp T Y A n P hP _ _).symm)
      have square {X Y : Scheme.{u}} (a b : X ⟶ Y) (i : X ⟶ X) (j : Y ⟶ Y)
          (hi : i = 𝟙 X) (hj : j = 𝟙 Y) (hab : a = b) :
          a ≫ j = i ≫ b := by
        rw [hi, hj, hab, Category.id_comp, Category.comp_id]
      refine square (X := x.fiber.obj.of.obj.curve.total)
        (Y := y.fiber.obj.of.obj.curve.total) _ _ _ _
        (markedLabelTranslation_curve T Y A n P hP x g)
        (markedLabelTranslation_curve T Y A n P hP y k) ?_
      as_aux_lemma =>
        have aux {U : Over S} {Q : ObjectProperty (MarkedMapObject Y.hom U.hom n)}
            {a b c : Q.FullSubcategory} (u : a ⟶ b) (h : b = c)
            (D Z : Scheme.{u}) (r : D ⟶ Z)
            (hb : b.obj.of.obj.curve.total = D) (hc : c.obj.of.obj.curve.total = D) :
            (u ≫ eqToHom h).hom.iso.hom.hom.curve.hom ≫
                (hc.symm ▸ r : c.obj.of.obj.curve.total ⟶ Z) =
              u.hom.iso.hom.hom.curve.hom ≫
                (hb.symm ▸ r : b.obj.of.obj.curve.total ⟶ Z) := by
          subst c D
          simp
        let D := pullback y.fiber.obj.of.obj.curve.toBase f.base.left
        let r : D ⟶ y.fiber.obj.of.obj.curve.total :=
          pullback.fst y.fiber.obj.of.obj.curve.toBase f.base.left
        let Q : ObjectProperty (MarkedMapObject Y.hom x.base.hom n) := P.prop ⟨op x.base⟩
        let a : Q.FullSubcategory := (σₘ x.base g).obj x.fiber
        let b : Q.FullSubcategory := (σₘ x.base g).obj
          (((Fₘ).map f.base.op.toLoc).toFunctor.obj y.fiber)
        let c : Q.FullSubcategory := ((Fₘ).map f.base.op.toLoc).toFunctor.obj
          ((σₘ y.base k).obj y.fiber)
        let v : a ⟶ b := (σₘ x.base g).map f.fiber
        have hb : b.obj.of.obj.curve.total = D := rfl
        have hc : c.obj.of.obj.curve.total = D := rfl
        exact aux (U := x.base) (Q := Q) (a := a) (b := b) (c := c)
          v p D y.fiber.obj.of.obj.curve.total r hb hc

end HodgeAtoms
