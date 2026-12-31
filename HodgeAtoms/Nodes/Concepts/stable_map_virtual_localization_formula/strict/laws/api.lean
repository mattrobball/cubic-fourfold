module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.Concepts.stable_map_postcomposition_fibers_public.restrictMarkedMapCoherentAction
public import HodgeAtoms.Nodes.def.stack_layer.labelled_total_category.api
import all HodgeAtoms.Nodes.def.stack_layer.labelled_total_category
import all TauCeti.CategoryTheory.Grothendieck.SingleObj
import all TauCeti.AlgebraicGeometry.Curves.StableMaps.Category
import all HodgeAtoms.Nodes.Concepts.coherent_action_realization.marked_map.api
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
local notation "τₘ" => markedLabelTranslation T Y A n P hP
local notation "σₘ" => (fun (U : Over S) (g : (yonedaGrp.obj T).obj (op U)) =>
  (ObjectProperty.lift _ (ObjectProperty.ι _ ⋙ markedMapPostcompAct A n U g)
    (fun ξ => hP U g ξ.obj ξ.property) : (Fₘ).obj ⟨op U⟩ ⥤ (Fₘ).obj ⟨op U⟩))

/-- The strict translation has the identity as underlying map of curves. -/
private theorem translation_curve (x : (Fₘ).CoGrothendieck)
    (g : (yonedaGrp.obj T).obj (op x.base)) :
    πₘ (τₘ x g (σₘ x.base g) rfl) = 𝟙 x.fiber.obj.of.obj.curve.total :=
  markedLabelTranslation_curve T Y A n P hP x g

/-- The identity has the identity as underlying map of curves. -/
private theorem curve_id (x : (Fₘ).CoGrothendieck) :
    πₘ (𝟙 ((Lₘ).obj x)) = 𝟙 x.fiber.obj.of.obj.curve.total := by
  have h := markedLabelCurve_comp T Y A n P hP (τₘ x 1 (σₘ x.base 1) rfl) (𝟙 ((Lₘ).obj x))
  rw [Category.comp_id] at h
  have hc := translation_curve T Y A n P hP x 1
  refine (Category.id_comp _).symm.trans ?_
  exact ((congrArg (fun k => k ≫ πₘ (𝟙 ((Lₘ).obj x))) hc).symm.trans h.symm).trans hc

/-- An equality of objects of the total category induces the equality of the curves. -/
private theorem curve_eqToHom {a x : (Fₘ).CoGrothendieck} (h : a = x) :
    πₘ ((Lₘ).map (eqToHom h)) =
      eqToHom (congrArg (fun z : (Fₘ).CoGrothendieck => z.fiber.obj.of.obj.curve.total) h) := by
  subst h
  rw [eqToHom_refl, (Lₘ).map_id]
  exact curve_id T Y A n P hP a

/-- The base of an arrow induced by an equality of objects of the total category. -/
private theorem base_eqToHom {a x : (Fₘ).CoGrothendieck} (h : a = x) :
    ((Lₘ).map (eqToHom h)).base =
      eqToHom (congrArg (fun z : (Fₘ).CoGrothendieck => ((Lₘ).obj z).base) h) := by
  subst h
  rw [eqToHom_refl, (Lₘ).map_id]
  rfl

/-- The strict translation by the unit is the identity. -/
theorem markedLabelTranslation_one (x : (Fₘ).CoGrothendieck)
    (H : (Fₘ).obj ⟨op x.base⟩ ⥤ (Fₘ).obj ⟨op x.base⟩) (e : H = σₘ x.base 1)
    (h : (⟨x.base, H.obj x.fiber⟩ : (Fₘ).CoGrothendieck) = x) :
    τₘ x 1 H e = (Lₘ).map (eqToHom h) := by
  subst H
  apply markedLabelCurve_ext T Y A n P hP
  · refine Eq.trans ?_ (base_eqToHom T Y A n P hP h).symm
    change (singleObjSectionLabel (op x.base) (1 : (yonedaGrp.obj T).obj (op x.base))).op = 𝟙 _
    rw [singleObjSectionLabel_one]
    rfl
  · exact (translation_curve T Y A n P hP x 1).trans (curve_eqToHom T Y A n P hP h).symm

/-- Two strict translations compose to the strict translation by the product. -/
theorem markedLabelTranslation_mul (x : (Fₘ).CoGrothendieck)
    (g k : (yonedaGrp.obj T).obj (op x.base))
    (Hg Hk H : (Fₘ).obj ⟨op x.base⟩ ⥤ (Fₘ).obj ⟨op x.base⟩)
    (eg : Hg = σₘ x.base g) (ek : Hk = σₘ x.base k) (e : H = σₘ x.base (g * k))
    (h : (⟨x.base, Hg.obj (Hk.obj x.fiber)⟩ : (Fₘ).CoGrothendieck) = ⟨x.base, H.obj x.fiber⟩) :
    τₘ ⟨x.base, Hk.obj x.fiber⟩ g Hg eg ≫ τₘ x k Hk ek =
      (Lₘ).map (eqToHom h) ≫ τₘ x (g * k) H e := by
  subst Hg Hk H
  apply markedLabelCurve_ext T Y A n P hP
  · change (singleObjSectionLabel (op x.base) g).op ≫ (singleObjSectionLabel (op x.base) k).op =
      ((Lₘ).map (eqToHom h)).base ≫ (singleObjSectionLabel (op x.base) (g * k)).op
    rw [base_eqToHom T Y A n P hP h, ← op_comp, singleObjSectionLabel_comp]
    exact (Category.id_comp _).symm
  · refine (markedLabelCurve_comp T Y A n P hP _ _).trans
      (Eq.trans ?_ (markedLabelCurve_comp T Y A n P hP _ _).symm)
    refine (congrArg₂ (fun a b => a ≫ b)
      (translation_curve T Y A n P hP ⟨x.base, (σₘ x.base k).obj x.fiber⟩ g)
      (translation_curve T Y A n P hP x k)).trans
      (Eq.trans ?_ (congrArg₂ (fun a b => a ≫ b) (curve_eqToHom T Y A n P hP h)
        (translation_curve T Y A n P hP x (g * k))).symm)
    rfl

end HodgeAtoms
