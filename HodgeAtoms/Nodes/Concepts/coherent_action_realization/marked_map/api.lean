module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.Concepts.stable_map_postcomposition_fibers_public.restrictMarkedMapCoherentAction
public import HodgeAtoms.Nodes.def.stack_layer.labelled_total_category.api
import all TauCeti.AlgebraicGeometry.Curves.StableMaps.Category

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

/-- The underlying map of total curves of a labelled arrow. -/
def markedLabelCurve {x y : LabelledTotal Bₘ} (f : x ⟶ y) :
    x.fiber.obj.of.obj.curve.total ⟶ y.fiber.obj.of.obj.curve.total :=
  f.fiber.hom.iso.hom.hom.curve.hom ≫
    pullback.fst y.fiber.obj.of.obj.curve.toBase f.base.unop.base.unop.left

local notation "πₘ" => markedLabelCurve T Y A n P hP

/-- The label and the underlying map of curves determine the arrow. -/
theorem markedLabelCurve_ext {x y : LabelledTotal Bₘ} (f g : x ⟶ y)
    (hb : f.base = g.base) (hc : πₘ f = πₘ g) : f = g := by
  obtain ⟨a, φ⟩ := f
  obtain ⟨b, ψ⟩ := g
  change a = b at hb
  subst b
  congr 1
  apply ObjectProperty.hom_ext
  apply Core.hom_ext
  apply ObjectProperty.hom_ext
  apply PrestableMap.hom_ext
  apply PointedPrestableFamily.hom_ext
  apply pullback.hom_ext
  · exact hc
  · exact φ.hom.iso.hom.hom.curve.hom_comp_toBase.trans
      ψ.hom.iso.hom.hom.curve.hom_comp_toBase.symm

/-- Composition in the labelled category composes the maps of total curves. -/
theorem markedLabelCurve_comp {x y z : LabelledTotal Bₘ} (f : x ⟶ y) (g : y ⟶ z) :
    πₘ (f ≫ g) = πₘ f ≫ πₘ g := by
  let D := Grothendieck (yonedaGrp.obj T ⋙ forget₂ GrpCat MonCat ⋙ MonCat.toCat)
  have hcomp (B : LocallyDiscrete D ⥤ᵖ Cat.{u, u + 1})
      {a b c : D} (p : a ⟶ b) (q : b ⟶ c) :
      (((unopUnop D).toPseudofunctor.comp B).mapComp p.op.op.toLoc q.op.op.toLoc).inv =
        (B.mapComp p.toLoc q.toLoc).inv := by
    rw [Pseudofunctor.comp_mapComp_eq_mapComp']
    simp [Pseudofunctor.mapComp']
    exact Category.comp_id (B.mapComp p.toLoc q.toLoc).inv
  have hc :
      ((markedMapActPullComp A n g.base.unop f.base.unop).inv.app
        z.fiber.obj).iso.hom.hom.curve.hom =
        (pullbackLeftPullbackSndIso z.fiber.obj.of.obj.curve.toBase
          g.base.unop.base.unop.left f.base.unop.base.unop.left).hom := by
    simp only [markedMapActPullComp, NatIso.ofComponents_inv_app, Core.isoMk_inv_iso, Iso.symm_hom]
    erw [ObjectProperty.isoMk_inv, ObjectProperty.homMk_hom, PrestableMap.isoMk_inv_curve]
    simp
  have hm :
      ((markedMapActPull A n f.base.unop).map g.fiber.hom).iso.hom.hom.curve.hom =
        pullback.map _ _ _ _ g.fiber.hom.iso.hom.hom.curve.hom (𝟙 _) (𝟙 _) (by simp) (by simp) := by
    rw [markedMapActPull_map_curve]
    exact PointedPrestableFamily.pullbackMap_hom _ _
  unfold markedLabelCurve
  rw [Pseudofunctor.CoGrothendieck.categoryStruct_comp_fiber]
  erw [hcomp Bₘ g.base.unop f.base.unop]
  change (f.fiber.hom.iso.hom.hom.curve.hom ≫
    ((markedMapActPull A n f.base.unop).map g.fiber.hom).iso.hom.hom.curve.hom ≫
    ((markedMapActPullComp A n g.base.unop f.base.unop).inv.app
      z.fiber.obj).iso.hom.hom.curve.hom) ≫
    pullback.fst z.fiber.obj.of.obj.curve.toBase
      (f.base.unop.base.unop.left ≫ g.base.unop.base.unop.left) = _
  rw [hc, hm, Category.assoc, Category.assoc, pullbackLeftPullbackSndIso_hom_fst]
  erw [pullback.lift_fst_assoc]
  simp only [Category.assoc]
  rfl

end HodgeAtoms
