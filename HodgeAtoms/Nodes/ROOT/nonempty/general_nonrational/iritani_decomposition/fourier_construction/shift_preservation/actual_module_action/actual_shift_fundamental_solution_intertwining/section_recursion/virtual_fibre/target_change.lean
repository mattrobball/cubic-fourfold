module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.def.iritani.torus_gromov_witten.roof_square.strong_slice

public section

open CategoryTheory Limits Opposite Bicategory AlgebraicGeometry TauCeti.AlgebraicGeometry
open scoped Bicategory Pseudofunctor.StrongTrans
open HodgeAtoms.Nodes.«def».stack_layer.slice_extension
open CategoryTheory.Pseudofunctor (CoGrothendieck)

namespace HodgeAtoms.Stack

attribute [local instance] stableMapObjectProperty_isClosed
set_option backward.isDefEq.respectTransparency false
set_option cleanup.letToHave false

/-- A transformation from families of stable maps to `Y'` over `B'` to families of stable maps to `Y` over
`B` is the change of target along `u : Y' ⟶ Y` and `b : B' ⟶ B` when it composes the parameter map with `b`,
keeps the curve and its markings, and composes the map with `u`. -/
@[blueprint "stable_map_target_change"]
structure IsStableMapTargetChange {B B' : Scheme.{0}} (Y : Over B) (Y' : Over B') (b : B' ⟶ B)
    (u : Y'.left ⟶ Y.left) (n : ℕ)
    (α : sliceExtension (stableMapObjectProperty Y'.hom n).fullsubcategory ⟶
      sliceExtension (stableMapObjectProperty Y.hom n).fullsubcategory) : Prop where
  /-- The comparison of the parameters, of the curves and of the maps. -/
  exists_comparison :
    let P := stableMapObjectProperty Y'.hom n
    let Q := stableMapObjectProperty Y.hom n
    let A := P.fullsubcategory
    let D := Q.fullsubcategory
    let X := sliceExtensionTotalComparison A
    let Z := CoGrothendieck.map α ⋙ sliceExtensionTotalComparison D
    ∃ r : Z ⋙ CoGrothendieck.forget D ≅ X ⋙ CoGrothendieck.forget A ⋙ Over.map b,
      (∀ x, (r.hom.app x).left ≫ (sliceExtensionTotalComparisonProjection A).hom.app x =
        (sliceExtensionTotalComparisonProjection D).hom.app ((CoGrothendieck.map α).obj x)) ∧
      ∃ e : ∀ x, (Z.obj x).fiber.obj.of.obj.curve.total ≅ (X.obj x).fiber.obj.of.obj.curve.total,
        (∀ {x y} (f : x ⟶ y), markedMapTotalCurveMap Q (Z.map f) ≫ (e y).hom =
          (e x).hom ≫ markedMapTotalCurveMap P (X.map f)) ∧
        ∀ x, (e x).hom ≫ (X.obj x).fiber.obj.of.obj.curve.toBase =
            (Z.obj x).fiber.obj.of.obj.curve.toBase ≫ (r.hom.app x).left ∧
          (∀ a, (Z.obj x).fiber.obj.of.obj.curve.marking a ≫ (e x).hom =
            (r.hom.app x).left ≫ (X.obj x).fiber.obj.of.obj.curve.marking a) ∧
          (Z.obj x).fiber.obj.of.obj.map ≫ pullback.fst Y.hom (Z.obj x).base.hom =
            (e x).hom ≫ (X.obj x).fiber.obj.of.obj.map ≫ pullback.fst Y'.hom (X.obj x).base.hom ≫ u

end HodgeAtoms.Stack
