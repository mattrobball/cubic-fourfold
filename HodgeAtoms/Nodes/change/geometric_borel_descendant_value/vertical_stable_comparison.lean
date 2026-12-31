module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.change.geometric_borel_descendant_value.vertical_image
public import HodgeAtoms.Nodes.change.geometric_borel_descendant_value.vertical_total
public import HodgeAtoms.Nodes.«def».stack_layer.slice_extension.is_groupoid

public section

open CategoryTheory Limits Opposite AlgebraicGeometry TauCeti.AlgebraicGeometry
open scoped Bicategory Pseudofunctor.StrongTrans
open HodgeAtoms.Nodes.«def».stack_layer.slice_extension
open CategoryTheory.Pseudofunctor (CoGrothendieck)

namespace HodgeAtoms.Stack

attribute [local instance] stableMapObjectProperty_isClosed
set_option backward.isDefEq.respectTransparency false

/-- Universal and testwise comparisons for the same vertical inclusion. -/
theorem verticalStableMapComparison {S B Y : Scheme.{0}}
    (p : Y ⟶ B) (b : B ⟶ S) (n : ℕ) (i : Fin n) :
    let P := stableMapObjectProperty p n
    let Q := stableMapObjectProperty (p ≫ b) n
    let A := P.fullsubcategory
    let D := Q.fullsubcategory
    ∃ α : sliceExtension A ⟶ sliceExtension D,
      (∀ U, (α.app ⟨op U⟩).toFunctor.Full ∧ (α.app ⟨op U⟩).toFunctor.Faithful) ∧
      let X := sliceExtensionTotalComparison A
      let Z := CoGrothendieck.map α ⋙ sliceExtensionTotalComparison D
      ∃ r : Z ⋙ CoGrothendieck.forget D ≅ X ⋙ CoGrothendieck.forget A ⋙ Over.map b,
      (∀ x, (r.hom.app x).left ≫ (sliceExtensionTotalComparisonProjection A).hom.app x =
        (sliceExtensionTotalComparisonProjection D).hom.app ((CoGrothendieck.map α).obj x)) ∧
      ∃ e : ∀ x, (Z.obj x).fiber.obj.of.obj.curve.total ≅ (X.obj x).fiber.obj.of.obj.curve.total,
      (∀ {x y} (f : x ⟶ y), markedMapTotalCurveMap Q (Z.map f) ≫ (e y).hom =
        (e x).hom ≫ markedMapTotalCurveMap P (X.map f)) ∧
      (∀ x, (e x).hom ≫ (X.obj x).fiber.obj.of.obj.curve.toBase =
          (Z.obj x).fiber.obj.of.obj.curve.toBase ≫ (r.hom.app x).left ∧
        (∀ a, (Z.obj x).fiber.obj.of.obj.curve.marking a ≫ (e x).hom =
          (r.hom.app x).left ≫ (X.obj x).fiber.obj.of.obj.curve.marking a) ∧
        (Z.obj x).fiber.obj.of.obj.map ≫ pullback.fst (p ≫ b) (Z.obj x).base.hom =
          (e x).hom ≫ (X.obj x).fiber.obj.of.obj.map ≫ pullback.fst p (X.obj x).base.hom) ∧
      (∀ (U : Scheme.{0}) (z : (sliceExtension A).obj ⟨op U⟩),
        let w := (α.app ⟨op U⟩).toFunctor.obj z
        ∃ (g : w.val.base ≅ (Over.map b).obj z.val.base)
          (k : w.val.fiber.obj.of.obj.curve.total ≅ z.val.fiber.obj.of.obj.curve.total),
          g.hom.left ≫ eqToHom z.property = eqToHom w.property ∧
          k.hom ≫ z.val.fiber.obj.of.obj.curve.toBase =
            w.val.fiber.obj.of.obj.curve.toBase ≫ g.hom.left ∧
          w.val.fiber.obj.of.obj.map ≫ pullback.fst (p ≫ b) w.val.base.hom =
            k.hom ≫ z.val.fiber.obj.of.obj.map ≫ pullback.fst p z.val.base.hom) ∧
      ∀ (U : Scheme.{0}) (z : (sliceExtension D).obj ⟨op U⟩),
        let ξ := z.val.fiber.obj.of.obj
        ∀ y : z.val.base.left ⟶ B, y ≫ b = z.val.base.hom →
          ξ.map ≫ pullback.fst (p ≫ b) z.val.base.hom ≫ p = ξ.curve.toBase ≫ y →
          (α.app ⟨op U⟩).toFunctor.essImage z := by
  intro P Q A D
  obtain ⟨α,ff,r,hr,e,hen,hk⟩ := verticalStableMapStrong p b n i
  refine ⟨α,ff,r,hr,e,hen,hk,?_,verticalStableMapEssentialImage p b n α r hr e hk⟩
  intro U z w
  let x : (sliceExtension A).CoGrothendieck := ⟨U,z⟩
  exact ⟨r.app x,e x,hr x,(hk x).1,(hk x).2.2⟩

end HodgeAtoms.Stack
