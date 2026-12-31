module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.Concepts.stable_map_absolute_equivariant_perfect_obstruction_theory.section_family.curve
import all HodgeAtoms.Nodes.Concepts.stable_map_absolute_equivariant_perfect_obstruction_theory.section_family.curve
public import HodgeAtoms.Nodes.Concepts.stable_map_absolute_equivariant_perfect_obstruction_theory.comparison.transport

public noncomputable section

open CategoryTheory Limits Opposite AlgebraicGeometry TauCeti.AlgebraicGeometry HodgeAtoms.Stack
open scoped MonObj Bicategory Pseudofunctor.StrongTrans MonoidalCategory
open HodgeAtoms.Nodes.«def».stack_layer.slice_extension
open Pseudofunctor.CoGrothendieck (map)

namespace HodgeAtoms

attribute [local instance] instModObjOverSchemeSpecOfMkId_hodgeAtoms
attribute [local irreducible] stackActionQuotientSlicePresentation
set_option backward.isDefEq.respectTransparency false
set_option cleanup.letToHave false

local notation "S" => Spec (CommRingCat.of ℂ)

/-- A comparison over representatives of the test schemes gives the
mixed section comparison if its two markings agree over the tests. -/
theorem mixedChartCurveComparison
    (X : SmoothProjectiveComplexVariety) (n : ℕ)
    (β : AlgebraicTopology.Singular.IntegralSingularHomology 2 (ComplexPoint X.over))
    {B : Scheme.{0}} (b : B ⟶ S) (U : Over S) (Y : Over B)
    (cover : U ⊗ X.over ⟶ (Over.map b).obj Y)
    {C M : SchPseudofunctor.{0}} (z : C ⟶ M)
    (u : ∀ x : C.CoGrothendieck, x.base ⟶ U.left) :
    letI := degreeStableMapProperty_isClosed X n β
    letI := stableMapObjectProperty_isClosed Y.hom n
    let P := stableMapObjectProperty Y.hom n
    let Q := degreeStableMapProperty X n β
    ∀ (p : C ⟶ sliceExtension Q.fullsubcategory)
      (Φ : M ⟶ sliceExtension (stableMapSlicePseudofunctor Y.hom n)),
      let GY := map (z ≫ Φ) ⋙ sliceExtensionTotalComparison P.fullsubcategory
      let GX := map p ⋙ sliceExtensionTotalComparison Q.fullsubcategory
      ∀ (W : C.CoGrothendieck ⥤ P.fullsubcategory.CoGrothendieck)
        (V : C.CoGrothendieck → Q.fullsubcategory.CoGrothendieck)
        (j : GY ≅ W) (i : ∀ x, GX.obj x ≅ V x)
        (χ : ∀ x, (V x).base.left ≅ x.base)
        (d : ∀ x, (W.obj x).base.left ⟶ (V x).base.left)
        (v : ∀ x, (V x).base.left ⟶ U.left)
        (k : ∀ x, (W.obj x).fiber.obj.of.obj.curve.total ≅ (V x).fiber.obj.of.obj.curve.total),
      (∀ x, (i x).hom.base.left ≫ (χ x).hom =
        (sliceExtensionTotalComparisonProjection Q.fullsubcategory).hom.app ((map p).obj x)) →
      (∀ x, (j.hom.app x).base.left ≫ d x ≫ (χ x).hom =
        (sliceExtensionTotalComparisonProjection P.fullsubcategory).hom.app ((map (z ≫ Φ)).obj x)) →
      (∀ x, v x = (χ x).hom ≫ u x) →
      (∀ {x y} (f : x ⟶ y),
        markedMapTotalCurveMap P (W.map f) ≫ (k y).hom = (k x).hom ≫
          markedMapTotalCurveMap Q ((i x).inv ≫ GX.map f ≫ (i y).hom)) →
      (∀ x,
        let ξ := (V x).fiber.obj.of.obj
        let ζ := (W.obj x).fiber.obj.of.obj
        (k x).hom ≫ ξ.curve.toBase = ζ.curve.toBase ≫ d x ∧
        (∀ l, ζ.curve.marking l ≫ (k x).hom = d x ≫ ξ.curve.marking l) ∧
        ∃ t : ξ.curve.total ⟶ (U ⊗ X.over).left,
          t ≫ (SemiCartesianMonoidalCategory.fst U X.over).left = ξ.curve.toBase ≫ v x ∧
          t ≫ (SemiCartesianMonoidalCategory.snd U X.over).left =
            ξ.map ≫ pullback.fst X.structureMap (V x).base.hom ∧
          ζ.map ≫ pullback.fst Y.hom (W.obj x).base.hom = (k x).hom ≫ t ≫ cover.left) →
      mixedSectionCurveComparison X n β b U Y cover z u p Φ := by
  intro P Q p Φ GY GX W V j i χ d v k hi hj hv hn hk
  have : P.IsClosedUnderMapObj := stableMapObjectProperty_isClosed Y.hom n
  have : Q.IsClosedUnderMapObj := degreeStableMapProperty_isClosed X n β
  let hx (x : C.CoGrothendieck) : (GX.obj x).base.left = x.base := ((map p).obj x).fiber.2
  let hy (x : C.CoGrothendieck) : (GY.obj x).base.left = x.base := ((map (z ≫ Φ)).obj x).fiber.2
  refine ⟨hx, hy, ?_⟩
  refine mixedCurveTransport P Q GY GX W.obj V (fun x => j.app x) i k ?_
    (fun x => eqToHom ((hy x).trans (hx x).symm)) d ?_
    (SemiCartesianMonoidalCategory.fst U X.over).left
    (SemiCartesianMonoidalCategory.snd U X.over).left cover.left
    (fun x => eqToHom (hx x) ≫ u x) v ?_ hk
  · intro x y f
    change markedMapTotalCurveMap P (j.inv.app x ≫ GY.map f ≫ j.hom.app y) ≫ _ = _
    rw [j.hom.naturality, j.inv_hom_id_app_assoc]
    exact hn f
  · intro x
    apply (cancel_mono (χ x).hom).mp
    rw [Category.assoc, Category.assoc, hi]
    refine (hj x).trans ?_
    exact (eqToHom_trans ((hy x).trans (hx x).symm) (hx x)).symm
  · intro x
    rw [hv, ← Category.assoc, hi]
    rfl

end HodgeAtoms
