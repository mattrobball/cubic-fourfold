module
public import HodgeAtoms.Nodes.Concepts.stable_map_absolute_equivariant_perfect_obstruction_theory.section_family.specialize
public import HodgeAtoms.Nodes.Concepts.stable_map_absolute_equivariant_perfect_obstruction_theory.comparison.bundle
public import HodgeAtoms.Nodes.Concepts.stable_map_absolute_equivariant_perfect_obstruction_theory.comparison.chart.api
public import HodgeAtoms.Nodes.Concepts.stable_map_absolute_equivariant_perfect_obstruction_theory.comparison.over
public import HodgeAtoms.Nodes.Concepts.stable_map_absolute_equivariant_perfect_obstruction_theory.labelled.diagram
import all HodgeAtoms.Nodes.Concepts.stable_map_absolute_equivariant_perfect_obstruction_theory.section_family.specialize
public meta import HodgeAtoms.Blueprint.Attr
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
local notation "GTor(" r ")" => TauCeti.SplitTorus.groupScheme ℂ (ULift (Fin r))

attribute [local irreducible] pointedQuotientEvaluationFunctor coherentActionUnitLabelledDiagram

attribute [local irreducible] stackActionQuotientForget actionQuotientUnderlyingTestMarking

/-- The component of a transported test marking is the composite
of the underlying base arrow, its identification and the test marking. -/
theorem sliceChartMarking_app {F : LocallyDiscrete (Over S)ᵒᵖ ⥤ᵖ Cat.{0,1}}
    {C : SchPseudofunctor.{0}} {B : C.CoGrothendieck ⥤ Over S}
    {V : C.CoGrothendieck ⥤ F.CoGrothendieck}
    (h : V ⋙ Pseudofunctor.CoGrothendieck.forget F = B)
    (χ : B ⋙ Over.forget S ≅ Pseudofunctor.CoGrothendieck.forget C)
    (p : C ⟶ sliceExtension F) (j : map p ⋙ sliceExtensionTotalComparison F ≅ V) :
    let mark := Functor.isoWhiskerRight (eqToIso h) (Over.forget S) ≪≫ χ
    (∀ x, (totalProj F).map (j.hom.app x) ≫ mark.hom.app x =
      (sliceExtensionTotalComparisonProjection F).hom.app ((map p).obj x)) →
    ∀ x, ((j.hom.app x).base ≫ eqToHom (Functor.congr_obj h x)).left ≫ χ.hom.app x =
      (sliceExtensionTotalComparisonProjection F).hom.app ((map p).obj x) := by
  subst B
  intro mark hj x
  exact (Category.assoc _ _ _).trans (hj x)

/-- The pointed evaluation test follows from the comparison with
labelled arrows over the chart, with the same projection marking. -/
theorem pointedEvaluationDiagramTest_of_bundle
    (G : Grp (Over S)) (X : FppfSliceStack S)
    (A : CoherentGroupPresheafAction (yonedaGrp.obj G) X.val)
    {C : SchPseudofunctor.{0}} {M : Type*} [Category* M]
    (z : C.CoGrothendieck ⥤ M) (W : M ⥤ StackActionQuotientTotal G A) :
    let H := quotientSlice G.X (Over.mk (𝟙 S))
    let J := inducedFunctor z.obj
    let K := Stacks.CategoryTheory.Functor.toInducedCategory z
    let R := W ⋙ Pseudofunctor.CoGrothendieck.forget _
    let B := (J ⋙ R) ⋙ Pseudofunctor.CoGrothendieck.forget H
    let U := torsorTotalSpace G ⋙ Mod.forget (D := Over S) G.X
    ∀ (t : H.CoGrothendieck) (r : R ⟶ (Functor.const _).obj t)
      (s : (z ⋙ R) ⋙ Pseudofunctor.CoGrothendieck.forget H ⟶ (z ⋙ R) ⋙ U)
      (_hs : s ≫ Functor.whiskerLeft (z ⋙ R) (torsorTotalProjection G) = 𝟙 _)
      (χ : (K ⋙ B) ⋙ Over.forget S ≅ Pseudofunctor.CoGrothendieck.forget C)
      (R₀ : (C ⟶ sliceExtension X.val) → Prop),
    let v (x : InducedCategory M z.obj) := s.app x ≫ U.map (r.app (J.obj x))
    (∀ p : C ⟶ sliceExtension X.val,
      let F := map p ⋙ sliceExtensionTotalComparison X.val
      ∀ (d : ∀ x, (F.obj x).base ⟶ B.obj (K.obj x)),
        pointedBundleComparison G A K B t.fiber.π v F d →
        (∀ x, (d x).left ≫ χ.hom.app x =
          (sliceExtensionTotalComparisonProjection X.val).hom.app ((map p).obj x)) →
        R₀ p) → pointedEvaluationDiagramTest G X A (z ⋙ W) s χ R₀ := by
  intro H J K R B U t r s hs χ R₀ v step
  unfold pointedEvaluationDiagramTest
  intro ev unit mark p j hj
  refine step p _ (classifiedPointedComparison G A X.property.1 z W t r s hs _ j) ?_
  exact sliceChartMarking_app unit.property χ p j hj

/-- A marked bundle comparison on the full image of the principal
chart suffices for the good pair section test. -/
theorem goodPairSectionTest_of_pointedBundleComparison {r : ℕ}
    (a : EdidinGrahamStablePair (K := ℂ) r 1 0)
    (X : FppfSliceStack S)
    (A : CoherentGroupPresheafAction (yonedaGrp.obj GTor(r)) X.val)
    (R₀ : ((a.principalCover (stackActionQuotientForget GTor(r) X A)).X.toSchPseudofunctor ⟶
      sliceExtension X.val) → Prop) :
    let q := stackActionQuotientForget GTor(r) X A
    let z := map (a.principalProjection q).left
    let D := InducedCategory _ z.obj
    let J := inducedFunctor z.obj
    let K := Stacks.CategoryTheory.Functor.toInducedCategory z
    letI := a.pair.action
    (∀ (B : D ⥤ Over S) (v : ∀ x, B.obj x ⟶ a.pair.torsorObject.E)
      (χ : B ⋙ Over.forget S ≅ J ⋙ Pseudofunctor.CoGrothendieck.forget _)
      (p : (a.principalCover q).X.toSchPseudofunctor ⟶ sliceExtension X.val),
      let F := map p ⋙ sliceExtensionTotalComparison X.val
      ∀ (d : ∀ x, (F.obj x).base ⟶ B.obj (K.obj x)),
        pointedBundleComparison GTor(r) A K B a.pair.torsorObject.π v F d →
        (∀ x, (d x).left ≫ χ.hom.app (K.obj x) =
          (sliceExtensionTotalComparisonProjection X.val).hom.app ((map p).obj x)) →
        (∀ x, (v (K.obj x)).left = χ.hom.app (K.obj x) ≫ x.fiber.snd.down.as) →
        R₀ p) → goodPairSectionTest a X A R₀ := by
  refine fun step => ?_
  unfold goodPairSectionTest
  intro q pres H c z W R t E χ ρs s _ hs hu
  let J := inducedFunctor z.obj
  let χ' := Functor.isoWhiskerLeft (J ⋙ c) (actionQuotientUnderlyingTestMarking GTor(r) X A).val
  refine pointedEvaluationDiagramTest_of_bundle GTor(r) X A z W t ρs s hs χ R₀ ?_
  refine fun p d h hd => step ((J ⋙ R) ⋙ Pseudofunctor.CoGrothendieck.forget H)
    (fun x => s.app x ≫ E.map (ρs.app (J.obj x))) χ' p d h hd hu

end HodgeAtoms
