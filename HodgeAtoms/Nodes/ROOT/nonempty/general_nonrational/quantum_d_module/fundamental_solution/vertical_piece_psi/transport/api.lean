module
public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.Concepts.stable_map_absolute_equivariant_perfect_obstruction_theory.comparison.base
public import HodgeAtoms.Nodes.Concepts.stable_map_absolute_equivariant_perfect_obstruction_theory.comparison.chart.api
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.quantum_d_module.fundamental_solution.vertical_piece_psi.api

public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.quantum_d_module.fundamental_solution.vertical_piece_psi.test.api
import all HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.quantum_d_module.fundamental_solution.vertical_piece_psi.test.api
public section
open CategoryTheory AlgebraicGeometry TauCeti.AlgebraicGeometry Opposite HodgeAtoms.Stack
open MonoidalCategory CartesianMonoidalCategory
open scoped MonObj Bicategory Pseudofunctor.StrongTrans
open HodgeAtoms.Nodes.«def».stack_layer.slice_extension
open Pseudofunctor.CoGrothendieck (map forget)
namespace HodgeAtoms
set_option backward.isDefEq.respectTransparency false
set_option cleanup.letToHave false
local notation "S" => Spec (CommRingCat.of ℂ)
local notation "T1" => TauCeti.SplitTorus.groupScheme ℂ (ULift (Fin 1))
attribute [local instance] instModObjOverSchemeSpecOfMkId_hodgeAtoms
attribute [local instance] stableMapObjectProperty_isClosed degreeStableMapProperty_isClosed

/-- A labelled family on the full image, including the chart marking, gives an
associated diagram presenting the same classifier by postcomposition. -/
theorem verticalWitnessAssociated (W : SmoothProjectiveComplexVariety) [ModObj (T1).X W.over]
    (n : ℕ) (b : AlgebraicTopology.Singular.IntegralSingularHomology 2 (ComplexPoint W.over))
    {U N : Over S} [ModObj (T1).X U] (π : U ⟶ N)
    (Yb : Over N.left) (cover : U ⊗ W.over ⟶ (Over.map N.hom).obj Yb)
    (ha : IsAlgebraicAssociatedBundle (ModObj.smul (M := (T1).X) (X := U))
      (ModObj.smul (M := (T1).X) (X := W.over)) π Yb cover)
    {C M : SchPseudofunctor.{0}} (z : C ⟶ M)
    (u : ∀ x : C.CoGrothendieck, x.base ⟶ U.left) (H : M ⟶ markedCurveStack n)
    (p : C ⟶ sliceExtension (degreeStableMapProperty W n b).fullsubcategory) :
    let R := stableMapSlicePseudofunctor Yb.hom n
    let J := inducedFunctor (map z).obj
    let K := Stacks.CategoryTheory.Functor.toInducedCategory (map z)
    VerticalSectionWitness W n b π z u H p →
        ∃ (D : InducedCategory _ (map z).obj ⥤ R.CoGrothendieck)
          (baseIso : D ⋙ totalProj R ≅ J ⋙ forget M),
          (∀ x : C.CoGrothendieck,
            (D.obj (K.obj x)).base.hom =
              baseIso.hom.app (K.obj x) ≫ u x ≫ π.left) ∧
          VerticalCurveModel (J ⋙ map H)
            (B := fun x => (D.obj x).base.left) (fun x => (D.obj x).fiber.obj.of.obj.curve)
            (fun g => markedMapTotalCurveMap (stableMapObjectProperty Yb.hom n) (D.map g))
            baseIso.hom.app ∧
          ∀ (Ψ : M ⟶ sliceExtension R)
            (j : J ⋙ map Ψ ⋙ sliceExtensionTotalComparison R ≅ D),
            (∀ x, (j.hom.app x).base.left ≫ baseIso.hom.app x =
              (sliceExtensionTotalComparisonProjection R).hom.app ((map Ψ).obj (J.obj x))) →
            mixedSectionCurveComparison W n b N.hom U Yb cover
              z u p Ψ :=
  verticalAssociatedDiagram W n b π Yb cover ha z u H p

attribute [local irreducible] stackActionQuotientSlicePresentation stackActionQuotientForget actionQuotientUnderlyingTestMarking
attribute [local irreducible] sliceExtension sliceExtensionTotalComparison
/-- Transport the section test along equality of coherent actions. -/
theorem verticalSectionTransport (W : SmoothProjectiveComplexVariety) [ModObj (T1).X W.over]
    (n : ℕ) (b : AlgebraicTopology.Singular.IntegralSingularHomology 2 (ComplexPoint W.over))
    (a₀ : EdidinGrahamStablePair (K := ℂ) 1 1 0) :
    let P := degreeStableMapProperty W n b
    let A := TargetPresheafAction.ofModObj T1 W.over
    ∀ (hP : ∀ (V : Over S) (g : (yonedaGrp.obj T1).obj (op V))
        (X : MarkedMapObject W.over.hom V.hom n), P.prop ⟨op V⟩ X →
          P.prop ⟨op V⟩ ((markedMapPostcompAct A n V g).obj X))
      (hX : (∀ V, IsGroupoid (P.fullsubcategory.obj ⟨V⟩)) ∧
        P.fullsubcategory.IsStack (Scheme.fppfTopology.over S)),
    let X : FppfSliceStack S := ⟨P.fullsubcategory,hX⟩
    let act := restrictMarkedMapCoherentAction A n P hP
    ∀ (act' : CoherentGroupPresheafAction (yonedaGrp.obj T1) X.val), act' = act →
    letI := a₀.pair.action
    letI := a₀.pair.torsorObject.act
    let π := a₀.pair.torsorObject.π
    let q := stackActionQuotientForget T1 X act'
    let M := (a₀.mixed q).X.toSchPseudofunctor
    let z := (a₀.principalProjection q).left
    let u := fun x : (a₀.principalCover q).X.toSchPseudofunctor.CoGrothendieck => x.fiber.snd.down.as
    ∀ a : (stackActionQuotient T1 X act').X.toSchPseudofunctor ⟶ markedCurveStack n,
      (∀ a' : (stackActionQuotient T1 X act).X.toSchPseudofunctor ⟶ markedCurveStack n,
        HEq a' a → VerticalLabelledCurves W n b hP hX a') →
    let H : M ⟶ markedCurveStack n := (a₀.toQuotient q).left ≫ a
    goodPairSectionTest a₀ X act' (VerticalSectionWitness W n b π z u H) := by
  intro P A hP hX X act act' e
  subst act'
  intro π q M z u a h H
  exact verticalSectionTest W n b a₀ hP hX a (h a HEq.rfl)

end HodgeAtoms
