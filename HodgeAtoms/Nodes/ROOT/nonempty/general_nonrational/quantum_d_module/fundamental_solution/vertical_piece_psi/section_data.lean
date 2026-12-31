module
public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.Concepts.stable_map_absolute_equivariant_perfect_obstruction_theory.comparison.base
public import HodgeAtoms.Nodes.Concepts.stable_map_absolute_equivariant_perfect_obstruction_theory.comparison.chart.api
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.quantum_d_module.fundamental_solution.vertical_piece_psi.api

public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.quantum_d_module.fundamental_solution.vertical_piece_psi.pointed
import HodgeAtoms.Nodes.Concepts.stable_map_absolute_equivariant_perfect_obstruction_theory.comparison.section.api
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.quantum_d_module.fundamental_solution.vertical_piece_psi.section.api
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


attribute [local irreducible] pointedQuotientEvaluationFunctor coherentActionUnitLabelledDiagram
/-- On the chart, recover the marked maps at the chosen section. On every
downstairs arrow use the evaluation square to retain the given classifier. -/
theorem verticalSectionData (W : SmoothProjectiveComplexVariety) [ModObj (T1).X W.over]
    (n : ℕ) (b : AlgebraicTopology.Singular.IntegralSingularHomology 2 (ComplexPoint W.over))
    {C M : SchPseudofunctor.{0}} (z : C ⟶ M) (H : M ⟶ markedCurveStack n) :
    let P := degreeStableMapProperty W n b
    let A := TargetPresheafAction.ofModObj T1 W.over
    ∀ (hP : ∀ (V : Over S) (g : (yonedaGrp.obj T1).obj (op V))
        (X : MarkedMapObject W.over.hom V.hom n), P.prop ⟨op V⟩ X →
          P.prop ⟨op V⟩ ((markedMapPostcompAct A n V g).obj X))
      (hX : (∀ V, IsGroupoid (P.fullsubcategory.obj ⟨V⟩)) ∧
        P.fullsubcategory.IsStack (Scheme.fppfTopology.over S)),
    let X : FppfSliceStack S := ⟨P.fullsubcategory,hX⟩
    let act := restrictMarkedMapCoherentAction A n P hP
    let J := inducedFunctor (map z).obj
    let K := Stacks.CategoryTheory.Functor.toInducedCategory (map z)
    let Q := quotientSlice (T1).X (Over.mk (𝟙 S))
    let E := torsorTotalSpace T1 ⋙ Mod.forget (D := Over S) (T1).X
    ∀ (V : M.CoGrothendieck ⥤ StackActionQuotientTotal T1 act),
    let R := V ⋙ forget _
    let B := (J ⋙ R) ⋙ forget Q
    ∀ (t : Q.CoGrothendieck) (r : R ⟶ (Functor.const _).obj t)
      (s : (map z ⋙ R) ⋙ forget Q ⟶ (map z ⋙ R) ⋙ E)
      (_hs : s ≫ Functor.whiskerLeft (map z ⋙ R) (torsorTotalProjection T1) = 𝟙 _)
      (χ : B ⋙ Over.forget S ≅ J ⋙ forget M)
      (u : ∀ x : C.CoGrothendieck, x.base ⟶ ((torsorTotalSpace T1).obj t).X.left)
      (_hu : ∀ x, (s.app x ≫ E.map (r.app ((map z).obj x))).left = χ.hom.app (K.obj x) ≫ u x),
    let L := (yonedaGrp.obj T1).singleObjSection.toFunctor
    (∀ m : ∀ x, P.fullsubcategory.obj ⟨op (B.obj x)⟩,
      let Z (x : InducedCategory _ (map z).obj) : LabelledTotal act.action :=
        ⟨op (L.obj (op (B.obj x))), m x⟩
      ∀ c : ∀ {x y}, (x ⟶ y) → (Z x ⟶ Z y),
      (letI : ∀ b, IsGroupoid (act.action.obj b) := fun b => action_fiber_isGroupoid act hX.1 b.as
       let T := grothSectionFunctor act.action (unopUnop _)
       ∃ e : ∀ x, T.obj (op (Z x)) = (V.obj (J.obj x)).fiber.val.obj (unitLabel (s.app x)),
         ∀ {a b : InducedCategory _ (map z).obj} (f : a ⟶ b), let k := V.map (J.map f)
           ∃ δ : unitLabel (s.app b) ⟶
             (schemeActionLabelsMap T1 ((torsorTotalSpace T1).map k.base)).obj (unitLabel (s.app a)),
             T.map (c f).op ≫ eqToHom (e a) ≫ (Functor.Fiber.fiberInclusion.map k.fiber).app
               (unitLabel (s.app a)) = eqToHom (e b) ≫ (V.obj (J.obj b)).fiber.val.map δ) →
        VerticalCurveModel (J ⋙ map H) (B := fun x => (B.obj x).left)
          (fun x => (m x).obj.of.obj.curve)
          (fun g => markedLabelCurve T1 W.over A n P hP (c g)) χ.hom.app) →
    let U := ((torsorTotalSpace T1).obj t).X
    let π := t.fiber.π
    pointedEvaluationDiagramTest T1 X act (map z ⋙ V) s (Functor.isoWhiskerLeft K χ) (fun p =>
    let P := degreeStableMapProperty W n b
    let A := TargetPresheafAction.ofModObj T1 W.over
    let L := (yonedaGrp.obj T1).singleObjSection.toFunctor
    let FX := map p ⋙ sliceExtensionTotalComparison P.fullsubcategory
    ∃ (hP : ∀ (V : Over S) (g : (yonedaGrp.obj T1).obj (op V))
        (X : MarkedMapObject W.over.hom V.hom n), P.prop ⟨op V⟩ X →
          P.prop ⟨op V⟩ ((markedMapPostcompAct A n V g).obj X))
      (B : InducedCategory _ (map z).obj ⥤ Over S)
      (χ : B ⋙ Over.forget S ≅ J ⋙ forget M)
      (v : ∀ x, B.obj x ⟶ U)
      (m : ∀ x, P.fullsubcategory.obj ⟨op (B.obj x)⟩),
      let Z (x : InducedCategory _ (map z).obj) :
        LabelledTotal (restrictMarkedMapCoherentAction A n P hP).action :=
        ⟨op (L.obj (op (B.obj x))), m x⟩
      ∃ (c : ∀ {x y}, (x ⟶ y) → (Z x ⟶ Z y))
        (i : ∀ x, FX.obj x ≅ (⟨B.obj (K.obj x), m (K.obj x)⟩ : P.fullsubcategory.CoGrothendieck)),
        (∀ {x y} (g : x ⟶ y), B.map g ≫ v y ≫ π = v x ≫ π) ∧
        (∀ x, (v (K.obj x)).left = χ.hom.app (K.obj x) ≫ u x) ∧
        (∀ x, c (𝟙 x) = 𝟙 _) ∧
        (∀ {x y w} (g : x ⟶ y) (k : y ⟶ w), c (g ≫ k) = c g ≫ c k) ∧
        (∀ {x y} (f : x ⟶ y), ∃ g : B.obj x ⟶ (T1).X,
          g • v x = B.map f ≫ v y ∧
          (c f).base.unop = ⟨(B.map f).op, (show B.obj x ⟶ (T1).X from g⁻¹)⟩) ∧
        (∀ x, (i x).hom.base.left ≫ χ.hom.app (K.obj x) =
          (sliceExtensionTotalComparisonProjection P.fullsubcategory).hom.app ((map p).obj x)) ∧
        (∀ {x y} (g : x ⟶ y),
          markedMapTotalCurveMap P ((i x).inv ≫ FX.map g ≫ (i y).hom) =
            markedLabelCurve T1 W.over A n P hP (c (K.map g))) ∧
        VerticalCurveModel (J ⋙ map H) (B := fun x => (B.obj x).left)
          (fun x => (m x).obj.of.obj.curve)
          (fun g => markedLabelCurve T1 W.over A n P hP (c g)) χ.hom.app) := by
  intro P A hP hX X act J K Q E V R B t r s hs χ u hu L model U π
  refine verticalPointedTest T1 X act z V t r s hs χ _ ?_
  intro hb m Z c hi hc hl hδ p FX hrec
  obtain ⟨i, bi, ni⟩ := hrec (fun x => m (K.obj x)) _
    (markedLabelledPointComparison T1 W.over A n P hP (K ⋙ B) (fun x => m (K.obj x)))
  exact ⟨hP, B, χ, fun x => s.app x ≫ E.map (r.app (J.obj x)), m, c, i, hb, hu,
    hi, hc, hl, bi, ni, model m c hδ⟩

end HodgeAtoms
