module
public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.Concepts.stable_map_absolute_equivariant_perfect_obstruction_theory.comparison.base
public import HodgeAtoms.Nodes.Concepts.stable_map_absolute_equivariant_perfect_obstruction_theory.comparison.chart.api
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.quantum_d_module.fundamental_solution.vertical_piece_psi.api

public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.quantum_d_module.fundamental_solution.vertical_piece_psi.pointed
import HodgeAtoms.Nodes.Concepts.stable_map_absolute_equivariant_perfect_obstruction_theory.comparison.section.api
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.quantum_d_module.fundamental_solution.vertical_piece_psi.section.api
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.quantum_d_module.fundamental_solution.vertical_piece_psi.section_data
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.quantum_d_module.fundamental_solution.vertical_piece_psi.associated_diagram
import all HodgeAtoms.Nodes.Concepts.stable_map_absolute_equivariant_perfect_obstruction_theory.section_family.specialize
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.quantum_d_module.fundamental_solution.vertical_piece_psi.descent.api
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.quantum_d_module.fundamental_solution.vertical_piece_psi.test.api
import all HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.quantum_d_module.fundamental_solution.vertical_piece_psi.test.api
import all HodgeAtoms.Nodes.def.stack_layer.grothendieck_section_functor
import all HodgeAtoms.Nodes.def.stack_layer.cogrothendieck_precomp
import all HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.stable_map_stack.prestable_curve_stack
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
attribute [local irreducible] stackActionQuotientSlicePresentation stackActionQuotientForget actionQuotientUnderlyingTestMarking
/-- Over each labelled stable map, the forgetful cocone has the original
marked curve as its total space, compatibly with all labelled arrows. -/
def VerticalSourceModels (W : SmoothProjectiveComplexVariety) [ModObj (T1).X W.over]
    (n : ℕ) (b : AlgebraicTopology.Singular.IntegralSingularHomology 2 (ComplexPoint W.over)) :
    let P := degreeStableMapProperty W n b
    let A := TargetPresheafAction.ofModObj T1 W.over
    ∀ (hP : ∀ (V : Over S) (g : (yonedaGrp.obj T1).obj (op V))
        (X : MarkedMapObject W.over.hom V.hom n), P.prop ⟨op V⟩ X →
          P.prop ⟨op V⟩ ((markedMapPostcompAct A n V g).obj X))
      (hX : (∀ V, IsGroupoid (P.fullsubcategory.obj ⟨V⟩)) ∧
        P.fullsubcategory.IsStack (Scheme.fppfTopology.over S)),
    let _X : FppfSliceStack S := ⟨P.fullsubcategory,hX⟩
    let act := restrictMarkedMapCoherentAction A n P hP
    ∀ (hZ : (∀ V, IsGroupoid ((prestableCurveStack n S).obj ⟨V⟩)) ∧
      (prestableCurveStack n S).IsStack (Scheme.fppfTopology.over S)),
    let Z : FppfSliceStack S := ⟨prestableCurveStack n S,hZ⟩
    ∀ (_c : act.action ⟶ (trivialCoherentAction (yonedaGrp.obj T1) Z.val).action), Prop := by
  intro P A hP hX X act hZ Z c
  letI : ∀ b, IsGroupoid (act.action.obj b) := fun b => action_fiber_isGroupoid act hX.1 b.as
  let T := grothSectionFunctor act.action (unopUnop _)
  let F := grothendieckPrecomp
    (CategoryTheory.Grothendieck.forget (deloopedPresheaf (yonedaGrp.obj T1))) Z.val
  let L := Pseudofunctor.Grothendieck.map c ⋙ F
  let R := fun x : LabelledTotal act.action =>
    (⟨(L.obj (T.obj (op x))).base.unop, (L.obj (T.obj (op x))).fiber⟩ : Z.val.CoGrothendieck)
  let k := fun {x y : LabelledTotal act.action} (g : x ⟶ y) =>
    coGrothUnrevHom hZ.1 (a := R x) (b := R y) (L.map (T.map g.op))
  let H := coGrothendieckPrecomp (Over.forget S) (markedCurveStack n)
  let v := fun x => H.obj (R x)
  let M := fun x => MarkedCurveSections.familyOf (T := (v x).base) (v x).fiber
  let C := fun x : LabelledTotal act.action => x.fiber.obj.of.obj.curve
  exact ∃ e : ∀ x, yoneda.obj (C x).total ≅ (M x).space.left.obj,
    (∀ x, (e x).hom ≫ (M x).space.hom.hom = yoneda.map (C x).toBase) ∧
    (∀ x i, yoneda.map ((C x).marking i) ≫ (e x).hom = ((M x).marking i).hom) ∧
    ∀ {x y} (g : x ⟶ y), yoneda.map (markedLabelCurve T1 W.over A n P hP g) ≫ (e y).hom =
      (e x).hom ≫ Stack.markedCurveTotalMap (H.map (k g))

attribute [local irreducible] sliceExtensionTotalComparison
/-- Read the quotient classifier by evaluating the forgetful cocone. -/
theorem verticalCoconeModel (W : SmoothProjectiveComplexVariety) [ModObj (T1).X W.over]
    (n : ℕ) (b : AlgebraicTopology.Singular.IntegralSingularHomology 2 (ComplexPoint W.over)) :
    let P := degreeStableMapProperty W n b
    let A := TargetPresheafAction.ofModObj T1 W.over
    ∀ (hP : ∀ (V : Over S) (g : (yonedaGrp.obj T1).obj (op V))
        (X : MarkedMapObject W.over.hom V.hom n), P.prop ⟨op V⟩ X →
          P.prop ⟨op V⟩ ((markedMapPostcompAct A n V g).obj X))
      (hX : (∀ V, IsGroupoid (P.fullsubcategory.obj ⟨V⟩)) ∧
        P.fullsubcategory.IsStack (Scheme.fppfTopology.over S)),
    let X : FppfSliceStack S := ⟨P.fullsubcategory,hX⟩
    let act := restrictMarkedMapCoherentAction A n P hP
    ∀ (hZ : (∀ V, IsGroupoid ((prestableCurveStack n S).obj ⟨V⟩)) ∧
      (prestableCurveStack n S).IsStack (Scheme.fppfTopology.over S)),
    let Z : FppfSliceStack S := ⟨prestableCurveStack n S,hZ⟩
    ∀ (c : act.action ⟶ (trivialCoherentAction (yonedaGrp.obj T1) Z.val).action),
    VerticalSourceModels W n b hP hX hZ c →
    let Y := stackActionQuotientSlicePresentation T1 X act
    ∀ (d : Y.1 ⟶ Z.val),
    IsTorsorQuotientCoconeEvaluationId T1 X Z act c d →
    ∀ (i : Y.1 ⟶ (Over.forget S).op.toPseudofunctor.comp (sliceExtension Y.1)),
    IsSliceInclusion.{1,0,0,1} Y.1 i →
    ∀ a : (stackActionQuotient T1 X act).X.toSchPseudofunctor ⟶ markedCurveStack n,
    Nonempty (i ≫ (Over.forget S).op.toPseudofunctor.whiskerLeft a ≅ d) →
    VerticalLabelledCurves W n b hP hX a := by
  intro P A hP hX X act hZ Z c model Y d hd i hi a hcell
  unfold VerticalLabelledCurves
  intro Q Y' D _ I V B χ s hs L m U arrows h
  refine hcell.elim fun cell => ?_
  let : ∀ b, IsGroupoid (act.action.obj b) := fun b => action_fiber_isGroupoid act hX.1 b.as
  let T := grothSectionFunctor act.action (unopUnop _)
  refine h.elim fun e he => ?_
  refine verticalEvaluatedModel T1 (X := X) (A := act) hZ c d hd hi a cell I s hs
    (fun x => T.obj (op (U x))) (fun f => T.map (arrows f).op) e he
    (fun x => rfl) χ.hom.app ?_ (fun x => (m x).obj.of.obj.curve)
    (fun f => markedLabelCurve T1 W.over A n P hP (arrows f)) ?_
  · intro x
    refine Eq.trans ?_ ((actionQuotientUnderlyingTestMarking T1 X act).property (I.obj x)).symm
    with_unfolding_all exact eqToHom_trans (congrArg Over.left (Functor.congr_obj Y.2.property
      ((sliceExtensionTotalComparison Y.1).obj (I.obj x)))) ((I.obj x).fiber.property)
  · refine model.elim fun t ht => ?_
    exact ⟨fun x => t (U x), fun x => ht.1 (U x), fun x => ht.2.1 (U x), fun f => ht.2.2 (arrows f)⟩

end HodgeAtoms
