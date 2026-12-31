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
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.quantum_d_module.fundamental_solution.vertical_piece_psi.source.api
import HodgeAtoms.Nodes.Concepts.coherent_stack_quotient_diagram_public.coherentStackQuotientDiagram.evaluationIdDefs.api
public import HodgeAtoms.Nodes.Concepts.stable_map_labelled_curve_forgetting
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.quantum_d_module.fundamental_solution.vertical_piece_psi.witness.api
import HodgeAtoms.Nodes.change.geometric_borel_descendant_value.stage_marking_swap.line_reindex.curve_forgetting_reindex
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

/-- The labelled forgetting of the target preserves the actual marked
source family, including the map of curves of every labelled arrow. -/
theorem verticalForgettingModel (W : SmoothProjectiveComplexVariety) [ModObj (T1).X W.over]
    (n : ℕ) (b : AlgebraicTopology.Singular.IntegralSingularHomology 2 (ComplexPoint W.over)) (hT : IsSplitTorusOver T1) :
    let P := degreeStableMapProperty W n b
    let A := TargetPresheafAction.ofModObj T1 W.over
    ∀ (hP : ∀ (V : Over S) (g : (yonedaGrp.obj T1).obj (op V))
        (X : MarkedMapObject W.over.hom V.hom n), P.prop ⟨op V⟩ X →
          P.prop ⟨op V⟩ ((markedMapPostcompAct A n V g).obj X))
      (hX : (∀ V, IsGroupoid (P.fullsubcategory.obj ⟨V⟩)) ∧
        P.fullsubcategory.IsStack (Scheme.fppfTopology.over S)),
    let act := restrictMarkedMapCoherentAction A n P hP
    ∀ (hZ : (∀ V, IsGroupoid ((prestableCurveStack n S).obj ⟨V⟩)) ∧
      (prestableCurveStack n S).IsStack (Scheme.fppfTopology.over S)),
    let Z : FppfSliceStack S := ⟨prestableCurveStack n S,hZ⟩
    ∀ (c : act.action ⟶ (trivialCoherentAction (yonedaGrp.obj T1) Z.val).action),
    HEq c (stableMapLabelledCurveForgetting W T1 hT n b).choose →
    VerticalSourceModels W n b hP hX hZ c := by
  intro P A hP hX act hZ Z c hc
  have e : c = stableMapLabelledCurveForgettingWitness W T1 hT n b :=
    eq_of_heq (hc.trans (heq_of_eq (stableMapLabelledCurveForgetting_choose_eq_witness W T1 hT n b)))
  rw [e]
  exact verticalLabelledForgetting W n b hT hP hX hZ

end HodgeAtoms
