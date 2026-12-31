module
public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.stable_map_stack.universal_curve_evaluations_and_forgetting.evaluation_morphisms
@[expose] public noncomputable section
open AlgebraicGeometry
namespace HodgeAtoms.Stack

/-- The universal curve, its universal target map and marked sections, the evaluation maps,
and the forgetful transformation for the fixed-degree stable-map stack. The universal target
maps use the restriction of the absolute scheme stack, and the forgetful transformation uses
the large-hom marked-curve presentation. The strong transformations in this package carry
their base-change compatibility; universalFamilyIdentification specifies the represented
curve and its markings after every schematic base change. -/
@[blueprint "ROOT.nonempty.general_nonrational.gw_invariants.stable_map_stack.universal_curve_evaluations_and_forgetting"]
def universalCurveEvaluationsAndForgetting (Y : SmoothProjectiveComplexVariety) (n : ℕ)
    (β : AlgebraicTopology.Singular.IntegralSingularHomology 2 (ComplexPoint Y.over)) :=
  (tautologicalCurve Y n β,
    universalTargetMorphism Y n β,
    universalSections Y n β,
    evaluationMorphisms Y n β,
    degreeForgetfulMorphism Y n β)

end HodgeAtoms.Stack
