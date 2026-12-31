module
public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.Concepts.stable_map_equivariant_two_term_resolution.curve_lift
public import HodgeAtoms.Nodes.Concepts.stable_map_equivariant_two_term_resolution.line_system_modules
import HodgeAtoms.Nodes.Concepts.stable_map_equivariant_two_term_resolution.lift_evaluation.api

public noncomputable section
open CategoryTheory AlgebraicGeometry TauCeti.AlgebraicGeometry HodgeAtoms.Stack
namespace HodgeAtoms
variable {B : Scheme.{0}} {n : ℕ} {Y G : Over B} [GrpObj G] [ModObj G Y]
  {L K : MarkedLineSystem Y n}

/-- Evaluation of a linearized system of lines along any marking inherits a linearization compatible with base change. -/
theorem frameLiftEvaluation (V : FrameLineLift G L) (i : Fin n) :
    Nonempty (FrameModuleLift G (L.evaluation i)) :=
  frameLiftEvaluationAux V i

end HodgeAtoms
