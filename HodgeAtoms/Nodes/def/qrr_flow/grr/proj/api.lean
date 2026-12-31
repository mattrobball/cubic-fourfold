module
public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_axioms.divisor_equation.correlator_evaluation_public.schemePowerProjTop
import all HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_axioms.divisor_equation.correlator_evaluation_public.schemePowerProjTop

public section
open AlgebraicGeometry CategoryTheory TauCeti.AlgebraicGeometry
namespace HodgeAtoms.Stack

/-- A factor projection on complex points after a chart map. -/
theorem qrrFlowGRRProjectedLine {ar : ℕ} (pos : Fin ar) (Y Z : Over (Spec (.of ℂ))) (f : Z ⟶ schemePower Y ar) :
    Point.continuousMap (f ≫ Over.homMk (Limits.WidePullback.π (fun _ : Fin ar => Y.hom) pos)
      (Limits.WidePullback.π_arrow (fun _ : Fin ar => Y.hom) pos)) =
      (schemePowerProjTop Y ar pos).hom.comp (complexAnalytification.map f).hom := by
  unfold schemePowerProjTop
  let t : schemePower Y ar ⟶ Y := Over.homMk (Limits.WidePullback.π (fun _ : Fin ar => Y.hom) pos)
    (Limits.WidePullback.π_arrow (fun _ : Fin ar => Y.hom) pos)
  exact congrArg (fun g : complexAnalytification.obj Z ⟶ complexAnalytification.obj Y => g.hom)
    (complexAnalytification.map_comp f t)
end HodgeAtoms.Stack
