module
public meta import HodgeAtoms.Blueprint.Attr
import HodgeAtoms.Nodes.«def».qrr_flow.grr.proj.api
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_axioms.divisor_equation.correlator_evaluation_public.schemePowerProjTop

public section
open AlgebraicGeometry CategoryTheory TauCeti.AlgebraicGeometry
namespace HodgeAtoms.Stack

/-- The last projection on complex points after a chart map. -/
theorem qrrFlowProjectedLine (Y Z : Over (Spec (.of ℂ))) (f : Z ⟶ schemePower Y 3) :
    Point.continuousMap (f ≫ Over.homMk (Limits.WidePullback.π (fun _ : Fin 3 => Y.hom) 2)
      (Limits.WidePullback.π_arrow (fun _ : Fin 3 => Y.hom) 2)) =
      (schemePowerProjTop Y 3 2).hom.comp (complexAnalytification.map f).hom := by
  exact qrrFlowGRRProjectedLine (2 : Fin 3) Y Z f

end HodgeAtoms.Stack
