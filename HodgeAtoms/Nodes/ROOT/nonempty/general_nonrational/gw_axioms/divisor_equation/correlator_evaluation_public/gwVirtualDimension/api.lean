module

public meta import HodgeAtoms.Blueprint.Attr
import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_axioms.divisor_equation.correlator_evaluation_public.gwVirtualDimension
import all HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_axioms.divisor_equation.correlator_evaluation_public.gwVirtualDimension

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits Opposite AlgebraicGeometry TauCeti.AlgebraicGeometry
open AlgebraicTopology AlgebraicTopology.Singular
open scoped TensorProduct DirectSum

namespace HodgeAtoms.Stack


/-- Adding a marking raises the virtual dimension by one. -/
theorem gwVirtualDimension_succ (Y : SmoothProjectiveComplexVariety) (n : ℕ)
    (β : IntegralSingularHomology 2 (ComplexPoint Y.over)) :
    gwVirtualDimension Y (n + 1) β = gwVirtualDimension Y n β + 1 := by
  simp only [gwVirtualDimension]
  push_cast
  ring









end HodgeAtoms.Stack
