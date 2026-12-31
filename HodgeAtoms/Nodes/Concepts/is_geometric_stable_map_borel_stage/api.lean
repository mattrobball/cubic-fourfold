module

public import HodgeAtoms.Nodes.Concepts.is_geometric_stable_map_borel_stage
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_axioms.divisor_equation.correlator_evaluation_public.gwVirtualDimension
import all HodgeAtoms.Nodes.Concepts.is_geometric_stable_map_borel_stage
import HodgeAtoms.Nodes.Concepts.is_stable_map_associated_borel_stage.api

public section

open CategoryTheory AlgebraicGeometry TauCeti.AlgebraicGeometry HodgeAtoms.Stack
open scoped MonObj Bicategory Pseudofunctor.StrongTrans

namespace HodgeAtoms

attribute [local instance] smallEtaleHasDerivedCategory instModObjOverSchemeSpecOfMkId_hodgeAtoms
set_option backward.isDefEq.respectTransparency false
set_option cleanup.letToHave false

/-- The virtual dimension of a geometric Borel stage is the virtual dimension of the space of
stable maps of its class. -/
theorem IsGeometricStableMapBorelStage.v_eq
    {Y : SmoothProjectiveComplexVariety}
    [ModObj (TauCeti.SplitTorus.groupScheme ℂ (ULift (Fin 1))).X Y.over]
    [MulAction ℂˣ (ComplexPoint Y.over)] {n : ℕ}
    {β : AlgebraicTopology.Singular.IntegralSingularHomology 2 (ComplexPoint Y.over)} {s : ℕ}
    {stage : FiniteBorelDescendantStage PUnit n s (2 * s)
      (borelApproximation (ComplexPoint Y.over) s) (borelApproximation PUnit s)}
    (h : IsGeometricStableMapBorelStage Y n β s stage) (c : PUnit) :
    stage.v c = gwVirtualDimension Y n β := by
  obtain ⟨_, _, _, _, r₁, r₀, _, _, -, -, hdim, -, -, _, _, -, hstage⟩ := h
  exact (hstage.v_eq c).trans hdim

end HodgeAtoms
