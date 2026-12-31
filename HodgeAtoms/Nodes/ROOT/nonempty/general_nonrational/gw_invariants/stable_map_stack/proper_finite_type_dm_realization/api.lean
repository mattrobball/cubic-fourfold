module

public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.stable_map_stack.proper_finite_type_dm_realization
import all HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.stable_map_stack.proper_finite_type_dm_realization

public section

namespace HodgeAtoms.Stack

open AlgebraicGeometry TauCeti.AlgebraicGeometry

/-- The stable-map realization is the stack over the base obtained from the fixed-degree slice. -/
theorem stableMapDMRealization_eq (Y : SmoothProjectiveComplexVariety) (n : ℕ)
    (β : AlgebraicTopology.Singular.IntegralSingularHomology 2 (ComplexPoint Y.over)) :
    stableMapDMRealization Y n β =
      StackOver.ofSlice _ (HilbertGraph.homologicalDegreeComponent_isGroupoid.{0} Y n β)
        (HilbertGraph.homologicalDegreeComponent_isStack.{0} Y n β) := by
  rfl

end HodgeAtoms.Stack
