module
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.genus_zero_gluing.one_node.node_chart_arrow
import all HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.genus_zero_gluing.one_node.node_chart_arrow

public section
open CategoryTheory AlgebraicGeometry
namespace HodgeAtoms.Stack

/-- The chart arrow lies over the chosen test morphism. -/
theorem nodeChartArrow_base {S T : Scheme.{0}} (u : S ⟶ T) :
    (nodeChartArrow u).base = u := by rfl

end HodgeAtoms.Stack
