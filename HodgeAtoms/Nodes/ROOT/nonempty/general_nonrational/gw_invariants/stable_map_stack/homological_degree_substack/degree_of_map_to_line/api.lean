module
public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.stable_map_stack.homological_degree_substack.degree_of_map_to_line
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.line_counts.standard_projective_comparison
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes.homological_class_compatibility.projective_line_chern_euler_degree.serretwist
import all HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.stable_map_stack.homological_degree_substack.degree_of_map_to_line
public section
open CategoryTheory AlgebraicGeometry TauCeti.AlgebraicGeometry
namespace HodgeAtoms

/-- `O(1)` on the projective line is the Serre twist of the `Proj` model, pulled back along the
canonical comparison isomorphism. -/
theorem projectiveLineO1_eq_pullback :
    projectiveLineO1 = (InvertibleSheaf.pullback (standardProjectiveComparison 1).inv).obj
      (projectiveLineSerreTwist 1) := by
  unfold projectiveLineO1
  rfl

end HodgeAtoms
