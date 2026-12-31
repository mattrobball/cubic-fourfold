module

public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes.homological_class_compatibility.projective_line_chern_euler_degree.serretwist
public import HodgeAtoms.Nodes.«def».concept.stable_map_polarization.data_leaf1
import all HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes.homological_class_compatibility.projective_line_chern_euler_degree.serretwist

public section

namespace HodgeAtoms

/-- The degree-one Serre twist on `Proj ℂ[X₀, X₁]` is the second component of
`standardProjectiveO1 1`: both are the invertible sheaf with underlying module
`Proj.twistingSheaf _ 1`. -/
theorem projectiveLineSerreTwist_one_eq_standardProjectiveO1_two :
    projectiveLineSerreTwist 1 = (standardProjectiveO1 1).2 := by
  rfl

end HodgeAtoms
