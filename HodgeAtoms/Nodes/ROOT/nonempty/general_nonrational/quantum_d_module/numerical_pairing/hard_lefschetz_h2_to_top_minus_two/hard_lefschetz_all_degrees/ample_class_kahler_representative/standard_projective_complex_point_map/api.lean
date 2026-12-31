module
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.quantum_d_module.numerical_pairing.hard_lefschetz_h2_to_top_minus_two.hard_lefschetz_all_degrees.ample_class_kahler_representative.standard_projective_complex_point_map
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.line_counts.standard_projective_comparison.api
import all HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.quantum_d_module.numerical_pairing.hard_lefschetz_h2_to_top_minus_two.hard_lefschetz_all_degrees.ample_class_kahler_representative.standard_projective_complex_point_map

public section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits

namespace HodgeAtoms

/-- The standard homogeneous-coordinate map is the inverse comparison applied to the
homogeneous-coordinate point of the line. -/
theorem standardProjectiveComplexPointMap_apply (n : ℕ)
    (q : TauCeti.ComplexProjectiveSpace n) :
    standardProjectiveComplexPointMap n q =
      Point.map (Over.homMk (standardProjectiveComparison n).inv
        (standardProjectiveComparison_inv_toBase n))
        (AlgebraicGeometry.ComplexProjectiveSpace.projectivizationToComplexPoint
          (TauCeti.ComplexProjectiveSpace.homeomorphProjectivization n q)) := by
  rfl

end HodgeAtoms
