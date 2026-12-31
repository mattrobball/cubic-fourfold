module

public import HodgeAtoms.Nodes.ROOT.low_degree_hodge_classes.low_degree_hodge_dimensions.structure_sheaf_cohomology.hypersurface_structure_sequence.hypersurface_exact_sequence.associated_sheaf_exact.chart_tilde_identification.multiplication_by_cubic_graded_module_map
import all HodgeAtoms.Nodes.ROOT.low_degree_hodge_classes.low_degree_hodge_dimensions.structure_sheaf_cohomology.hypersurface_structure_sequence.hypersurface_exact_sequence.associated_sheaf_exact.chart_tilde_identification.multiplication_by_cubic_graded_module_map

public section

namespace HodgeAtoms

/-- Multiplication by a homogeneous cubic, as a linear map, sends `b` to `F * b`. -/
theorem multiplicationByCubicGradedModuleMap_apply
    (F : MvPolynomial (Fin 6) ℂ)
    (hF : F ∈ MvPolynomial.homogeneousSubmodule (Fin 6) ℂ 3)
    (b : MvPolynomial (Fin 6) ℂ) :
    (multiplicationByCubicGradedModuleMap F hF).1 b = F * b := by
  simp [multiplicationByCubicGradedModuleMap]

end HodgeAtoms
