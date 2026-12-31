module

public import HodgeAtoms.Nodes.ROOT.low_degree_hodge_classes.low_degree_hodge_dimensions.structure_sheaf_cohomology.hypersurface_structure_sequence.hypersurface_exact_sequence.associated_sheaf_exact.chart_tilde_identification.r_minus_three_graded_module
import all HodgeAtoms.Nodes.ROOT.low_degree_hodge_classes.low_degree_hodge_dimensions.structure_sheaf_cohomology.hypersurface_structure_sequence.hypersurface_exact_sequence.associated_sheaf_exact.chart_tilde_identification.r_minus_three_graded_module

public section

namespace HodgeAtoms

/-- The degree-`n` piece of `R(-3)` is the total-degree piece of degree `n - 3` if
`n - 3 ≥ 0`, and zero otherwise. -/
theorem rMinusThreeGradedModule_apply (n : ℤ) :
    rMinusThreeGradedModule n =
      (fun d : ℤ =>
        if 0 ≤ d then MvPolynomial.homogeneousSubmodule (Fin 6) ℂ d.toNat else ⊥) (n + -3) := by
  rw [rMinusThreeGradedModule, TauCeti.Graded.shift_apply]

end HodgeAtoms
