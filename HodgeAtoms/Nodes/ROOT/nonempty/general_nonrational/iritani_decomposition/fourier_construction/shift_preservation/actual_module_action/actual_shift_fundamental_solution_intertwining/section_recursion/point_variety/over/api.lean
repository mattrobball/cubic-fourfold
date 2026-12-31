module

public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.shift_preservation.actual_module_action.actual_shift_fundamental_solution_intertwining.section_recursion.point_variety
import all HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.shift_preservation.actual_module_action.actual_shift_fundamental_solution_intertwining.section_recursion.point_variety

public section

open AlgebraicGeometry CategoryTheory

namespace HodgeAtoms

/-- The point variety over the complex numbers is the identity of the complex point scheme. -/
theorem pointVariety_over :
    pointVariety.over = Over.mk (𝟙 (Spec (CommRingCat.of ℂ))) := by rfl

end HodgeAtoms
