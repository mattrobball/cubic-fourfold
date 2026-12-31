module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.shift_preservation.actual_module_action.actual_shift_fundamental_solution_intertwining.section_recursion.borel_stage_trivialization
import all HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.shift_preservation.actual_module_action.actual_shift_fundamental_solution_intertwining.section_recursion.borel_stage_trivialization

public section

namespace HodgeAtoms

theorem borelStageTrivialization_baseSet (Z : Type) [TopologicalSpace Z]
    [MulAction ℂˣ Z] [ContinuousSMul ℂˣ Z] (s : ℕ) (k : Fin (s + 1)) :
    (borelStageTrivialization Z s k).baseSet =
      TauCeti.ComplexProjectiveSpace.affineOpen k := by rfl

theorem borelStageRatioVec_apply (s : ℕ) (k : Fin (s + 1))
    (p : TauCeti.ComplexProjectiveSpace s) (t : Fin (s + 1)) :
    borelStageRatioVec s k p t = TauCeti.ComplexProjectiveSpace.ratio k t p := by rfl

end HodgeAtoms
