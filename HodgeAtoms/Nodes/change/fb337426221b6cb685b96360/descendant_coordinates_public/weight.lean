module

public meta import HodgeAtoms.Blueprint.Attr
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.graded_completions.curve_energy_and_cone_filtrations.homogeneous_module_completion
public import HodgeAtoms.Nodes.change.fb337426221b6cb685b96360.descendant_coordinates

@[expose] public noncomputable section

open scoped TensorProduct DirectSum

namespace HodgeAtoms.FormalLoop

open NativeFilteredGradedModuleCompletion

variable (V : ℕ → Type) [∀ j, AddCommGroup (V j)] [∀ j, Module ℂ (V j)]


variable {V} (co : DescendantCoordinates V)

/-- The degree of the insertion `φ_a z^(k_a)`, namely `co.deg a + 2 * co.power a`. -/
abbrev DescendantCoordinates.weight (a : {a : ℕ // 0 < a}) : ℕ := co.deg a + 2 * co.power a












end HodgeAtoms.FormalLoop
