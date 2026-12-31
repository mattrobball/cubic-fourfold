module

public meta import HodgeAtoms.Blueprint.Attr
import HodgeAtoms.Nodes.change.fb337426221b6cb685b96360.completed_homogeneous_sum
public import HodgeAtoms.Nodes.change.fb337426221b6cb685b96360.descendant_coordinates_public.descendantLoopModule
public import HodgeAtoms.Nodes.change.fb337426221b6cb685b96360.descendant_coordinates_public.displacementTerm_finite
public import HodgeAtoms.Nodes.change.fb337426221b6cb685b96360.descendant_coordinates_public.displacementTerm_mem

public noncomputable section

open scoped TensorProduct DirectSum

namespace HodgeAtoms.FormalLoop

open NativeFilteredGradedModuleCompletion

variable (V : ℕ → Type) [∀ j, AddCommGroup (V j)] [∀ j, Module ℂ (V j)]


variable {V} (co : DescendantCoordinates V)


variable {M : Type} [AddCommMonoid M] (degM : M →+ ℤ) (energy : M →+ ℝ) (level : ℤ → ℕ)









/-- The universal displacement `t(z) = Σ_a t_a φ_a z^(k_a)`. -/
@[blueprint "universal_displacement"]
def universalDisplacement : descendantLoopModule co degM energy level :=
  completedSum (loopDegreePiece (coefficientDegreePiece V co.weight) degM fun k : ℤ => 2 * k)
    (loopFiltration (coefficientFiltration V co.weight) energy level)
    (loopFiltration_antitone _ (coefficientFiltration_antitone V co.weight) energy level) 2
    (fun a => ⟨displacementTerm co a, displacementTerm_mem co degM a⟩)
    (displacementTerm_finite co energy level)


end HodgeAtoms.FormalLoop
