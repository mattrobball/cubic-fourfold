module

public meta import HodgeAtoms.Blueprint.Attr
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.graded_completions.curve_energy_and_cone_filtrations.homogeneous_module_completion.api.functoriality_public.limitProj
import HodgeAtoms.Nodes.change.«24dcf1cedeb63c28a74236e3».borel_bulk_bilinear_public.lof_tmul_mem_gradedTensorDegreePiece
import HodgeAtoms.Nodes.change.f3571694dd239b4fd8351573.loop_polynomials_public.single_mem_loopDegreePiece
public import HodgeAtoms.Nodes.change.fb337426221b6cb685b96360.descendant_coordinates_public.descendantLoopModule
public import Mathlib.Topology.Compactness.Paracompact
public import TauCeti.Topology.Algebra.ProperAction.Basic

public noncomputable section

open scoped TensorProduct DirectSum

namespace HodgeAtoms.FormalLoop

open NativeFilteredGradedModuleCompletion

variable (V : ℕ → Type) [∀ j, AddCommGroup (V j)] [∀ j, Module ℂ (V j)]


variable {V} (co : DescendantCoordinates V)


variable {M : Type} [AddCommMonoid M] (degM : M →+ ℤ) (energy : M →+ ℝ) (level : ℤ → ℕ)










/-- The dilaton shift `z · 1` for a class `one` of degree zero. -/
@[blueprint "dilaton_shift"]
def dilatonShift (one : V 0) : descendantLoopModule co degM energy level :=
  of (loopDegreePiece (coefficientDegreePiece V co.weight) degM fun k : ℤ => 2 * k)
    (loopFiltration (coefficientFiltration V co.weight) energy level)
    (loopFiltration_antitone _ (coefficientFiltration_antitone V co.weight) energy level) 2
    ⟨Finsupp.single 0 (Finsupp.single 1 (DirectSum.lof ℂ ℕ V 0 one ⊗ₜ 1)), by
      refine single_mem_loopDegreePiece _ degM _ _ _ _ _ ?_
      rw [map_zero, sub_zero]
      refine EquivariantLoop.lof_tmul_mem_gradedTensorDegreePiece _ 0 _ _ _ ?_
      exact one_mem_coneBulkSuperGrading_zero ℂ co.weight⟩

end HodgeAtoms.FormalLoop
