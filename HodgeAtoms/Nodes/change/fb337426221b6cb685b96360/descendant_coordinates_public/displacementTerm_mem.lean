module

public meta import HodgeAtoms.Blueprint.Attr
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.graded_completions.curve_energy_and_cone_filtrations.homogeneous_module_completion
import HodgeAtoms.Nodes.change.«24dcf1cedeb63c28a74236e3».borel_bulk_bilinear_public.lof_tmul_mem_gradedTensorDegreePiece
public import HodgeAtoms.Nodes.change.f3571694dd239b4fd8351573.coefficient_filtration
public import HodgeAtoms.Nodes.change.f3571694dd239b4fd8351573.loop_polynomials_public.loopDegreePiece
import HodgeAtoms.Nodes.change.f3571694dd239b4fd8351573.loop_polynomials_public.single_mem_loopDegreePiece
import HodgeAtoms.Nodes.change.fb337426221b6cb685b96360.descendant_coordinates_public.coordinateIndex.api
public import HodgeAtoms.Nodes.change.fb337426221b6cb685b96360.descendant_coordinates_public.displacementTerm
public import TauCeti.GroupTheory.Finiteness

@[expose] public noncomputable section

open scoped TensorProduct DirectSum

namespace HodgeAtoms.FormalLoop

open NativeFilteredGradedModuleCompletion

variable (V : ℕ → Type) [∀ j, AddCommGroup (V j)] [∀ j, Module ℂ (V j)]


variable {V} (co : DescendantCoordinates V)


variable {M : Type} [AddCommMonoid M] (degM : M →+ ℤ) (energy : M →+ ℝ) (level : ℤ → ℕ)







/-- The terms of the universal displacement have degree two. -/
theorem displacementTerm_mem (a : {a : ℕ // 0 < a}) :
    displacementTerm (M := M) co a ∈
      loopDegreePiece (coefficientDegreePiece V co.weight) degM (fun k : ℤ => 2 * k) 2 := by
  refine single_mem_loopDegreePiece _ degM _ _ _ _ _ ?_
  rw [map_zero, sub_zero]
  refine EquivariantLoop.lof_tmul_mem_gradedTensorDegreePiece _ (co.deg a) _ _ _ ?_
  have h : (2 : ℤ) - 2 * (co.power a : ℤ) - (co.deg a : ℤ) = 2 - (co.weight a : ℕ) := by
    push_cast [DescendantCoordinates.weight]
    ring
  rw [h]
  exact coordinate_mem_degree co.weight a




end HodgeAtoms.FormalLoop
