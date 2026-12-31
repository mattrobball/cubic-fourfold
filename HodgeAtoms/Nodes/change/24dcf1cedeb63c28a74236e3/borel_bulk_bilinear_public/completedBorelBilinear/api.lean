module

public import HodgeAtoms.Nodes.change.«24dcf1cedeb63c28a74236e3».borel_bulk_bilinear_public.completedBorelBilinear
import all HodgeAtoms.Nodes.change.«24dcf1cedeb63c28a74236e3».borel_bulk_bilinear_public.completedBorelBilinear

public section

namespace HodgeAtoms.EquivariantLoop

/-- The completed Borel extension is the map induced on graded completions. -/
theorem completedBorelBilinear_eq_map
    {Y₁ Y₂ Y₃ : Type} [TopologicalSpace Y₁] [MulAction ℂˣ Y₁] [ContinuousSMul ℂˣ Y₁]
    [TopologicalSpace Y₂] [MulAction ℂˣ Y₂] [ContinuousSMul ℂˣ Y₂]
    [TopologicalSpace Y₃] [MulAction ℂˣ Y₃] [ContinuousSMul ℂˣ Y₃]
    (h : BorelCohomologyRing Y₁ ℂ →ₗ[ℂ] BorelCohomologyRing Y₂ ℂ →ₗ[ℂ] BorelCohomologyRing Y₃ ℂ)
    (c : ℤ) (hh : BorelShiftsDegree h c) (d : ℕ+ → ℕ) :
    completedBorelBilinear h c hh d =
      NativeFilteredGradedModuleCompletion.bilinearMap
        (borelBulkDegreePiece Y₁ d) (borelBulkFiltration Y₁ d) (borelBulkFiltration_antitone Y₁ d)
        (borelBulkDegreePiece Y₂ d) (borelBulkFiltration Y₂ d) (borelBulkFiltration_antitone Y₂ d)
        (borelBulkDegreePiece Y₃ d) (borelBulkFiltration Y₃ d) (borelBulkFiltration_antitone Y₃ d)
        (borelBulkBilinear h d) c (borelBulkBilinear_mem h c hh d)
        (borelBulkBilinear_filtration_left h d) (borelBulkBilinear_filtration_right h d) := by
  rfl

end HodgeAtoms.EquivariantLoop
