module

public import HodgeAtoms.Nodes.change.f3571694dd239b4fd8351573.borel_bulk_completion
import all HodgeAtoms.Nodes.change.f3571694dd239b4fd8351573.borel_bulk_completion
import HodgeAtoms.Nodes.change.f3571694dd239b4fd8351573.coefficient_filtration_public.coefficientFiltration.api

public section

namespace HodgeAtoms.EquivariantLoop

/-- The filtration in bulk variables is the tensor image of the bulk ideal. -/
theorem borelBulkFiltration_eq_map₂
    (Y : Type) [TopologicalSpace Y] [MulAction ℂˣ Y] [ContinuousSMul ℂˣ Y]
    (d : ℕ+ → ℕ) (n : ℕ) :
    borelBulkFiltration Y d n =
      Submodule.map₂ (TensorProduct.mk ℂ (BorelCohomologyRing Y ℂ) (ConeBulkSuperPoly ℂ d))
        ⊤ ((coneBulkSuperFiltration ℂ d n).restrictScalars ℂ) := by
  exact FormalLoop.coefficientFiltration_eq_map₂
    (fun k : ℕ => (borelCohomology (ModuleCat.of ℂ ℂ) Y k : Type)) d n

end HodgeAtoms.EquivariantLoop
