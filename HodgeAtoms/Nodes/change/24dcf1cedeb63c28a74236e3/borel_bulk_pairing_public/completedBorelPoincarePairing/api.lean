module

public import HodgeAtoms.Nodes.change.«24dcf1cedeb63c28a74236e3».borel_bulk_pairing_public.completedBorelPoincarePairing
import all HodgeAtoms.Nodes.change.«24dcf1cedeb63c28a74236e3».borel_bulk_pairing_public.completedBorelPoincarePairing
import HodgeAtoms.Nodes.change.«24dcf1cedeb63c28a74236e3».borel_bulk_bilinear_public.completedBorelBilinear.api

public section

namespace HodgeAtoms.EquivariantLoop

/-- The completed pairing is induced by the polynomial pairing on filtered quotients. -/
theorem completedBorelPoincarePairing_eq_map
    {Y : Type} [TopologicalSpace Y] [MulAction ℂˣ Y] [ContinuousSMul ℂˣ Y]
    (m : ℕ) [ChartedSpace (Fin m → ℂ) Y] (hY : BorelStageComplexManifolds Y m)
    (d : ℕ+ → ℕ) :
    completedBorelPoincarePairing m hY d =
      NativeFilteredGradedModuleCompletion.bilinearMap
        (borelBulkDegreePiece Y d) (borelBulkFiltration Y d) (borelBulkFiltration_antitone Y d)
        (borelBulkDegreePiece Y d) (borelBulkFiltration Y d) (borelBulkFiltration_antitone Y d)
        (borelBulkDegreePiece PUnit.{1} d) (borelBulkFiltration PUnit.{1} d)
        (borelBulkFiltration_antitone PUnit.{1} d) (borelBulkBilinear (borelPoincarePairing m hY) d)
        (-(2 * m)) (borelBulkBilinear_mem (borelPoincarePairing m hY) (-(2 * m))
          (borelPoincarePairing_shiftsDegree m hY) d)
        (borelBulkBilinear_filtration_left (borelPoincarePairing m hY) d)
        (borelBulkBilinear_filtration_right (borelPoincarePairing m hY) d) := by
  exact completedBorelBilinear_eq_map (borelPoincarePairing m hY) (-(2 * m))
    (borelPoincarePairing_shiftsDegree m hY) d

end HodgeAtoms.EquivariantLoop
