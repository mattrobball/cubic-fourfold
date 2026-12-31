module

public import HodgeAtoms.Nodes.change.«24dcf1cedeb63c28a74236e3».borel_poincare_pairing
import HodgeAtoms.Nodes.change.«24dcf1cedeb63c28a74236e3».borel_cup_graded_comm

public section

namespace HodgeAtoms.EquivariantLoop

variable {Y : Type} [TopologicalSpace Y] [MulAction ℂˣ Y] [ContinuousSMul ℂˣ Y]
  (m : ℕ) [ChartedSpace (Fin m → ℂ) Y] (hY : BorelStageComplexManifolds Y m)

/-- The Borel Poincare pairing has the graded symmetry of the cup product. -/
theorem borelPoincarePairing_lof_gradedComm (p q : ℕ)
    (a : borelCohomology (ModuleCat.of ℂ ℂ) Y p)
    (b : borelCohomology (ModuleCat.of ℂ ℂ) Y q) :
    borelPoincarePairing m hY
        (DirectSum.lof ℂ ℕ (fun k : ℕ => (borelCohomology (ModuleCat.of ℂ ℂ) Y k : Type)) q b)
        (DirectSum.lof ℂ ℕ (fun k : ℕ => (borelCohomology (ModuleCat.of ℂ ℂ) Y k : Type)) p a) =
      ((-1 : ℤ) ^ (p * q)) • borelPoincarePairing m hY
        (DirectSum.lof ℂ ℕ (fun k : ℕ => (borelCohomology (ModuleCat.of ℂ ℂ) Y k : Type)) p a)
        (DirectSum.lof ℂ ℕ (fun k : ℕ => (borelCohomology (ModuleCat.of ℂ ℂ) Y k : Type)) q b) := by
  have h := congrArg (borelPushforwardToPoint m hY)
    (borelCohomologyRing_lof_gradedComm Y p q a b)
  simpa only [borelPoincarePairing_apply, map_zsmul] using h

end HodgeAtoms.EquivariantLoop
