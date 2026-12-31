module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».iritani.seidel_space.lift_public.seidelBulkLift
import all HodgeAtoms.Nodes.«def».iritani.seidel_space.lift_public.seidelBulkLift

public noncomputable section

namespace HodgeAtoms

section

variable (k : ℤ) (Y : Type) [TopologicalSpace Y] [MulAction ℂˣ Y] [ContinuousSMul ℂˣ Y]

/-- The bulk lift restricts to the untwisted fibre pullback at `[1,0]`. -/
theorem seidelBulkLift_restrictZero (τ : BorelCohomologyRing Y ℂ) :
    seidelRestrictZero k Y (seidelBulkLift k Y τ) = seidelFibrePullback 0 Y τ := by
  have h : seidelBulkLift k Y τ = (seidelBulkLift_existsUnique k Y τ).choose := rfl
  rw [h]
  exact ((seidelBulkLift_existsUnique k Y τ).choose_spec.1).1

/-- The bulk lift restricts to the transported untwisted fibre pullback at `[0,1]`. -/
theorem seidelBulkLift_restrictInfinity (τ : BorelCohomologyRing Y ℂ) :
    seidelRestrictInfinity k Y (seidelBulkLift k Y τ) =
      seidelTransport k Y (seidelFibrePullback 0 Y τ) := by
  have h : seidelBulkLift k Y τ = (seidelBulkLift_existsUnique k Y τ).choose := rfl
  rw [h]
  exact ((seidelBulkLift_existsUnique k Y τ).choose_spec.1).2

end

end HodgeAtoms
