module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».iritani.seidel_space.fibre_cohomology_public.seidelFibrePullback
public import HodgeAtoms.Nodes.«def».iritani.seidel_space.lift
public import HodgeAtoms.Nodes.«def».iritani.seidel_space.lift_public.seidelRestrictInfinity
public import HodgeAtoms.Nodes.«def».iritani.seidel_space.transport_public.seidelTransport
import HodgeAtoms.Nodes.«def».iritani.seidel_space.restriction_pair

@[expose] public noncomputable section

namespace HodgeAtoms

section

variable (k : ℤ) (Y : Type) [TopologicalSpace Y] [MulAction ℂˣ Y] [ContinuousSMul ℂˣ Y]



/-- Every equivariant class `τ` has a unique lift to the Seidel space which restricts to `τ` on the
fibre over `[1,0]` and to `Φ_k(τ)` on the fibre over `[0,1]`. -/
@[blueprint "seidel_bulk_lift_exists_unique"]
theorem seidelBulkLift_existsUnique (τ : BorelCohomologyRing Y ℂ) :
    ∃! τ' : torusBorelCohomology Bool (SeidelSpace k Y),
      seidelRestrictZero k Y τ' = seidelFibrePullback 0 Y τ ∧
        seidelRestrictInfinity k Y τ' = seidelTransport k Y (seidelFibrePullback 0 Y τ) := by
  obtain ⟨c, hc, huniq⟩ := seidelRestrictionPair_existsUnique k Y (seidelFibrePullback 0 Y τ) 0
  refine ⟨c, ⟨hc.1, ?_⟩, fun c' hc' => huniq c' ⟨hc'.1, ?_⟩⟩
  · simpa using hc.2
  · simpa using hc'.2


end

end HodgeAtoms
