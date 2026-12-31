module

public import HodgeAtoms.Nodes.«def».iritani.borel_cohomology_ring_carriers_public.borelLoopGrading
import all HodgeAtoms.Nodes.«def».iritani.borel_cohomology_ring_carriers_public.borelLoopGrading

public section
namespace HodgeAtoms

/-- Membership in a natural total-degree piece is coefficientwise vanishing off that degree. -/
theorem mem_borelLoopGrading_iff {R : Type} [CommRing R] (Y : Type)
    [TopologicalSpace Y] [MulAction ℂˣ Y] [ContinuousSMul ℂˣ Y]
    (d : ℕ) (p : Polynomial (BorelCohomologyRing Y R)) :
    p ∈ borelLoopGrading Y d ↔
      ∀ n k : ℕ, k + 2 * n ≠ d → (p.coeff n) k = 0 := Iff.rfl

end HodgeAtoms
