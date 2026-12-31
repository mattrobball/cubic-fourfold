module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».iritani.borel_cohomology_ring_carriers_public.borelLambda
import all HodgeAtoms.Nodes.«def».iritani.borel_cohomology_ring_carriers_public.borelLambda

public section

namespace HodgeAtoms

/-- The equivariant parameter is the inclusion of its degree-two component. -/
theorem borelLambda_degree_two (Y : Type) [TopologicalSpace Y] [MulAction ℂˣ Y]
    [ContinuousSMul ℂˣ Y] (R : Type) [CommRing R] :
    ∃ c : (borelCohomology (ModuleCat.of R R) Y 2 : Type),
      borelLambda Y R = DirectSum.of
        (fun k : ℕ => (borelCohomology (ModuleCat.of R R) Y k : Type)) 2 c := by
  refine ⟨(borelLambda Y R) 2, ?_⟩
  rfl

/-- The inclusion of the degree-two component of the equivariant parameter is the parameter. -/
theorem of_borelLambda_two (Y : Type) [TopologicalSpace Y] [MulAction ℂˣ Y]
    [ContinuousSMul ℂˣ Y] (R : Type) [CommRing R] :
    DirectSum.of (fun k : ℕ => (borelCohomology (ModuleCat.of R R) Y k : Type)) 2
      (borelLambda Y R 2) = borelLambda Y R := by
  obtain ⟨c, hc⟩ := borelLambda_degree_two Y R
  rw [hc, DirectSum.of_eq_same]

end HodgeAtoms
