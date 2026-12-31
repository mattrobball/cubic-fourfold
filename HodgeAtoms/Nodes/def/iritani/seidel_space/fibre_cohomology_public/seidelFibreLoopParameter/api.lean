module

public import HodgeAtoms.Nodes.«def».iritani.seidel_space.fibre_cohomology_public.seidelFibreLoopParameter
import all HodgeAtoms.Nodes.«def».iritani.seidel_space.fibre_cohomology_public.seidelFibreLoopParameter

public section

namespace HodgeAtoms

/-- Evaluate the polynomial map defining a Seidel fibre restriction. -/
theorem seidelFibreFromLoop_apply (k : ℤ) (Y : Type) [TopologicalSpace Y]
    [MulAction ℂˣ Y] [ContinuousSMul ℂˣ Y] (p : BorelLoopCohomologyRing Y ℂ) :
    seidelFibreFromLoop k Y p =
      Polynomial.eval₂ (seidelFibrePullback k Y).toRingHom (seidelFibreLoopParameter k Y) p := by
  rfl

/-- The loop parameter is the equivariant class of the second coordinate character. -/
theorem seidelFibreLoopParameter_def (k : ℤ) (Y : Type) [TopologicalSpace Y]
    [MulAction ℂˣ Y] [ContinuousSMul ℂˣ Y] :
    seidelFibreLoopParameter k Y =
      letI := seidelFibreAction k Y
      letI := seidelFibreAction_continuousSMul k Y
      torusBorelCharacterClass Bool Y (Pi.evalMonoidHom (fun _ : Bool => ℂˣ) false)
        (continuous_apply false) := by
  rfl

end HodgeAtoms
