module

public meta import HodgeAtoms.Blueprint.Attr
public import TauCeti.Algebra.Module.GradedModule.Internal
public import HodgeAtoms.Nodes.«def».iritani.borel_loop_integer_grading_public.borelLoopIntegerDegree_isInternal

@[expose] public noncomputable section

namespace HodgeAtoms






/-- The internal grading of `H_T^*(Y; R)[z]` by total degree, with `z` of degree two. -/
@[blueprint "borel_loop_integer_grading"]
def borelLoopIntegerGrading {R : Type} [CommRing R] (Y : Type) [TopologicalSpace Y]
    [MulAction ℂˣ Y] [ContinuousSMul ℂˣ Y] :
    TauCeti.InternalGrading R (BorelLoopCohomologyRing Y R) ℤ :=
  ⟨borelLoopIntegerDegree Y, borelLoopIntegerDegree_isInternal Y⟩

end HodgeAtoms
