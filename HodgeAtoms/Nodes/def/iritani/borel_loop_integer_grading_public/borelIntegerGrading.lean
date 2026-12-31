module

public meta import HodgeAtoms.Blueprint.Attr
public import TauCeti.Algebra.Module.GradedModule.Internal
public import HodgeAtoms.Nodes.«def».iritani.borel_loop_integer_grading_public.borelIntegerDegree_isInternal

public noncomputable section

namespace HodgeAtoms



/-- The internal grading of `H_T^*(Y)` by cohomological degree. This is the general library
notion `TauCeti.InternalGrading`, taken over a commutative coefficient ring `R` (complex
coefficients in the parent construction) and indexed by `ℤ`; the acting torus is `ℂˣ`, as in
Iritani's setting and in the Borel cohomology ring. -/
@[blueprint "borel_integer_grading"]
def borelIntegerGrading {R : Type} [CommRing R] (Y : Type) [TopologicalSpace Y] [MulAction ℂˣ Y]
    [ContinuousSMul ℂˣ Y] :
    TauCeti.InternalGrading R (BorelCohomologyRing Y R) ℤ :=
  ⟨borelIntegerDegree Y, borelIntegerDegree_isInternal Y⟩




end HodgeAtoms
