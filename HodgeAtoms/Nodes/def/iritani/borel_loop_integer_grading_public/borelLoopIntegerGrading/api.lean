module

public import HodgeAtoms.Nodes.«def».iritani.borel_loop_integer_grading_public.borelLoopIntegerGrading
import all HodgeAtoms.Nodes.«def».iritani.borel_loop_integer_grading_public.borelLoopIntegerGrading

public section
namespace HodgeAtoms

/-- The integer grading piece is the corresponding integer-degree submodule. -/
theorem borelLoopIntegerGrading_piece {R : Type} [CommRing R] (Y : Type)
    [TopologicalSpace Y] [MulAction ℂˣ Y] [ContinuousSMul ℂˣ Y] (w : ℤ) :
    (borelLoopIntegerGrading (R := R) Y).piece w = borelLoopIntegerDegree Y w := rfl

end HodgeAtoms
