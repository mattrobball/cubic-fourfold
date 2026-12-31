module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».iritani.borel_loop_integer_grading_public.borelIntegerGrading
import all HodgeAtoms.Nodes.«def».iritani.borel_loop_integer_grading_public.borelIntegerGrading

public section

namespace HodgeAtoms

/-- The degree-`w` piece of the named internal grading is the Borel degree submodule. -/
@[blueprint "borel_integer_grading_piece"]
theorem borelIntegerGrading_piece {R : Type} [CommRing R] (Y : Type)
    [TopologicalSpace Y] [MulAction ℂˣ Y] [ContinuousSMul ℂˣ Y] (w : ℤ) :
    (borelIntegerGrading (R := R) Y).piece w = borelIntegerDegree (R := R) Y w := by
  rfl

end HodgeAtoms
