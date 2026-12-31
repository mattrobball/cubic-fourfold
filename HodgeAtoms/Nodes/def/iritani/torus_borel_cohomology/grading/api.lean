module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».iritani.torus_borel_cohomology.grading
import all HodgeAtoms.Nodes.«def».iritani.torus_borel_cohomology.grading

public section

namespace HodgeAtoms

/-- The piece of the torus Borel grading in degree `w` is the pure-degree subspace. -/
@[blueprint "torus_borel_grading_piece"]
theorem torusBorelGrading_piece (ι Y : Type) [TopologicalSpace Y] [MulAction (ι → ℂˣ) Y] (w : ℤ) :
    (torusBorelGrading ι Y).piece w = torusBorelDegree ι Y w := by
  rfl

end HodgeAtoms
