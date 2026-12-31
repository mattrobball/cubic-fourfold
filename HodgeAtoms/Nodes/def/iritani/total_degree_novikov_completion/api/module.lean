module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».iritani.total_degree_novikov_completion
import all HodgeAtoms.Nodes.«def».iritani.total_degree_novikov_completion

public noncomputable section

namespace HodgeAtoms

/-- Scalars act componentwise on the total-degree Novikov completion. -/
@[no_expose, blueprint "HodgeAtoms.totalDegreeNovikovCompletionModule"]
instance totalDegreeNovikovCompletionModule {K R M : Type*} [CommRing K] [Ring R]
    [Algebra K R] [AddCommMonoid M] (energy : M →+ ℝ) (grading : ℤ → Submodule K R)
    [SetLike.GradedMonoid grading] (curveDegree : M →+ ℤ) :
    Module K (totalDegreeNovikovCompletion energy grading curveDegree) :=
  DirectSum.instModule (M := fun d => ↥(totalDegreeNovikovPiece energy grading curveDegree d))

end HodgeAtoms
