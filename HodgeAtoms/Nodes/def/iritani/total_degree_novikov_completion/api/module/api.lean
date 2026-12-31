module

public import HodgeAtoms.Nodes.«def».iritani.total_degree_novikov_completion.api.«module»
import all HodgeAtoms.Nodes.«def».iritani.total_degree_novikov_completion.api.«module»
import HodgeAtoms.Nodes.«def».iritani.total_degree_novikov_completion.api

public noncomputable section

namespace HodgeAtoms

/-- Summing the homogeneous components commutes with scalar multiplication. -/
theorem totalDegreeNovikovToSeries_smul {K R M : Type*} [CommRing K] [Ring R]
    [Algebra K R] [AddCommMonoid M] (energy : M →+ ℝ) (grading : ℤ → Submodule K R)
    [SetLike.GradedMonoid grading] (curveDegree : M →+ ℤ) (α : K)
    (x : totalDegreeNovikovCompletion energy grading curveDegree) :
    totalDegreeNovikovToSeries energy grading curveDegree (α • x) =
      α • totalDegreeNovikovToSeries energy grading curveDegree x := by
  induction x using DirectSum.induction_on with
  | zero =>
    have h0 : (α • (0 : totalDegreeNovikovCompletion energy grading curveDegree)) = 0 := smul_zero α
    have h1 := map_zero (totalDegreeNovikovToSeries energy grading curveDegree)
    exact (congrArg _ h0).trans (h1.trans ((congrArg (α • ·) h1).trans (smul_zero α)).symm)
  | add a b ha hb =>
    have h0 := congrArg (totalDegreeNovikovToSeries energy grading curveDegree)
      (smul_add α (a : totalDegreeNovikovCompletion energy grading curveDegree) b)
    refine h0.trans ((map_add _ _ _).trans ((congrArg₂ (· + ·) ha hb).trans ?_))
    exact (smul_add α _ _).symm.trans (congrArg (α • ·) (map_add _ _ _).symm)
  | of d a =>
    have h0 := DirectSum.of_smul K
      (M := fun i => ↥(totalDegreeNovikovPiece energy grading curveDegree i)) d α a
    refine (congrArg (totalDegreeNovikovToSeries energy grading curveDegree) h0.symm).trans ?_
    exact (totalDegreeNovikovCompletion.toSeries_of d (α • a)).trans
      (congrArg (α • ·) (totalDegreeNovikovCompletion.toSeries_of d a).symm)

end HodgeAtoms
