module

public import HodgeAtoms.Nodes.«def».iritani.master_normal_chern_factors
import all HodgeAtoms.Nodes.«def».iritani.master_normal_chern_factors

public section

namespace HodgeAtoms

/-- Unfolding equation for `localizedLambda`. -/
theorem localizedLambda_def (F : Type) [TopologicalSpace F] [MulAction ℂˣ F]
    [ContinuousSMul ℂˣ F] :
    localizedLambda F =
      algebraMap (MvPolynomial Bool ℂ) (LocalizedBorelLoopCohomology F ℂ)
        (MvPolynomial.X true) := by
  rfl

end HodgeAtoms
