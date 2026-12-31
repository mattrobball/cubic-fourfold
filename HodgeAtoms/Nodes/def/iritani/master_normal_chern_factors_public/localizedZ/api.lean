module

public import HodgeAtoms.Nodes.«def».iritani.master_normal_chern_factors_public.localizedZ
import all HodgeAtoms.Nodes.«def».iritani.master_normal_chern_factors_public.localizedZ

public section

namespace HodgeAtoms

/-- Unfolding equation for `localizedZ`. -/
theorem localizedZ_def (F : Type) [TopologicalSpace F] [MulAction ℂˣ F]
    [ContinuousSMul ℂˣ F] :
    localizedZ F =
      algebraMap (MvPolynomial Bool ℂ) (LocalizedBorelLoopCohomology F ℂ)
        (MvPolynomial.X false) := by
  rfl

end HodgeAtoms
