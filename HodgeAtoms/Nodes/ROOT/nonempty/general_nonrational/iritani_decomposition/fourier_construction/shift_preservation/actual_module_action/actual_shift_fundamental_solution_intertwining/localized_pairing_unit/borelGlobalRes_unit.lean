module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.def.iritani.borel_gysin_global.api
import HodgeAtoms.Nodes.def.iritani.borel_stage_gysin.api
import HodgeAtoms.Nodes.def.iritani.borel_cohomology_ring_carriers.api
import TauCeti.AlgebraicTopology.Cohomology.DegreeZero

import HodgeAtoms.Nodes.def.iritani.master_borel_support_restrictions.ordinary_cohomology_pullback_of

public section

namespace HodgeAtoms

/-- Restricting a Borel class to the fibre preserves the cohomological unit. -/
@[blueprint "HodgeAtoms.borelGlobalRes_unit"]
theorem borelGlobalRes_unit (Z : Type) [TopologicalSpace Z] [MulAction ℂˣ Z]
    [ContinuousSMul ℂˣ Z] : borelGlobalRes Z 1 = 1 := by
  rw [masterBorelSupportGysin_one_ordinaryCohomologyRing, DirectSum.one_def]
  refine (borelGlobalRes_of Z 0 _).trans ?_
  refine congrArg (DirectSum.of (fun n : ℕ => ((TopCat.of Z).singularCohomology
    (ModuleCat.of ℂ ℂ) ℂ (ModuleCat.of ℂ ℂ) n : Type)) 0) ?_
  exact (borelStageRes_apply Z 0 0 _).trans
    (TauCeti.singularCohomologyMap_singularCohomologyZeroOne (k := ℂ) (borelFibreInclusion Z 0))

end HodgeAtoms
