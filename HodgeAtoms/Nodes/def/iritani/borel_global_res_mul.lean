module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.def.iritani.borel_gysin_global
import HodgeAtoms.Nodes.def.iritani.borel_gysin_global.api
import HodgeAtoms.Nodes.def.iritani.borel_stage_gysin.api
import HodgeAtoms.Nodes.def.iritani.borel_stage_res_stage_component
import HodgeAtoms.Nodes.def.iritani.master_normal_grothendieck_chern_public.ordinaryCohomologyPullback.api

public section

namespace HodgeAtoms

/-- Restriction to the fibre respects cup products, since it factors through
the ring pullback along the fibre inclusion of stage zero. -/
theorem borelGlobalRes_mul (Z : Type) [TopologicalSpace Z] [MulAction ℂˣ Z]
    [ContinuousSMul ℂˣ Z] (x y : BorelCohomologyRing Z ℂ) :
    borelGlobalRes Z (x * y) = borelGlobalRes Z x * borelGlobalRes Z y := by
  let f := borelFibreInclusion Z 0
  have factor (a : BorelCohomologyRing Z ℂ) : borelGlobalRes Z a =
      ordinaryCohomologyPullback ℂ f.hom (borelStageRestriction Z 0 a) := by
    induction a using DirectSum.induction_on with
    | zero => rw [map_zero, map_zero, map_zero]
    | add a b ha hb => rw [map_add, ha, hb, map_add, map_add]
    | of k u =>
      rw [borelGlobalRes_of Z k u, ← borelStageRes_stageComponent Z 0 k u,
        ← DirectSum.lof_eq_of ℂ ℕ (borelRingFamily Z) k u,
        borelStageRestriction_of, DirectSum.lof_eq_of, borelStageRes_apply]
      symm
      refine (LinearMap.congr_fun (ordinaryCohomologyPullback_toLinearMap ℂ f)
        (DirectSum.of (borelStageFamily Z 0) k (borelStageComponent Z 0 k u))).trans ?_
      exact DirectSum.lmap_of (fun n => (TopCat.singularCohomologyMap
        (R := ModuleCat.of ℂ ℂ) (k := ℂ) (M := ModuleCat.of ℂ ℂ) f n).hom)
        k (borelStageComponent Z 0 k u)
  rw [factor (x * y), factor x, factor y, borelStageRestriction_mul, map_mul]

end HodgeAtoms
