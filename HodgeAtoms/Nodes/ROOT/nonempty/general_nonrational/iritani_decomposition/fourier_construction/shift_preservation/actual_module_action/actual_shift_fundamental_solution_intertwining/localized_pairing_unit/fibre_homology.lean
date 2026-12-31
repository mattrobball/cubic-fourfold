module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.def.iritani.borel_stage_gysin
public import HodgeAtoms.Nodes.change.«f9c2b36de02e2b3dd7b0ea71».master_borel_pushforward_lambda.cap_base_change
import HodgeAtoms.Nodes.def.iritani.borel_stage_res_zero_surjective
import HodgeAtoms.Nodes.def.iritani.borel_stage_gysin.api
import HodgeAtoms.Nodes.def.iritani.borel_cohomology_ring_carriers.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.decomposition_hodge_equivariance.initial_hodge_invariance.mirror_maps_fixed.base_mirror_origin_fixed.borel_eval_helpers

public section

open CategoryTheory AlgebraicTopology.Singular
namespace HodgeAtoms

/-- The fibre inclusion at any finite stage is injective on complex homology
in degree zero, by stability and the degree-zero restriction at stage zero. -/
@[blueprint "HodgeAtoms.borelFibreInclusion_homology_zero_injective"]
theorem borelFibreInclusion_homology_zero_injective (F : Type)
    [TopologicalSpace F] [MulAction ℂˣ F] [ContinuousSMul ℂˣ F] (s : ℕ) :
    Function.Injective (homologyMap ℂ 0 (borelFibreInclusion F s)) := by
  apply homologyMap_injective_of_cohomology_surjective
  intro a
  obtain ⟨v, hv⟩ := borelStageRes_zero_surjective F a
  let e := borelStabilityEquiv (ModuleCat.of ℂ ℂ) F 0 s (Nat.zero_le s)
  refine ⟨e.symm v, ?_⟩
  rw [← borelFibreInclusion_comp_finiteModelInclusion F 0 s (Nat.zero_le s),
    TopCat.singularCohomologyMap_comp_apply, ← borelStabilityEquiv_apply]
  rw [borelStageRes_apply] at hv
  exact (congrArg (TopCat.singularCohomologyMap (R := ModuleCat.of ℂ ℂ) (k := ℂ)
    (M := ModuleCat.of ℂ ℂ) (borelFibreInclusion F 0) 0).hom (e.apply_symm_apply v)).trans hv

end HodgeAtoms
