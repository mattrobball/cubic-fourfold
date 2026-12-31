module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».iritani.torus_borel_cohomology.parameters_public.unitTorusBorelComparison_existsUnique
public import HodgeAtoms.Nodes.change.geometric_borel_descendant_value.borel_stage_restriction
import HodgeAtoms.Nodes.change.geometric_borel_fundamental_solution_realization.exists_value.compatible_stages.insertion_restriction
import HodgeAtoms.Nodes.«def».iritani.torus_borel_cohomology.api
import HodgeAtoms.Nodes.«def».iritani.torus_borel_cohomology.pullback.api
import HodgeAtoms.Nodes.«def».iritani.torus_borel_cohomology.parameters_public.unitTorusBorelMap.cohomology_api

public noncomputable section

open CategoryTheory

namespace HodgeAtoms

/-- The unit torus comparison computes the whole finite restriction, including
the components outside the stable range of the chosen stage. -/
theorem unitTorusBorelComparison_stage (Z : Type) [TopologicalSpace Z] [MulAction ℂˣ Z]
    [ContinuousSMul ℂˣ Z] (s : ℕ) (x : BorelCohomologyRing Z ℂ) :
    letI := unitTorusAction Z
    (((unitTorusBorelComparison_existsUnique Z).choose x).val s) =
      ordinaryCohomologyPullback ℂ (unitTorusBorelMap Z s).hom (borelStageRestriction Z s x) := by
  let := unitTorusAction Z
  induction x using DirectSum.induction_on with
  | zero => rw [map_zero, map_zero, map_zero]; rfl
  | add a b ha hb =>
    rw [map_add, map_add, map_add, ← ha, ← hb]
    rfl
  | of k y =>
    let m := s + k + 1
    have h : s ≤ m := by unfold m; omega
    have hk : k ≤ m := by unfold m; omega
    have hm : ¬ m ≤ k := by unfold m; omega
    have he : borelStageComponent Z m k y =
        (borelStabilityEquiv (ModuleCat.of ℂ ℂ) Z k m hk).symm y := by
      rw [borelStageComponent_of_lt hm]
      apply (borelStabilityEquiv (ModuleCat.of ℂ ℂ) Z k m hk).injective
      rw [LinearEquiv.apply_symm_apply, borelStabilityEquiv_apply]
      exact LinearEquiv.apply_symm_apply (LinearEquiv.ofBijective _
        (finiteBorelCohomologyStability Z k m k hk (by omega))) y
    have eq : borelStageRestriction Z m (DirectSum.of (borelRingFamily Z) k y) =
        DirectSum.of (borelStageFamily Z m) k ((borelStabilityEquiv (ModuleCat.of ℂ ℂ) Z k m hk).symm y) := by
      rw [← DirectSum.lof_eq_of ℂ ℕ (borelRingFamily Z), borelStageRestriction_of, he,
        DirectSum.lof_eq_of]
    rw [← torusBorelCohomology_pullback_inclusion _ h,
      (unitTorusBorelComparison_existsUnique Z).choose_spec.1 k y m hk,
      ← ordinaryCohomologyPullback_comp_stage, unitTorusBorel_square,
      ordinaryCohomologyPullback_comp_stage, ← eq, borelStageRestriction_compatible]

end HodgeAtoms
