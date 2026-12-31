module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.def.iritani.borel_stage_gysin
public import HodgeAtoms.Nodes.change.geometric_borel_descendant_value.borel_stage_restriction
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.equivariant_restriction_maps.kirwan_map_x_public.borelCohomology
public import HodgeAtoms.Nodes.def.iritani.borel_cohomology_stability
import HodgeAtoms.Blueprint.Attr
import HodgeAtoms.Nodes.def.iritani.borel_stage_gysin.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.decomposition_hodge_equivariance.initial_hodge_invariance.mirror_maps_fixed.base_mirror_origin_fixed.borel_eval_helpers
import SymplecticGeometry.AlgebraicTopology.Cohomology.MapComp

public section

open CategoryTheory MonoidalCategory

namespace HodgeAtoms

/-- Restriction to the fibre commutes with comparison between finite Borel stages: for every
stage `s` and degree `d`, the stage-`s` value of a Borel class, restricted to the fibre, is
its degree-`d` Borel class restricted at stage `d`. -/
theorem borelStageRes_stageComponent (Z : Type) [TopologicalSpace Z] [MulAction ℂˣ Z]
    [ContinuousSMul ℂˣ Z] (s d : ℕ)
    (u : (borelCohomology (ModuleCat.of ℂ ℂ) Z d : Type)) :
    borelStageRes Z s d (borelStageComponent Z s d u) =
      borelStageRes Z d d u := by
  classical
  by_cases h : s ≤ d
  · have hR : borelStageRes Z d d u =
        (TopCat.singularCohomologyMap (R := ModuleCat.of ℂ ℂ) (k := ℂ)
          (M := ModuleCat.of ℂ ℂ) (borelFibreInclusion Z d) d).hom
          (show (borelApproximation Z d).singularCohomology
            (ModuleCat.of ℂ ℂ) ℂ (ModuleCat.of ℂ ℂ) d from u) :=
      borelStageRes_apply Z d d _
    rw [borelStageComponent_of_le h, borelStageRes_apply, hR]
    have h1 := TopCat.singularCohomologyMap_comp_apply (R := ModuleCat.of ℂ ℂ) (k := ℂ)
      (M := ModuleCat.of ℂ ℂ) (borelFibreInclusion Z s)
      (finiteModelInclusion Z s d h) d u
    rw [borelFibreInclusion_comp_finiteModelInclusion Z s d h] at h1
    exact h1.symm
  · let hds : d ≤ s := Nat.le_of_lt (Nat.lt_of_not_ge h)
    have hR : borelStageRes Z d d u =
        (TopCat.singularCohomologyMap (R := ModuleCat.of ℂ ℂ) (k := ℂ)
          (M := ModuleCat.of ℂ ℂ) (borelFibreInclusion Z d) d).hom
          (show (borelApproximation Z d).singularCohomology
            (ModuleCat.of ℂ ℂ) ℂ (ModuleCat.of ℂ ℂ) d from u) :=
      borelStageRes_apply Z d d _
    rw [borelStageComponent_of_lt h, borelStageRes_apply, hR]
    let e := LinearEquiv.ofBijective
      (TopCat.singularCohomologyMap (R := ModuleCat.of ℂ ℂ) (k := ℂ) (M := ModuleCat.of ℂ ℂ)
        (finiteModelInclusion Z d s hds) d).hom
      (finiteBorelCohomologyStability Z d s d hds (by omega))
    change (TopCat.singularCohomologyMap (R := ModuleCat.of ℂ ℂ) (k := ℂ)
        (M := ModuleCat.of ℂ ℂ) (borelFibreInclusion Z s) d).hom (e.symm u) =
      (TopCat.singularCohomologyMap (R := ModuleCat.of ℂ ℂ) (k := ℂ)
        (M := ModuleCat.of ℂ ℂ) (borelFibreInclusion Z d) d).hom u
    have hev : (TopCat.singularCohomologyMap (R := ModuleCat.of ℂ ℂ) (k := ℂ)
        (M := ModuleCat.of ℂ ℂ) (finiteModelInclusion Z d s hds) d).hom (e.symm u) = u := by
      change e (e.symm u) = u
      exact e.apply_symm_apply u
    have h1 := TopCat.singularCohomologyMap_comp_apply (R := ModuleCat.of ℂ ℂ) (k := ℂ)
      (M := ModuleCat.of ℂ ℂ) (borelFibreInclusion Z d)
      (finiteModelInclusion Z d s hds) d (e.symm u)
    rw [borelFibreInclusion_comp_finiteModelInclusion Z d s hds] at h1
    rw [hev] at h1
    exact h1

end HodgeAtoms
