module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.change.geometric_borel_descendant_value.borel_stage_restriction
public import HodgeAtoms.Nodes.def.iritani.master_equivariant_numerical_group
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.decomposition_hodge_equivariance.initial_hodge_invariance.mirror_maps_fixed.base_mirror_origin_fixed.borel_eval_helpers
import SymplecticGeometry.AlgebraicTopology.Cohomology.MapComp

public section
open CategoryTheory

namespace HodgeAtoms

/-- Passing to a higher finite Borel approximation preserves restriction to the fibre. -/
theorem borelStageComponent_fibre
    (Y : Type) [TopologicalSpace Y] [MulAction ℂˣ Y] [ContinuousSMul ℂˣ Y]
    {k s : ℕ} (h : k < s) (ξ : borelCohomology (ModuleCat.of ℂ ℂ) Y k) :
    (TopCat.singularCohomologyMap (R := ModuleCat.of ℂ ℂ) (k := ℂ) (M := ModuleCat.of ℂ ℂ)
      (borelFibreInclusion Y s) k).hom (borelStageComponent Y s k ξ) =
    (TopCat.singularCohomologyMap (R := ModuleCat.of ℂ ℂ) (k := ℂ) (M := ModuleCat.of ℂ ℂ)
      (borelFibreInclusion Y k) k).hom ξ := by
  let f := finiteModelInclusion Y k s h.le
  let pull := (TopCat.singularCohomologyMap (R := ModuleCat.of ℂ ℂ) (k := ℂ)
    (M := ModuleCat.of ℂ ℂ) f k).hom
  have hi : pull (borelStageComponent Y s k ξ) = ξ := by
    rw [borelStageComponent_of_lt (not_le.mpr h)]
    exact (LinearEquiv.ofBijective pull
      (finiteBorelCohomologyStability Y k s k h.le (by omega))).apply_symm_apply ξ
  rw [← borelFibreInclusion_comp_finiteModelInclusion Y k s h.le]
  refine (TopCat.singularCohomologyMap_comp_apply (R := ModuleCat.of ℂ ℂ) (k := ℂ)
    (M := ModuleCat.of ℂ ℂ) (borelFibreInclusion Y k) f k (borelStageComponent Y s k ξ)).trans ?_
  exact congrArg (TopCat.singularCohomologyMap (R := ModuleCat.of ℂ ℂ) (k := ℂ)
    (M := ModuleCat.of ℂ ℂ) (borelFibreInclusion Y k) k).hom hi

end HodgeAtoms
