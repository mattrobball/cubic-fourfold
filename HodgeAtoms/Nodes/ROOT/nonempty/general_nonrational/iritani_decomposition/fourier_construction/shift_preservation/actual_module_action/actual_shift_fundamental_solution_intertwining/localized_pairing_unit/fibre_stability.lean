module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».iritani.borel_cohomology_ring_carriers
public import HodgeAtoms.Nodes.«def».iritani.borel_stage_gysin
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.equivariant_restriction_maps.kirwan_map_x_tilde.finite_model_projection
import HodgeAtoms.Nodes.«def».iritani.borel_cohomology_ring_carriers.api
import HodgeAtoms.Nodes.«def».iritani.borel_stage_gysin.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.decomposition_hodge_equivariance.initial_hodge_invariance.mirror_maps_fixed.base_mirror_origin_fixed.borel_eval_helpers

public noncomputable section

open CategoryTheory MonoidalCategory

namespace HodgeAtoms

/-- The Borel stability equivalence identifies the ordinary complex cohomology pullback
along the finite-model projection of a trivial torus action with an ordinary class:
pulling it back along the fibre inclusion into the `s`-th finite model recovers the
class. -/
theorem borelStabilityEquiv_ordinary_fibre
    (F : Type) [TopologicalSpace F] [MulAction ℂˣ F] [ContinuousSMul ℂˣ F]
    (htriv : ∀ (t : ℂˣ) (x : F), t • x = x) (k s : ℕ) (h : k ≤ s)
    (a : (TopCat.of F).singularCohomology (ModuleCat.of ℂ ℂ) ℂ (ModuleCat.of ℂ ℂ) k) :
    borelStageRes F s k
      ((borelStabilityEquiv (ModuleCat.of ℂ ℂ) F k s h).symm
        ((TopCat.singularCohomologyMap (R := ModuleCat.of ℂ ℂ) (k := ℂ)
          (M := ModuleCat.of ℂ ℂ) (finiteModelProjection F htriv k) k).hom a)) = a := by
  rw [borelStageRes_apply]
  rw [← borelFibreInclusion_comp_finiteModelInclusion F k s h]
  rw [TopCat.singularCohomologyMap_comp_apply]
  have hXa : (TopCat.singularCohomologyMap (R := ModuleCat.of ℂ ℂ) (k := ℂ)
        (M := ModuleCat.of ℂ ℂ) (finiteModelInclusion F k s h) k).hom
        ((borelStabilityEquiv (ModuleCat.of ℂ ℂ) F k s h).symm
          ((TopCat.singularCohomologyMap (R := ModuleCat.of ℂ ℂ) (k := ℂ)
            (M := ModuleCat.of ℂ ℂ) (finiteModelProjection F htriv k) k).hom a)) =
      (TopCat.singularCohomologyMap (R := ModuleCat.of ℂ ℂ) (k := ℂ)
        (M := ModuleCat.of ℂ ℂ) (finiteModelProjection F htriv k) k).hom a :=
    (borelStabilityEquiv_apply ℂ (ModuleCat.of ℂ ℂ) F k s h _).symm.trans
      (LinearEquiv.apply_symm_apply _ _)
  exact (congrArg
    (TopCat.singularCohomologyMap (R := ModuleCat.of ℂ ℂ) (k := ℂ)
      (M := ModuleCat.of ℂ ℂ) (borelFibreInclusion F k) k).hom
    hXa).trans (singularCohomologyMap_borelFibreInclusion_finiteModelProjection F htriv k k a)

end HodgeAtoms

