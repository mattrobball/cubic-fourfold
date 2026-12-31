module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.change.geometric_borel_descendant_value.borel_stage_restriction
public import HodgeAtoms.Nodes.«def».iritani.borel_cohomology_ring
public import HodgeAtoms.Nodes.«def».iritani.master_normal_grothendieck_chern_public.ordinaryCohomologyPullback
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.equivariant_restriction_maps.kirwan_map_x_public.borelApproximationMap

public section

open AlgebraicTopology.Singular CategoryTheory MonoidalCategory

namespace HodgeAtoms

/-- Restriction of equivariant classes to a finite approximation is compatible with pullback along
equivariant maps. -/
@[blueprint "HodgeAtoms.borelStageRestriction_pullback"]
theorem borelStageRestriction_pullback {Z Z' : Type}
    [TopologicalSpace Z] [MulAction ℂˣ Z] [ContinuousSMul ℂˣ Z]
    [TopologicalSpace Z'] [MulAction ℂˣ Z'] [ContinuousSMul ℂˣ Z']
    (g : C(Z, Z')) (hg : ∀ (t : ℂˣ) (z : Z), g (t • z) = t • g z) (s : ℕ)
    (y : BorelCohomologyRing Z' ℂ) :
    borelStageRestriction Z s (borelCohomologyRingPullback g hg y) =
      ordinaryCohomologyPullback ℂ (borelApproximationMap g hg s).hom
        (borelStageRestriction Z' s y) := by
  have h := DFunLike.congr_fun (borelStageRestriction_naturality g hg s) y
  simpa only [LinearMap.comp_apply, AlgHom.toLinearMap_apply] using h

end HodgeAtoms
