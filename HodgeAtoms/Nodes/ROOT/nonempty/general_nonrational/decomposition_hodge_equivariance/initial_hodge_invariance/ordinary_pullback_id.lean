module

public import HodgeAtoms.Nodes.«def».iritani.master_normal_grothendieck_chern_public.ordinaryCohomologyPullback
public import HodgeAtoms.Nodes.«def».iritani.master_normal_grothendieck_chern_public.ordinaryCohomologyPullback.api
public import HodgeAtoms.Nodes.«def».iritani.torus_borel_cohomology.pullback.api

open AlgebraicGeometry CategoryTheory TopCat

public noncomputable section

namespace HodgeAtoms

/-- Pulling classes back along the identity continuous map is the identity. -/
theorem ordinaryCohomologyPullback_id (A : Type) [TopologicalSpace A]
    (x : OrdinaryCohomologyRing A ℂ) :
    ordinaryCohomologyPullback ℂ (ContinuousMap.id A) x = x := by
  have h := HodgeAtoms.Stack.ordinaryCohomologyPullback_apply ℂ (𝟙 (TopCat.of A)) x
  rw [TopCat.hom_id] at h
  ext r
  rw [h, TopCat.singularCohomologyMap_id]
  rfl

end HodgeAtoms
