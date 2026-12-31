module

public import HodgeAtoms.Nodes.«def».iritani.master_normal_grothendieck_chern_public.ordinaryCohomologyPullback
public import HodgeAtoms.Nodes.«def».iritani.master_normal_grothendieck_chern_public.ordinaryCohomologyPullback.api
public import HodgeAtoms.Nodes.«def».iritani.torus_borel_cohomology.pullback.api

open AlgebraicGeometry CategoryTheory TopCat

public noncomputable section

namespace HodgeAtoms

/-- Pulling along a composite of continuous maps is the composite of the pullbacks
(contravariant functoriality). -/
theorem ordinaryCohomologyPullback_comp {A B C : Type} [TopologicalSpace A]
    [TopologicalSpace B] [TopologicalSpace C]
    (f : C(A, B)) (g : C(B, C)) (x : OrdinaryCohomologyRing C ℂ) :
    ordinaryCohomologyPullback ℂ (g.comp f) x =
      ordinaryCohomologyPullback ℂ f (ordinaryCohomologyPullback ℂ g x) := by
  have h := ordinaryCohomologyPullback_comp_stage (TopCat.ofHom f) (TopCat.ofHom g) x
  rw [← TopCat.ofHom_comp] at h
  rwa [TopCat.hom_ofHom, TopCat.hom_ofHom, TopCat.hom_ofHom] at h

end HodgeAtoms
