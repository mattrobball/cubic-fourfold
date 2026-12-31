module

public meta import HodgeAtoms.Blueprint.Attr
public import Oka.Analytification.GAGA.ProjectiveGAGA
public import Oka.Analytification.GAGA.SheafAnalytification
import Oka.Analytification.GAGA.ProjectiveGAGAHom

public section

open AlgebraicGeometry CategoryTheory

namespace HodgeAtoms

universe u

/-- Serre's GAGA-2 reflects an isomorphism: if the analytifications of two coherent sheaves on a
projective complex scheme are isomorphic, the sheaves are isomorphic. -/
@[blueprint "analytification_modules_reflects_iso"]
theorem analytificationModules_reflectsIso
    (T : ComplexAnalytic.SchemeLFTℂ.{u}) (hT : ComplexAnalytic.IsProjectiveℂ T)
    (F G : SheafOfModules.{u} T.obj.left.toLocallyRingedSpace.ringSheaf)
    [SheafOfModules.IsCoherent F] [SheafOfModules.IsCoherent G] :
    Nonempty ((ComplexAnalytic.analytificationModules T).obj F ≅
      (ComplexAnalytic.analytificationModules T).obj G) →
    Nonempty (F ≅ G) := by
  rintro ⟨e⟩
  obtain ⟨f, hf⟩ := (ComplexAnalytic.gaga₂ T hT F G).surjective e.hom
  obtain ⟨g, hg⟩ := (ComplexAnalytic.gaga₂ T hT G F).surjective e.inv
  refine ⟨⟨f, g, ?_, ?_⟩⟩
  · apply (ComplexAnalytic.gaga₂ T hT F F).injective
    rw [CategoryTheory.Functor.map_comp, hf, hg, CategoryTheory.Functor.map_id]
    exact e.hom_inv_id
  · apply (ComplexAnalytic.gaga₂ T hT G G).injective
    rw [CategoryTheory.Functor.map_comp, hf, hg, CategoryTheory.Functor.map_id]
    exact e.inv_hom_id

end HodgeAtoms
