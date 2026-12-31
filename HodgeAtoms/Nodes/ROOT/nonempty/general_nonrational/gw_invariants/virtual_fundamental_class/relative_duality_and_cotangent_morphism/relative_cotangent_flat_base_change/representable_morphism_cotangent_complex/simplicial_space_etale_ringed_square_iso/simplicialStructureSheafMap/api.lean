module
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.representable_morphism_cotangent_complex.simplicial_space_etale_ringed_square_iso.simplicialStructureSheafMap
import all HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.representable_morphism_cotangent_complex.simplicial_space_etale_ringed_square_iso.simplicialStructureSheafMap
public section

namespace HodgeAtoms.Stack

open CategoryTheory AlgebraicGeometry TauCeti.AlgebraicGeometry
open Opposite Limits MonoidalCategory CartesianMonoidalCategory

universe w u

/-- For `a : X ⟶ Y`, `simplicialStructureSheafMap a` is the transpose, under the
inverse-image/direct-image adjunction `ringedInverseDirectAdjunction` of the geometric
morphism of the induced ringed-topos morphism `ringedToposMorphism a`, of its structure
map, followed by the inverse of the direct-image comparison
`ringedDirectImageIsoGeneral a (structureSheaf X)`. -/
theorem simplicialStructureSheafMap_def
    {X Y : SemiSimplexCategoryᵒᵖ ⥤ TauCeti.AlgebraicGeometry.Spaces.AlgSpace.{u}} (a : X ⟶ Y) :
    letI := (SimplicialSpaceEtaleSite.pullbackFunctor_isSiteMorphism a).1
    letI := (SimplicialSpaceEtaleSite.pullbackFunctor_isSiteMorphism a).2
    simplicialStructureSheafMap a =
      (Sheaf.RingedToposMorphism.ringedInverseDirectAdjunction
          (SimplicialSpaceEtaleSite.ringedToposMorphism a
            (SimplicialSpaceEtaleSite.pullbackFunctor_isSiteMorphism a)).geometric).homEquiv
          (SimplicialSpaceEtaleSite.structureSheaf Y)
          (SimplicialSpaceEtaleSite.structureSheaf X)
          (SimplicialSpaceEtaleSite.ringedToposMorphism a
            (SimplicialSpaceEtaleSite.pullbackFunctor_isSiteMorphism a)).structureMap ≫
        (SimplicialSpaceEtaleSite.ringedDirectImageIsoGeneral a
          (SimplicialSpaceEtaleSite.structureSheaf X)).1.inv := by
  rfl

end HodgeAtoms.Stack
