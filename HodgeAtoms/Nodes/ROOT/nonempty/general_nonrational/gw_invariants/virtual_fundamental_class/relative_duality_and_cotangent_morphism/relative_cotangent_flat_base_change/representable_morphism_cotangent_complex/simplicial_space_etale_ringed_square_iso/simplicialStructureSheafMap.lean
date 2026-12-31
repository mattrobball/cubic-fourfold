module
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.representable_morphism_cotangent_complex.simplicial_space_etale_ringed_morphism
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.representable_morphism_cotangent_complex.simplicial_space_etale_pullback_site

public noncomputable section

namespace HodgeAtoms.Stack

open CategoryTheory AlgebraicGeometry TauCeti.AlgebraicGeometry
open Opposite Limits MonoidalCategory CartesianMonoidalCategory
open scoped Bicategory Pseudofunctor.StrongTrans

universe w u

section RingedSquareHelper

attribute [local instance high] SemiCartesianMonoidalCategory.toMonoidalCategory

local notation "Ringed" a:arg =>
  SimplicialSpaceEtaleSite.ringedToposMorphism a
    (SimplicialSpaceEtaleSite.pullbackFunctor_isSiteMorphism a)

/-- The structure-sheaf map of `SimplicialSpaceEtaleSite.ringedToposMorphism a`, transposed
under `Sheaf.RingedToposMorphism.ringedInverseDirectAdjunction` and transported along the
inverse of `ringedDirectImageIsoGeneral`. -/
def simplicialStructureSheafMap
    {X Y : SemiSimplexCategoryᵒᵖ ⥤ TauCeti.AlgebraicGeometry.Spaces.AlgSpace.{u}} (a : X ⟶ Y) :
    letI := (SimplicialSpaceEtaleSite.pullbackFunctor_isSiteMorphism a).1
    SimplicialSpaceEtaleSite.structureSheaf Y ⟶
      ((SimplicialSpaceEtaleSite.pullbackFunctor a).sheafPushforwardContinuous
        CommRingCat.{u + 1} (SimplicialSpaceEtaleSite.topology Y)
        (SimplicialSpaceEtaleSite.topology X)).obj (SimplicialSpaceEtaleSite.structureSheaf X) := by
  letI := (SimplicialSpaceEtaleSite.pullbackFunctor_isSiteMorphism a).1
  letI := (SimplicialSpaceEtaleSite.pullbackFunctor_isSiteMorphism a).2
  exact (Sheaf.RingedToposMorphism.ringedInverseDirectAdjunction (Ringed a).geometric).homEquiv
      _ _ (Ringed a).structureMap ≫
    (SimplicialSpaceEtaleSite.ringedDirectImageIsoGeneral a
      (SimplicialSpaceEtaleSite.structureSheaf X)).1.inv

end RingedSquareHelper

end HodgeAtoms.Stack
