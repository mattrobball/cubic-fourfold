module

public meta import HodgeAtoms.Blueprint.Attr
public import Mathlib.AlgebraicTopology.SimplexCategory.SemiSimplexCategory
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.representable_morphism_cotangent_complex.simplicial_space_etale_site_public.source
public import HodgeAtoms.Nodes.«def».stack_layer.global_functions_map
import HodgeAtoms.Nodes.«def».stack_layer.global_functions_map.api

@[expose] public noncomputable section

open CategoryTheory Opposite TauCeti.AlgebraicGeometry TauCeti.AlgebraicGeometry.Spaces

namespace HodgeAtoms.Stack

universe u v w


namespace SimplicialSpaceEtaleSite




/-- Global functions on the underlying algebraic space of each chart. -/
@[blueprint "simplicial_space_etale_structure_presheaf"]
def structurePresheaf {C : Type v} [Category.{w} C] (X : Cᵒᵖ ⥤ AlgSpace.{u})
    (P : MorphismProperty AlgSpace.{u} := @IsEtaleSpaceHom) :
    (SimplicialSpaceEtaleSite X P)ᵒᵖ ⥤ CommRingCat.{u + 1} where
  obj U := CommRingCat.of (globalFunctions ((source (P := P)).obj U.unop).obj)
  map f := CommRingCat.ofHom (globalFunctionsMap ((source (P := P)).map f.unop).hom)
  map_id _ := by
    apply CommRingCat.hom_ext
    exact globalFunctionsMap_id _
  map_comp _ _ := by
    apply CommRingCat.hom_ext
    exact (globalFunctionsMap_comp _ _).symm


end SimplicialSpaceEtaleSite

end HodgeAtoms.Stack
