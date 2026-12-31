module

public meta import HodgeAtoms.Blueprint.Attr
public import Mathlib.AlgebraicTopology.SimplexCategory.SemiSimplexCategory
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.representable_morphism_cotangent_complex.comm_ring_universe_lift
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.representable_morphism_cotangent_complex.simplicial_space_etale_site_public.structurePresheaf
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.representable_morphism_cotangent_complex.simplicial_space_etale_site_public.topology

@[expose] public noncomputable section

open CategoryTheory Opposite TauCeti.AlgebraicGeometry TauCeti.AlgebraicGeometry.Spaces

namespace HodgeAtoms.Stack

universe u v w


namespace SimplicialSpaceEtaleSite





/-- The associated sheaf of global functions, with coefficients lifted to the size of
the total site. -/
@[blueprint "simplicial_space_etale_structure_sheaf"]
def structureSheaf {C : Type v} [Category.{w} C] (X : Cᵒᵖ ⥤ AlgSpace.{u})
    (P : MorphismProperty AlgSpace.{u} := @IsEtaleSpaceHom) :
    Sheaf (topology X P) CommRingCat.{max (u + 1) (max v w)} :=
  (presheafToSheaf (topology X P) _).obj
    (structurePresheaf X P ⋙ commRingUniverseLift.{max v w, u + 1})

end SimplicialSpaceEtaleSite

end HodgeAtoms.Stack
