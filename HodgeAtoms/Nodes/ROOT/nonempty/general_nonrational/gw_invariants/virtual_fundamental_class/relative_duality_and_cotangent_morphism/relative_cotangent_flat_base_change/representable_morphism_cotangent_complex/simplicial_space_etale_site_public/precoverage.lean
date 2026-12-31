module

public meta import HodgeAtoms.Blueprint.Attr
public import Mathlib.AlgebraicTopology.SimplexCategory.SemiSimplexCategory
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.representable_morphism_cotangent_complex.simplicial_space_etale_site_public.source
public import HodgeAtoms.Nodes.«def».stack_layer.points.map

public noncomputable section

open CategoryTheory Opposite TauCeti.AlgebraicGeometry TauCeti.AlgebraicGeometry.Spaces

namespace HodgeAtoms.Stack

universe u v w


namespace SimplicialSpaceEtaleSite


/-- A presieve covers when each arrow has an isomorphism as its indexing map and an étale map
of algebraic spaces, and every point of the target is the image of a point along some arrow in
the presieve. -/
def precoverage {C : Type v} [Category.{w} C] (X : Cᵒᵖ ⥤ AlgSpace.{u})
    (P : MorphismProperty AlgSpace.{u} := @IsEtaleSpaceHom) :
    Precoverage (SimplicialSpaceEtaleSite X P) where
  coverings U := {R |
    (∀ ⦃W : SimplicialSpaceEtaleSite X P⦄ (f : W ⟶ U), R f →
        IsIso f.hom.right ∧ IsEtaleSpaceHom ((source (P := P)).map f)) ∧
    ∀ x : Points ((source (P := P)).obj U).obj, ∃ (W : SimplicialSpaceEtaleSite X P) (f : W ⟶ U), R f ∧
      ∃ y : Points ((source (P := P)).obj W).obj, Points.map ((source (P := P)).map f).hom y = x}




end SimplicialSpaceEtaleSite

end HodgeAtoms.Stack
