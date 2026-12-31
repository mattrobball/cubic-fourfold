module

public meta import HodgeAtoms.Blueprint.Attr
public import Mathlib.AlgebraicTopology.SimplexCategory.SemiSimplexCategory
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.representable_morphism_cotangent_complex.simplicial_space_etale_site

@[expose] public noncomputable section

open CategoryTheory Opposite TauCeti.AlgebraicGeometry TauCeti.AlgebraicGeometry.Spaces

namespace HodgeAtoms.Stack

universe u v w


namespace SimplicialSpaceEtaleSite

/-- The domain algebraic space of an object on the total site. -/
def source {C : Type v} [Category.{w} C] {X : Cᵒᵖ ⥤ AlgSpace.{u}}
    {P : MorphismProperty AlgSpace.{u}} : SimplicialSpaceEtaleSite X P ⥤ AlgSpace.{u} :=
  ObjectProperty.ι _ ⋙ Comma.fst _ _

/-- The domain of a chart is the left component of its comma object. -/
theorem source_obj {C : Type v} [Category.{w} C] {X : Cᵒᵖ ⥤ AlgSpace.{u}}
    {P : MorphismProperty AlgSpace.{u}} (U : SimplicialSpaceEtaleSite X P) :
    source.obj U = (ObjectProperty.FullSubcategory.obj U).left := rfl

/-- The source map of a chart morphism is the left component of its underlying
morphism in the full subcategory. -/
theorem source_map {C : Type v} [Category.{w} C] {X : Cᵒᵖ ⥤ AlgSpace.{u}}
    {P : MorphismProperty AlgSpace.{u}} {U V : SimplicialSpaceEtaleSite X P} (f : U ⟶ V) :
    source.map f = ((ObjectProperty.ι _).map f).left := rfl





end SimplicialSpaceEtaleSite

end HodgeAtoms.Stack
