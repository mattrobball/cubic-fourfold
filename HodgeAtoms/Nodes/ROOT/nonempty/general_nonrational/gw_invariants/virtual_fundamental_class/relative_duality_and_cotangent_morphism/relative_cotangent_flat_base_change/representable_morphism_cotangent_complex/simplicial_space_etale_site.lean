module

public meta import HodgeAtoms.Blueprint.Attr
public import Mathlib.AlgebraicTopology.SimplexCategory.SemiSimplexCategory
public import HodgeAtoms.Nodes.«def».stack_layer.users.relative_duality.dm_stack_qcoh_derived_category.etale_site_category

@[expose] public noncomputable section

open CategoryTheory Opposite TauCeti.AlgebraicGeometry TauCeti.AlgebraicGeometry.Spaces

namespace HodgeAtoms.Stack

universe u v w

/-- The category of charts with a specified morphism property over values of a diagram, with all indexing-category maps
represented by the comma category. -/
@[blueprint "simplicial_space_etale_site"]
abbrev SimplicialSpaceEtaleSite {C : Type v} [Category.{w} C]
    (X : Cᵒᵖ ⥤ AlgSpace.{u}) (P : MorphismProperty AlgSpace.{u} := @IsEtaleSpaceHom) :=
  ObjectProperty.FullSubcategory
    (fun U : Comma (𝟭 AlgSpace.{u}) X => P U.hom)

namespace SimplicialSpaceEtaleSite






end SimplicialSpaceEtaleSite

end HodgeAtoms.Stack
