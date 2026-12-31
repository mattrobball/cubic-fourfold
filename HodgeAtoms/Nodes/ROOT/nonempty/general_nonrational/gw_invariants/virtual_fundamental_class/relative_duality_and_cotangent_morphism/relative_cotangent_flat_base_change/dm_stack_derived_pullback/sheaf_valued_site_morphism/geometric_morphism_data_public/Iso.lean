module

public meta import HodgeAtoms.Blueprint.Attr
public import Mathlib.CategoryTheory.Limits.Preserves.Finite
public import Mathlib.CategoryTheory.Sites.Sheaf
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.dm_stack_derived_pullback.sheaf_valued_site_morphism.geometric_morphism_data

/-!
# Geometric morphisms of sheaf topoi

A geometric morphism `GeometricMorphism J K` is an adjunction
`L ⊣ R` between sheaf categories `Sheaf J (Type w)` and `Sheaf K (Type w)`
whose left adjoint preserves finite limits, together with the identity,
composition, and adjunction-compatible invertible 2-morphisms assembled
from Mathlib's identity/composite adjunctions and finite-limit instances.
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits Functor

universe w

variable {C D : Type w} [Category.{w} C] [Category.{w} D]


namespace GeometricMorphism

variable {J : GrothendieckTopology C} {K : GrothendieckTopology D}


variable {B : Type w} [Category.{w} B]


/-- An invertible 2-morphism of geometric morphisms: isomorphisms of inverse and
direct images compatible with units and counits by the node's whiskering equations. -/
@[blueprint "ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.dm_stack_derived_pullback.sheaf_valued_site_morphism.geometric_morphism_data.invertible_two_morphism"]
structure Iso (f g : GeometricMorphism J K) where
  alpha : f.L ≅ g.L
  beta : f.R ≅ g.R
  unit_compat :
    f.adj.unit ≫ whiskerRight alpha.hom f.R ≫ whiskerLeft g.L beta.hom = g.adj.unit
  counit_compat :
    whiskerRight beta.hom f.L ≫ whiskerLeft g.R alpha.hom ≫ g.adj.counit = f.adj.counit

end GeometricMorphism
