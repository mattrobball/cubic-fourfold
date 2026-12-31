module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.dm_stack_derived_pullback.ringed_topos_module_pullback.ringed_topos_morphism.morphism_pair
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.dm_stack_derived_pullback.ringed_topos_module_pullback.ringed_topos_morphism.inverse_image_two_morphism_comparison

public section

open CategoryTheory CategoryTheory.Limits MonoidalCategory CartesianMonoidalCategory
universe w

namespace CategoryTheory.Sheaf.RingedToposMorphism

open CategoryTheory.Sheaf
attribute [local instance high] SemiCartesianMonoidalCategory.toMonoidalCategory
variable {C D : Type w} [Category.{w} C] [Category.{w} D]
variable {J : GrothendieckTopology C} {K : GrothendieckTopology D}
variable {B : Type w} [Category.{w} B]

/-- A ringed-topos two-morphism is a geometric invertible two-morphism compatible with
the structure-sheaf homomorphisms. -/
@[blueprint "ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.dm_stack_derived_pullback.ringed_topos_module_pullback.ringed_topos_morphism.invertible_two_morphism"]
structure Iso {R : Sheaf J CommRingCat.{w}} {S : Sheaf K CommRingCat.{w}}
    (f g : RingedToposMorphism R S) where
  /-- The invertible 2-morphism of the underlying geometric morphisms. -/
  toGeometricIso : GeometricMorphism.Iso f.geometric g.geometric
  /-- The inverse-image comparison intertwines the structure-sheaf maps. -/
  structureMap_compat :
    (inverseImageTwoMorphismComparison toGeometricIso).hom.app R ≫ g.structureMap =
      f.structureMap

end CategoryTheory.Sheaf.RingedToposMorphism

end
