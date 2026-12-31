module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.dm_stack_derived_pullback.ringed_topos_module_pullback.ringed_topos_morphism.morphism_pair
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.dm_stack_derived_pullback.ringed_topos_module_pullback.ringed_topos_morphism.inverse_image_identity_comparison

public section

open CategoryTheory CategoryTheory.Limits MonoidalCategory CartesianMonoidalCategory
universe w

namespace CategoryTheory.Sheaf.RingedToposMorphism

open CategoryTheory.Sheaf
attribute [local instance high] SemiCartesianMonoidalCategory.toMonoidalCategory
variable {C D : Type w} [Category.{w} C] [Category.{w} D]
variable {J : GrothendieckTopology C} {K : GrothendieckTopology D}
variable {B : Type w} [Category.{w} B]

/-- Identity ringed-topos morphism, with the inverse-image identity comparison on its
structure sheaf. -/
@[expose, blueprint "ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.dm_stack_derived_pullback.ringed_topos_module_pullback.ringed_topos_morphism.identity"]
noncomputable def id (R : Sheaf J CommRingCat.{w}) : RingedToposMorphism R R where
  geometric := GeometricMorphism.id J
  structureMap := inverseImageIdentityComparison J |>.hom.app R

end CategoryTheory.Sheaf.RingedToposMorphism

end
