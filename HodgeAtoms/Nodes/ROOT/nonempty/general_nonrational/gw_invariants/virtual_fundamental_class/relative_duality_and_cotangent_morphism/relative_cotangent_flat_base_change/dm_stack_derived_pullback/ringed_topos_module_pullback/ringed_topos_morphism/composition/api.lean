module

public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.dm_stack_derived_pullback.ringed_topos_module_pullback.ringed_topos_morphism.composition
import all HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.dm_stack_derived_pullback.ringed_topos_module_pullback.ringed_topos_morphism.composition

public section

open CategoryTheory

namespace CategoryTheory.Sheaf.RingedToposMorphism

universe w

/-- The structure map of a composite ringed-topos morphism is the inverse-image
composition comparison, then the inverse image of the first structure map, then
the second structure map. -/
theorem comp_structureMap
    {C D : Type w} [Category.{w} C] [Category.{w} D]
    {J : GrothendieckTopology C} {K : GrothendieckTopology D}
    {B : Type w} [Category.{w} B] {H : GrothendieckTopology B}
    {R : Sheaf J CommRingCat.{w}} {S : Sheaf K CommRingCat.{w}}
    {T : Sheaf H CommRingCat.{w}}
    (f : RingedToposMorphism R S) (g : RingedToposMorphism S T) :
    (comp f g).structureMap =
      (inverseImageCompositionComparison f.geometric g.geometric).hom.app R ≫
        (ringedInverseImage g.geometric).map f.structureMap ≫ g.structureMap := by
  rfl

end CategoryTheory.Sheaf.RingedToposMorphism

end
