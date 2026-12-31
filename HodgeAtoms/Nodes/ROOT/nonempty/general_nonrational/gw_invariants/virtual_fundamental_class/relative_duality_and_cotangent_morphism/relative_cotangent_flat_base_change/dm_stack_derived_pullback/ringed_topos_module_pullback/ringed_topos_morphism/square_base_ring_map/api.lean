module

public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.dm_stack_derived_pullback.ringed_topos_module_pullback.ringed_topos_morphism.square_base_ring_map
import all HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.dm_stack_derived_pullback.ringed_topos_module_pullback.ringed_topos_morphism.square_base_ring_map

public section

namespace CategoryTheory.Sheaf.RingedToposMorphism

open CategoryTheory CategoryTheory.Sheaf

universe w

/-- Unfolding formula for the underlying ring-sheaf comparison of `squareBaseRingMap`. -/
theorem squareBaseRingMap_val {C D C' D' : Type w}
    [Category.{w} C] [Category.{w} D] [Category.{w} C'] [Category.{w} D']
    {J : GrothendieckTopology C} {K : GrothendieckTopology D}
    {J' : GrothendieckTopology C'} {K' : GrothendieckTopology D'}
    {R : Sheaf J CommRingCat.{w}} {S : Sheaf K CommRingCat.{w}}
    {R' : Sheaf J' CommRingCat.{w}} {S' : Sheaf K' CommRingCat.{w}}
    (f : RingedToposMorphism R S)
    (f' : RingedToposMorphism R' S')
    (h : RingedToposMorphism R R')
    (g : RingedToposMorphism S S')
    (e : RingedToposMorphism.Iso (f.comp g) (h.comp f')) :
    (squareBaseRingMap f f' h g e).1 =
      (inverseImageCompositionComparison f.geometric g.geometric).inv.app R ≫
        (inverseImageTwoMorphismComparison e.toGeometricIso).hom.app R ≫
        (inverseImageCompositionComparison h.geometric f'.geometric).hom.app R ≫
        (ringedInverseImage f'.geometric).map h.structureMap := by
  rfl

end CategoryTheory.Sheaf.RingedToposMorphism
