module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.dm_stack_derived_pullback.ringed_topos_module_pullback.ringed_topos_morphism.square_base_ring_map
import all HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.dm_stack_derived_pullback.ringed_topos_module_pullback.ringed_topos_morphism.square_base_ring_map

public noncomputable section
open CategoryTheory CategoryTheory.Sheaf CategoryTheory.Sheaf.RingedToposMorphism

namespace HodgeAtoms.Stack
universe w

/-- A square over an invertible structure map gives an isomorphism of
the base rings for the two relative cotangent complexes. -/
theorem squareBaseRingMap_isIso {C D C' D' : Type w}
    [Category.{w} C] [Category.{w} D] [Category.{w} C'] [Category.{w} D']
    {J : GrothendieckTopology C} {K : GrothendieckTopology D}
    {J' : GrothendieckTopology C'} {K' : GrothendieckTopology D'}
    {R : Sheaf J CommRingCat.{w}} {S : Sheaf K CommRingCat.{w}}
    {R' : Sheaf J' CommRingCat.{w}} {S' : Sheaf K' CommRingCat.{w}}
    (f : RingedToposMorphism R S)
    (f' : RingedToposMorphism R' S')
    (h : RingedToposMorphism R R')
    (g : RingedToposMorphism S S')
    (e : RingedToposMorphism.Iso (f.comp g) (h.comp f'))
    (hh : IsIso h.structureMap) :
    IsIso (RingedToposMorphism.squareBaseRingMap f f' h g e).val := by
  let c := inverseImageCompositionComparison f.geometric g.geometric
  let d := inverseImageCompositionComparison h.geometric f'.geometric
  let k := inverseImageTwoMorphismComparison e.toGeometricIso
  change IsIso (c.inv.app R ≫ k.hom.app R ≫ d.hom.app R ≫
    (ringedInverseImage f'.geometric).map h.structureMap)
  exact ((c.app R).symm ≪≫ (k.app R ≪≫ (d.app R ≪≫
    (ringedInverseImage f'.geometric).mapIso (asIso h.structureMap)))).isIso_hom

end HodgeAtoms.Stack
