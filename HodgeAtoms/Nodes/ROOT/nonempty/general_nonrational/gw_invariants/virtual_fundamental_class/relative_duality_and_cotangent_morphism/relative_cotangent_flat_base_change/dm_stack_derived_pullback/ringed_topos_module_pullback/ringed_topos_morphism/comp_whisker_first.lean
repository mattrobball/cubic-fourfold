module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.dm_stack_derived_pullback.ringed_topos_module_pullback.ringed_topos_morphism.composition
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.dm_stack_derived_pullback.ringed_topos_module_pullback.ringed_topos_morphism.invertible_two_morphism
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.dm_stack_derived_pullback.ringed_topos_module_pullback.ringed_topos_morphism.composition.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.dm_stack_derived_pullback.ringed_topos_module_pullback.ringed_topos_morphism.api

public section

open CategoryTheory CategoryTheory.Limits MonoidalCategory CartesianMonoidalCategory

universe w

namespace HodgeAtoms.Stack

attribute [local instance high] SemiCartesianMonoidalCategory.toMonoidalCategory

set_option backward.isDefEq.respectTransparency false in
/-- Whiskering an invertible ringed-topos 2-morphism in its first factor: composing
with a fixed second ringed-topos morphism on the right (in Lean's composition order)
carries the 2-isomorphism to a 2-isomorphism of the composites. -/
@[blueprint "ringed_topos_comp_whisker_first"]
noncomputable def ringedToposCompWhiskerFirstIso
    {C D B : Type w} [Category.{w} C] [Category.{w} D] [Category.{w} B]
    {J : GrothendieckTopology C} {K : GrothendieckTopology D} {H : GrothendieckTopology B}
    {R : Sheaf J CommRingCat.{w}} {S : Sheaf K CommRingCat.{w}} {T : Sheaf H CommRingCat.{w}}
    {f f' : Sheaf.RingedToposMorphism R S} (t : Sheaf.RingedToposMorphism.Iso f f')
    (g : Sheaf.RingedToposMorphism S T) :
    Sheaf.RingedToposMorphism.Iso (Sheaf.RingedToposMorphism.comp f g)
      (Sheaf.RingedToposMorphism.comp f' g) :=
  Sheaf.RingedToposMorphism.Iso.mk
    (Sheaf.RingedToposMorphism.geometricIsoFromInverseImage
      (f := GeometricMorphism.comp f.geometric g.geometric)
      (g := GeometricMorphism.comp f'.geometric g.geometric)
      (Functor.isoWhiskerRight t.toGeometricIso.alpha g.geometric.L)) (by
    rw [Sheaf.RingedToposMorphism.comp_structureMap,
      Sheaf.RingedToposMorphism.comp_structureMap, ← Category.assoc, ← Category.assoc,
      Sheaf.RingedToposMorphism.inverseImageCompositionComparison_whiskerRight
        t.toGeometricIso R, Category.assoc, Category.assoc,
      ← Category.assoc ((Sheaf.ringedInverseImage g.geometric).map
        ((Sheaf.RingedToposMorphism.inverseImageTwoMorphismComparison
          t.toGeometricIso).hom.app R)), ← Functor.map_comp, t.structureMap_compat])

end HodgeAtoms.Stack
