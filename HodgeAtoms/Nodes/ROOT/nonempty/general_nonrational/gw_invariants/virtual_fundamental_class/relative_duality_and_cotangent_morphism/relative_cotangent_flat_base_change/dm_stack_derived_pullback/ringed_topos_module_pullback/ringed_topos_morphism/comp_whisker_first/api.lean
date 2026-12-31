module

public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.dm_stack_derived_pullback.ringed_topos_module_pullback.ringed_topos_morphism.comp_whisker_first
import all HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.dm_stack_derived_pullback.ringed_topos_module_pullback.ringed_topos_morphism.comp_whisker_first
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.dm_stack_derived_pullback.ringed_topos_module_pullback.ringed_topos_morphism

public section

namespace HodgeAtoms.Stack

open CategoryTheory

universe w

/-- On inverse images the first-factor comparison is right whiskering. -/
theorem ringedToposCompWhiskerFirstIso_alpha
    {C D B : Type w} [Category.{w} C] [Category.{w} D] [Category.{w} B]
    {J : GrothendieckTopology C} {K : GrothendieckTopology D} {H : GrothendieckTopology B}
    {R : Sheaf J CommRingCat.{w}} {S : Sheaf K CommRingCat.{w}} {T : Sheaf H CommRingCat.{w}}
    {f f' : Sheaf.RingedToposMorphism R S} (t : Sheaf.RingedToposMorphism.Iso f f')
    (g : Sheaf.RingedToposMorphism S T) :
    (ringedToposCompWhiskerFirstIso t g).toGeometricIso.alpha =
      Functor.isoWhiskerRight t.toGeometricIso.alpha g.geometric.L := by
  exact (Sheaf.RingedToposMorphism.geometricIsoFromInverseImage_projections
    (f := GeometricMorphism.comp f.geometric g.geometric)
    (g := GeometricMorphism.comp f'.geometric g.geometric)
    (Functor.isoWhiskerRight t.toGeometricIso.alpha g.geometric.L)).1

end HodgeAtoms.Stack
