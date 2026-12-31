module

public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.dm_stack_derived_pullback.ringed_topos_module_pullback.ringed_topos_morphism.comp_whisker_second
import all HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.dm_stack_derived_pullback.ringed_topos_module_pullback.ringed_topos_morphism.comp_whisker_second
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.dm_stack_derived_pullback.ringed_topos_module_pullback.ringed_topos_morphism

public section

namespace HodgeAtoms.Stack

open CategoryTheory

universe w

/-- On inverse images the second-factor comparison is left whiskering. -/
theorem ringedToposCompWhiskerSecondIso_alpha
    {C D B : Type w} [Category.{w} C] [Category.{w} D] [Category.{w} B]
    {J : GrothendieckTopology C} {K : GrothendieckTopology D} {H : GrothendieckTopology B}
    {R : Sheaf J CommRingCat.{w}} {S : Sheaf K CommRingCat.{w}} {T : Sheaf H CommRingCat.{w}}
    (f : Sheaf.RingedToposMorphism R S)
    {g g' : Sheaf.RingedToposMorphism S T} (t : Sheaf.RingedToposMorphism.Iso g g') :
    (ringedToposCompWhiskerSecondIso f t).toGeometricIso.alpha =
      Functor.isoWhiskerLeft f.geometric.L t.toGeometricIso.alpha := by
  exact (Sheaf.RingedToposMorphism.geometricIsoFromInverseImage_projections
    (f := GeometricMorphism.comp f.geometric g.geometric)
    (g := GeometricMorphism.comp f.geometric g'.geometric)
    (Functor.isoWhiskerLeft f.geometric.L t.toGeometricIso.alpha)).1

end HodgeAtoms.Stack
