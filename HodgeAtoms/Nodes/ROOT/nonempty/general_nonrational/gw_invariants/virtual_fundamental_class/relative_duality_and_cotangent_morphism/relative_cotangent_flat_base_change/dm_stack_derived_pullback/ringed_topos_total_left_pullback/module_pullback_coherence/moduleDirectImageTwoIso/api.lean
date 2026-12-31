module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.dm_stack_derived_pullback.ringed_topos_total_left_pullback.module_pullback_coherence.moduleDirectImageTwoIso
import all HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.dm_stack_derived_pullback.ringed_topos_total_left_pullback.module_pullback_coherence.moduleDirectImageTwoIso

public section

open CategoryTheory
open TauCeti.SheafOfModules (ringCatSheaf)

universe w

namespace CategoryTheory.Sheaf

/-- On underlying sheaves of sets, the inverse of the module direct-image isomorphism along an
invertible 2-morphism of ringed topoi is the forward component of its direct-image part. -/
@[blueprint "module_direct_image_two_iso_inv_app_underlying"]
theorem moduleDirectImageTwoIso_inv_app_underlying
    {C D : Type w} [Category.{w} C] [Category.{w} D]
    {J : GrothendieckTopology C} {K : GrothendieckTopology D}
    {R : Sheaf J CommRingCat.{w}} {S : Sheaf K CommRingCat.{w}}
    {f f' : RingedToposMorphism R S} (t : RingedToposMorphism.Iso f f')
    (P : SheafOfModules.{w} (ringCatSheaf S)) :
    (SheafOfModules.toSheaf (ringCatSheaf R) ⋙ sheafCompose J (forget AddCommGrpCat.{w})).map
        ((moduleDirectImageTwoIso t).inv.app P) =
      t.toGeometricIso.beta.hom.app
        ((SheafOfModules.toSheaf (ringCatSheaf S) ⋙
          sheafCompose K (forget AddCommGrpCat.{w})).obj P) :=
  rfl

end CategoryTheory.Sheaf

end
