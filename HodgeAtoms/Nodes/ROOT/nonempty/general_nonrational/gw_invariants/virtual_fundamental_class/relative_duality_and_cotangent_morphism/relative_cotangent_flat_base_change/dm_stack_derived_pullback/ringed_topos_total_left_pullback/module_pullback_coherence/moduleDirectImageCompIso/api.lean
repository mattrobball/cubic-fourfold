module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.dm_stack_derived_pullback.ringed_topos_total_left_pullback.module_pullback_coherence.moduleDirectImageCompIso
import all HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.dm_stack_derived_pullback.ringed_topos_total_left_pullback.module_pullback_coherence.moduleDirectImageCompIso

public section

open CategoryTheory
open TauCeti.SheafOfModules (ringCatSheaf)

universe w

namespace CategoryTheory.Sheaf

/-- On underlying sheaves of sets, the inverse of the module direct-image composition
comparison is the identity. -/
@[blueprint "module_direct_image_comp_iso_inv_app_underlying"]
theorem moduleDirectImageCompIso_inv_app_underlying
    {C D B : Type w} [Category.{w} C] [Category.{w} D] [Category.{w} B]
    {J : GrothendieckTopology C} {K : GrothendieckTopology D} {H : GrothendieckTopology B}
    {R : Sheaf J CommRingCat.{w}} {S : Sheaf K CommRingCat.{w}} {T : Sheaf H CommRingCat.{w}}
    (f : RingedToposMorphism R S) (g : RingedToposMorphism S T)
    (P : SheafOfModules.{w} (ringCatSheaf T)) :
    (SheafOfModules.toSheaf (ringCatSheaf R) ⋙ sheafCompose J (forget AddCommGrpCat.{w})).map
        ((moduleDirectImageCompIso f g).inv.app P) =
      𝟙 ((SheafOfModules.toSheaf (ringCatSheaf R) ⋙
          sheafCompose J (forget AddCommGrpCat.{w})).obj
          ((moduleDirectImage (RingedToposMorphism.comp f g)).obj P)) :=
  rfl

end CategoryTheory.Sheaf

end
