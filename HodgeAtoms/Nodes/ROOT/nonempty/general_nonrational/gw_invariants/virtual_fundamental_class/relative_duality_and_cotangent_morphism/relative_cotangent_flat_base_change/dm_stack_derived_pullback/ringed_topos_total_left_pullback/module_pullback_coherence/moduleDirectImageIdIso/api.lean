module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.dm_stack_derived_pullback.ringed_topos_total_left_pullback.module_pullback_coherence.moduleDirectImageIdIso
import all HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.dm_stack_derived_pullback.ringed_topos_total_left_pullback.module_pullback_coherence.moduleDirectImageIdIso

public section

open CategoryTheory
open TauCeti.SheafOfModules (ringCatSheaf)

universe w

namespace CategoryTheory.Sheaf

/-- On underlying sheaves of sets, the canonical identification of module direct image along
the identity ringed-topos morphism with the identity functor is the identity. -/
@[blueprint "module_direct_image_id_iso_hom_app_underlying"]
theorem moduleDirectImageIdIso_hom_app_underlying
    {C : Type w} [Category.{w} C] {J : GrothendieckTopology C}
    (R : Sheaf J CommRingCat.{w}) (P : SheafOfModules.{w} (ringCatSheaf R)) :
    (SheafOfModules.toSheaf (ringCatSheaf R) ⋙ sheafCompose J (forget AddCommGrpCat.{w})).map
        ((moduleDirectImageIdIso R).hom.app P) =
      𝟙 ((SheafOfModules.toSheaf (ringCatSheaf R) ⋙
          sheafCompose J (forget AddCommGrpCat.{w})).obj P) :=
  rfl

/-- On sections, the forward component of the canonical identification of module direct
image along the identity ringed-topos morphism with the identity functor is the identity. -/
@[blueprint "module_direct_image_id_iso_hom_app_apply"]
theorem moduleDirectImageIdIso_hom_app_apply
    {C : Type w} [Category.{w} C] {J : GrothendieckTopology C}
    (R : Sheaf J CommRingCat.{w}) (P : SheafOfModules.{w} (ringCatSheaf R)) (V : Cᵒᵖ)
    (x : ((moduleDirectImage (RingedToposMorphism.id R)).obj P).val.obj V) :
    (((moduleDirectImageIdIso R).hom.app P).val.app V).hom x = x :=
  rfl

end CategoryTheory.Sheaf

end
